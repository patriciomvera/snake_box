import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s33161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810742500255236140) (lf 101166210482214) (lf 57349)) (node (lf 3422871587) (lf 8855473077860397006892) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874249) (lf 1130511268676403222) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974385) (lf 855771899526119436) (lf 1974385) (lf 1974385))) (node (node (lf 352267) (lf 136347495350283) (lf 999907981276201030) (lf 352267)) (node (lf 90068884532267569981440010) (lf 1035937872303685686) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843418185) (lf 138000118448170) (lf 62127843418185) (lf 62127843418185)) (node (lf 3318163) (lf 855771900062990356) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 1117012562409111563) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 9150485886046581620800) (lf 12953460881) (lf 12953460881)) (node (lf 1126021967331803290) (lf 7305577260705321746440) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3506485) (lf 828759098526138390) (lf 3506485) (lf 3506485))) (node (node (lf 1286173) (lf 8486403079600620503068) (lf 1286173) (lf 1286173)) (node (lf 6644392003) (lf 8855464099248444571744) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616135) (lf 972881982244192264) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539301) (lf 891817190159335450) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597573) (lf 94565113888779) (lf 828759099868315690) (lf 1597573)) (node (lf 10773132750418740527108) (lf 8043645206227906461748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829174300739) (lf 1130514567479771162) (lf 58829174300739) (lf 58829174300739)) (node (lf 958515) (lf 765688907835981836) (lf 958515) (lf 958515))) (node (node (lf 112711552966797) (lf 900825487650652224) (lf 108864402489414) (lf 112711552966797)) (node (lf 95119232770189) (lf 125351439925302) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564352197) (lf 138002266783818) (lf 14564352197) (lf 14564352197)) (node (lf 3244301) (lf 104465953882132) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465171) (lf 1035953265466703883) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363716796102272647188) (lf 9150620994035402981440) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008928926708908190) (lf 8191029983444245594120) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440961) (lf 7305793441184017317910) (lf 3440961) (lf 3440961))) (node (node (lf 86321998758028) (lf 8855464061865049227292) (lf 86321998758028) (lf 86321998758028)) (node (lf 11953940559313576148996) (lf 137998776573974) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720846502) (lf 909801896888844296) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375473) (lf 891813892027105312) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483134469) (lf 1008905279020367883) (lf 8191264189316566958122) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 8486484157588052852788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 1130525562998865952) (lf 44535388872717) (lf 44535388872717)) (node (lf 991349) (lf 104463000731660) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 1035937872303685643) (lf 8191246189211708604484) (lf 1187975)) (node (lf 7449468971) (lf 1080973869248479290) (lf 7449468971) (lf 7449468971)) (node (lf 1540282755513466902) (lf 130854635348078) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3326235) (lf 6125012669280108625942) (lf 3326235) (lf 3326235))) (node (node (lf 86871553228934) (lf 131948912394247) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711622837) (lf 8855464086054305038408) (lf 16711622837) (lf 16711622837)) (node (lf 123709958062240) (lf 7969714090555602108424) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162443) (lf 8191327228716233981974) (lf 3162443) (lf 3162443))) (node (node (lf 12819095703) (lf 918828887084285996) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1130525561388253192) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044872) (lf 828743704692031500) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3539321) (lf 1071944679627030560) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 105557411676171) (lf 107764891713604) (lf 188423)) (node (lf 12416589989) (lf 109955995090998) (lf 12416589989) (lf 12416589989)) (node (lf 5436465223) (lf 138001461329958) (lf 5436465223) (lf 5436465223)) (node (lf 3113076) (lf 7305586274501646270484) (lf 3113076) (lf 3113076))) (node (node (lf 2214731789) (lf 1080976068271767563) (lf 999907975907491910) (lf 2214731789)) (node (lf 62125695672337) (lf 1080987063388209210) (lf 62125695672337) (lf 62125695672337)) (node (lf 136904298930377) (lf 138004682096720) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309867) (lf 6493992586751244533782) (lf 3309867) (lf 3309867))) (node (node (lf 1269787) (lf 9150395794262824747036) (lf 1269787) (lf 1269787)) (node (lf 21475368992) (lf 1117004865827848268) (lf 21475368992) (lf 21475368992)) (node (lf 57731139264549) (lf 855780695350837256) (lf 57731139264549) (lf 57731139264549)) (node (lf 3424599) (lf 855775199000576026) (lf 3424599) (lf 3424599))) (node (node (lf 106113677893777) (lf 8855337969871575646252) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166964805) (lf 137998105378828) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 7305586270103599759372) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539327) (lf 909831589339938852) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548869) (lf 864785695783780396) (lf 1071957877524906022) (lf 548869)) (node (lf 15235063971) (lf 9150666019036560490540) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 1130525562327777302) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454063665) (lf 855774098549407756) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1400971) (lf 119852807700491) (lf 118759604551760) (lf 1400971)) (node (lf 94569476931722) (lf 981896874993221686) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553901283135817486237712) (lf 138001058758704) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3449251) (lf 720657309608706068) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 1026943869671735392) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 8486484164185122619456) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510338139) (lf 5682272789415183171592) (lf 6510338139) (lf 6510338139)) (node (lf 3424567) (lf 882806692101259286) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 9150503880653881835548) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1080987063388291168) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 7305793433487435923464) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309929) (lf 891797395594592282) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1204363) (lf 1116987274648551468) (lf 891813892698193962) (lf 1204363)) (node (lf 99517413499043) (lf 7527172400960118521908) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410416455883) (lf 137999044902938) (lf 120410416455883) (lf 120410416455883)) (node (lf 1666395640378834994) (lf 855780695619272716) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 7527046286980976582794) (lf 1035933474257109003) (lf 1071965575716913222) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 1080990361923141686) (lf 130304007577741) (lf 130304007577741)) (node (lf 14497235140) (lf 122058139672670) (lf 14497235140) (lf 14497235140)) (node (lf 3211535) (lf 972878684514615316) (lf 3211535) (lf 3211535))) (node (node (lf 10537312403) (lf 1080989264223535204) (lf 10537312403) (lf 10537312403)) (node (lf 99517816152213) (lf 918844282260521032) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690018385) (lf 828747002958528520) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178821) (lf 8191237156723686408214) (lf 3178821) (lf 3178821))) (node (node (lf 2214846487) (lf 1080949679992946716) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 1130485978969063432) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 74773770665992) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3482023) (lf 104464342712352) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 1035926877187244043) (lf 101166881767472) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 1008905279691817012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495237412451287052) (lf 1130496975964553252) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16645021926) (lf 8781541968785162420236) (lf 16645021926) (lf 16645021926))) (node (node (lf 1302667) (lf 1080973869248479243) (lf 972885277557784644) (lf 1302667)) (node (lf 12819243183) (lf 1035940071326974010) (lf 12819243183) (lf 12819243183)) (node (lf 6510288969) (lf 138001997496390) (lf 6510288969) (lf 6510288969)) (node (lf 3178785) (lf 6272613643467817746454) (lf 3178785) (lf 3178785))) (node (node (lf 1543675913) (lf 136348770959466) (lf 1543675913) (lf 1543675913)) (node (lf 172627285393450) (lf 9150620998433449492552) (lf 172627285393450) (lf 172627285393450)) (node (lf 7181475939) (lf 738665112659066888) (lf 7181475939) (lf 7181475939)) (node (lf 3375437) (lf 1071939182069088278) (lf 3375437) (lf 3375437))) (node (node (lf 1318945) (lf 1080958476085542956) (lf 1318945) (lf 1318945)) (node (lf 6912811079) (lf 1130484879725854732) (lf 6912811079) (lf 6912811079)) (node (lf 1630363545429098570) (lf 7453151215494289850380) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391869) (lf 1071944679627227168) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1237127) (lf 109960491499574) (lf 118760007991384) (lf 1237127)) (node (lf 828759099600830600) (lf 131948912001078) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 137999850012710) (lf 6375989323) (lf 6375989323)) (node (lf 3129454) (lf 675621314945531924) (lf 3129454) (lf 3129454))) (node (node (lf 3288473609) (lf 1008926169741606919) (lf 8781650089261079969866) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 1080990361923141690) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 50033349713947) (lf 5460866824533992112136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506477) (lf 828753600967917590) (lf 3506477) (lf 3506477))) (node (node (lf 50031738740763) (lf 1008892084880850972) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691323553) (lf 1008926170412744794) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604255219359170596) (lf 882806691161735176) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3440987) (lf 828755800259641370) (lf 3440987) (lf 3440987))) (node (node (lf 864779649745649808) (lf 8265123224305089069100) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729796874311) (lf 138001058529300) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960527) (lf 675616916899020812) (lf 7449960527) (lf 7449960527)) (node (lf 85771235541020) (lf 882795693897973796) (lf 85771235541020) (lf 85771235541020))))) (node (node (node (node (lf 548875) (lf 981879282806915083) (lf 999903582021730342) (lf 548875)) (node (lf 12013887651) (lf 98963160481844) (lf 12013887651) (lf 12013887651)) (node (lf 118760746303684) (lf 1130493676758532122) (lf 118760746303684) (lf 118760746303684)) (node (lf 1657386792259289136) (lf 855775198061051916) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 42334217805837) (lf 125353654517818) (lf 118759604682840) (lf 42334217805837)) (node (lf 26941055131661) (lf 1035947767908483126) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1130514568956166192) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 6493992585651732906004) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 123152416636939) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 8412724209487914467392) (lf 3959873587) (lf 3959873587)) (node (lf 6510338079) (lf 6493929528659879837704) (lf 6510338079) (lf 6510338079)) (node (lf 3391803) (lf 999900282413105174) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305586188) (lf 8855419025868775440412) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161633475) (lf 9150621013826612281444) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 8191237149027105013768) (lf 131407143526599) (lf 131407143526599)) (node (lf 3441003) (lf 855777398426517536) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597587) (lf 98965375074356) (lf 909831589742592042) (lf 1597587)) (node (lf 15369347237) (lf 900818888634728500) (lf 15369347237) (lf 15369347237)) (node (lf 927853687049044106) (lf 1130496975696117792) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 882806691430170636) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 1116998270033264704) (lf 12751536208) (lf 647185)) (node (lf 1062946280693907596) (lf 1117024657037197366) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14497120404) (lf 138001864179780) (lf 14497120404) (lf 14497120404)) (node (lf 3326223) (lf 891794095449096212) (lf 3326223) (lf 3326223))) (node (node (lf 12147990677) (lf 1117018061242564708) (lf 12147990677) (lf 12147990677)) (node (lf 99517749035156) (lf 8855419050058031251528) (lf 99517749035156) (lf 99517749035156)) (node (lf 1585320401457315920) (lf 693629114774667272) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162439) (lf 8191246163922941165590) (lf 3162439) (lf 3162439))) (node (node (lf 6375596055) (lf 7527082324569524437036) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 1130494775062216712) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 8781650052977196253192) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424627) (lf 1071961175657136160) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000375941) (lf 98965375500340) (lf 972881984928546864) (lf 10000375941)) (node (lf 15503581351) (lf 8855464075059188760628) (lf 15503581351) (lf 15503581351)) (node (lf 130305886822541) (lf 1130514568150859812) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716307144792) (lf 5682272796012252938260) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1433735) (lf 981896874993221643) (lf 999906876395864132) (lf 1433735)) (node (lf 16040452267) (lf 1026940568519524410) (lf 16040452267) (lf 16040452267)) (node (lf 729161) (lf 1130534361642156102) (lf 729161) (lf 729161)) (node (lf 3227941) (lf 7231844335302459260950) (lf 3227941) (lf 3227941))) (node (node (lf 5972877321) (lf 8264916049926136627228) (lf 5972877321) (lf 5972877321)) (node (lf 105565935485086) (lf 8265123241897275113548) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504023779) (lf 7305658325498614562824) (lf 15504023779) (lf 15504023779)) (node (lf 3539277) (lf 6493974574551758274586) (lf 3539277) (lf 3539277))) (node (node (lf 6509830173) (lf 1116987273641410604) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173379) (lf 1130494775330652172) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177957) (lf 666609717644263436) (lf 16175177957) (lf 16175177957)) (node (lf 3506557) (lf 855777398694952996) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205138888510980100) (lf 123154631229494) (lf 891820490707484740) (lf 9740205138888510980100)) (node (lf 101166882275464) (lf 981890277923356726) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449862223) (lf 1130534359494672422) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 6493947549655459119124) (lf 3162371) (lf 3162371))) (node (node (lf 5436219409) (lf 1026940568519524363) (lf 122052770775120) (lf 5436219409)) (node (lf 12953460911) (lf 1117024657037197370) (lf 12953460911) (lf 12953460911)) (node (lf 1558295504352788506) (lf 855760904141242376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 8191102048734865047574) (lf 3244337) (lf 3244337))) (node (node (lf 87421711769747) (lf 1008892084880883740) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115624206496) (lf 8855464095949909688410) (lf 106115624206496) (lf 106115624206496)) (node (lf 130307497435301) (lf 972878683709308936) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375457) (lf 7453250302382673575962) (lf 3375457) (lf 3375457))) (node (node (lf 1008911880453079184) (lf 9150566939844758159404) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259986953) (lf 1130491477466808342) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058063) (lf 6272586616372495335436) (lf 132507192058063) (lf 132507192058063)) (node (lf 1008892087498440732) (lf 855777398829170726) (lf 1008892087498440732) (lf 1008892087498440732))))) (node (node (node (node (lf 1106053) (lf 1026915279751708679) (lf 8781541983078813581350) (lf 1106053)) (node (lf 55528894275619) (lf 1008905279020417076) (lf 55528894275619) (lf 55528894275619)) (node (lf 118760746287240) (lf 138001058578458) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507124990128) (lf 855777397084340236) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81000834017453136398098442) (lf 131948912001035) (lf 891820491110137924) (lf 81000834017453136398098442)) (node (lf 1351106279510458380) (lf 123152416636982) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728707) (lf 1130534360165761072) (lf 1728707) (lf 1728707)) (node (lf 3293449) (lf 855777397621211156) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 1080987065200279648) (lf 14161240211) (lf 14161240211)) (node (lf 98968060313746) (lf 8855464081656258527296) (lf 98968060313746) (lf 98968060313746)) (node (lf 123710025195727) (lf 7305586267904576503816) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 104463671623702) (lf 3522875) (lf 3522875))) (node (node (lf 88521223348365) (lf 1008892085552283676) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505150531) (lf 1080990361923174502) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941351) (lf 7969885227341442498568) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244399) (lf 792721502327144480) (lf 3244399) (lf 3244399)))) (node (node (node (lf 872488965) (lf 918833285130780683) (lf 1071961176328224810) (lf 872488965)) (node (lf 99517413499013) (lf 8855355988668131672116) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 138001461280800) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 1071957875780075532) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 1008916276754251848) (lf 1071978769856446558) (lf 385055)) (node (lf 3288719403) (lf 1116998268757737530) (lf 3288719403) (lf 3288719403)) (node (lf 6376022039) (lf 16845881424) (lf 6376022039) (lf 6376022039)) (node (lf 3162395) (lf 81370840432660) (lf 3162395) (lf 3162395))) (node (node (lf 3691241495) (lf 1080990363735162982) (lf 3691241495) (lf 3691241495)) (node (lf 1396146124410372118) (lf 8855446071655795523656) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 123710025179297) (lf 855771899257683976) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342663) (lf 8191264178321450680342) (lf 3342663) (lf 3342663))) (node (node (lf 14966595743) (lf 810742498040643628) (lf 14966595743) (lf 14966595743)) (node (lf 15369609413) (lf 138001461084168) (lf 15369609413) (lf 15369609413)) (node (lf 62129454227529) (lf 6051198665889813790732) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408249) (lf 891800692518862880) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221666949) (lf 1116991671687872523) (lf 999895880608383024) (lf 13221666949)) (node (lf 11208532105) (lf 9150620987438333214772) (lf 11208532105) (lf 11208532105)) (node (lf 1062962225558880396) (lf 1130496976098770982) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905708208312) (lf 6272568606372032331796) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1695919) (lf 1035940071326973963) (lf 999907975236288582) (lf 1695919)) (node (lf 1450033) (lf 1117012562409111610) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 138002266128458) (lf 8120901705) (lf 8120901705)) (node (lf 3309863) (lf 7969714098252183502870) (lf 3309863) (lf 3309863))) (node (node (lf 5972959241) (lf 7379508363183486566428) (lf 5972959241) (lf 5972959241)) (node (lf 105565935485086) (lf 8855464088253328293964) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007331) (lf 6494019600652427411464) (lf 15504007331) (lf 15504007331)) (node (lf 3260753) (lf 7453205266386399789082) (lf 3260753) (lf 3260753))) (node (node (lf 6510092321) (lf 864785693569187884) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177416278150) (lf 138001461116940) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676909) (lf 6272568601973985820684) (lf 15906676909) (lf 15906676909)) (node (lf 3408255) (lf 792723701350400036) (lf 3408255) (lf 3408255)))) (node (node (node (lf 900799099506311300) (lf 131948911968267) (lf 107764488405060) (lf 900799099506311300)) (node (lf 58827831894059) (lf 918844280247222326) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 138001461362730) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 693635711844433940) (lf 3227907) (lf 3227907))) (node (node (lf 10805715081) (lf 119853881704459) (lf 1071978764487688286) (lf 10805715081)) (node (lf 11879686289) (lf 8412616123096857378880) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 5534689829625983565832) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375413) (lf 855777397755428886) (lf 3375413) (lf 3375413))) (node (node (lf 8043492070650799079562) (lf 8412580074508629049372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 1080983764853407834) (lf 5033730115) (lf 5033730115)) (node (lf 1062975421309026468) (lf 882809989696618504) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375461) (lf 882806692369694746) (lf 3375461) (lf 3375461))) (node (node (lf 2885984291) (lf 9150593961442522431532) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745221) (lf 1130500273559961622) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080995317645164718) (lf 7305604284502109274124) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 85771235967004) (lf 104465954029606) (lf 85771235967004) (lf 85771235967004)))))) (node (node (node (node (node (lf 90117) (lf 94567328563244) (lf 972878685722574886) (lf 90117)) (node (lf 11208532131) (lf 9150620983040286703660) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745161) (lf 1130512368188047382) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913489) (lf 7305631306099873546252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 614411) (lf 136348770959414) (lf 108864000032838) (lf 614411)) (node (lf 783720904639398026) (lf 109958276907062) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 1130525563669954602) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326211) (lf 7231844334202947633172) (lf 3326211) (lf 3326211))) (node (node (lf 1812111379) (lf 1117012563684425818) (lf 1812111379) (lf 1812111379)) (node (lf 16174817457) (lf 9150503900445091135552) (lf 16174817457) (lf 16174817457)) (node (lf 1126020317460381850) (lf 666607517010395144) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522869) (lf 792716003158392854) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 9150485866255372320796) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 9150612004428334268512) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 999903580008464392) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359079) (lf 882790194729222170) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204359) (lf 94567328989228) (lf 855780697632538666) (lf 1204359)) (node (lf 10773348923200854310916) (lf 8486367063997741006900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 137999044706330) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 8191120057635816423436) (lf 811091) (lf 811091))) (node (node (lf 6346382602072256233604) (lf 981890281211904064) (lf 972886383914582086) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 1080989262411497526) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564352149) (lf 12348989520) (lf 14564352149) (lf 14564352149)) (node (lf 3293453) (lf 882806691967041556) (lf 3293453) (lf 3293453))) (node (node (lf 3557007381) (lf 125351439925259) (lf 3557007381) (lf 3557007381)) (node (lf 1387172460461588500) (lf 1080969471202246720) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123160269275294) (lf 675614717875765256) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473729) (lf 7453367393773962166294) (lf 3473729) (lf 3473729))) (node (node (lf 87971467526284) (lf 9150611967044938924060) (lf 87971467526284) (lf 87971467526284)) (node (lf 11953940561512800755716) (lf 16845881461) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1071983720075411622) (lf 909801898499457032) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408241) (lf 101165807829024) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630618117) (lf 1008905281906409524) (lf 909820590197129258) (lf 4630618117)) (node (lf 1368103) (lf 8855419039062914973748) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 137999447556128) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958565) (lf 7453367388276404027404) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 109960223342664) (lf 891820485338775620) (lf 1302673)) (node (lf 7449468967) (lf 1117002666804314170) (lf 7449468967) (lf 7449468967)) (node (lf 1540279456575832086) (lf 138004682752110) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3375389) (lf 6272586621870053474326) (lf 3375389) (lf 3375389))) (node (node (lf 10134634630) (lf 131948912394251) (lf 10134634630) (lf 10134634630)) (node (lf 16711688377) (lf 9150611991234194735176) (lf 16711688377) (lf 16711688377)) (node (lf 15101264032) (lf 720650714149552136) (lf 15101264032) (lf 15101264032)) (node (lf 3195211) (lf 972859989864153110) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 981879282806997036) (lf 14966579351) (lf 14966579351)) (node (lf 4899528771) (lf 137997836943368) (lf 4899528771) (lf 4899528771)) (node (lf 61030076801099) (lf 855765302456254476) (lf 61030076801099) (lf 61030076801099)) (node (lf 3187075) (lf 8191327234213792120864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 105562444922934) (lf 108864403341382) (lf 319495)) (node (lf 11879620745) (lf 119852807700534) (lf 11879620745) (lf 11879620745)) (node (lf 6376005711) (lf 1130511269750145062) (lf 6376005711) (lf 6376005711)) (node (lf 2056429) (lf 7453160227091591118868) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 1080976070084001868) (lf 8781650087062056714310) (lf 3288473613)) (node (lf 62126769446929) (lf 1117015860944044090) (lf 62126769446929) (lf 62126769446929)) (node (lf 136354476007624) (lf 138003608305758) (lf 136354476007624) (lf 136354476007624)) (node (lf 3375405) (lf 828752501456273430) (lf 3375405) (lf 3375405))) (node (node (lf 32437539397651) (lf 900805692213346332) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926222913568) (lf 9150666036628746534988) (lf 175926222913568) (lf 175926222913568)) (node (lf 55531981545509) (lf 7305703361494888349704) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490135) (lf 7305658335394219212826) (lf 3490135) (lf 3490135))) (node (node (lf 123705863938193) (lf 9150485875051465343020) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729259987013) (lf 1130534357749841932) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211051) (lf 7453160222693544607756) (lf 7584211051) (lf 7584211051)) (node (lf 136348770959367) (lf 972881984123240484) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 286727) (lf 900814492534374444) (lf 891817190964641830) (lf 286727)) (node (lf 11476983971) (lf 900818886352879668) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 137998776467478) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792662138960) (lf 7453223273088327909388) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1663115) (lf 119856096297018) (lf 122058139484240) (lf 1663115)) (node (lf 95668988559498) (lf 1117004865827602486) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553901350691461298487312) (lf 104465416757296) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3482023) (lf 7969714097152671875092) (lf 3482023) (lf 3482023))) (node (node (lf 10403094675) (lf 1035951068658057312) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 981890278997311552) (lf 3691421747) (lf 3691421747)) (node (lf 6510338139) (lf 6051207670890045292552) (lf 6510338139) (lf 6510338139)) (node (lf 3473719) (lf 891813891356016662) (lf 3473719) (lf 3473719))) (node (node (lf 1279039888305635348) (lf 8265123215508996046876) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624729795) (lf 1117015860944126048) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 7453367386077380771848) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342697) (lf 84669375315994) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335435) (lf 1116987273641295883) (lf 909828291207708714) (lf 1335435)) (node (lf 125905692565667) (lf 8043681235024925491252) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 1130534358689366042) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056439) (lf 7453277316283856453644) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980775231620) (lf 1035933476740448320) (lf 111063425941578) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 1117019159478976566) (lf 130303739076749) (lf 130303739076749)) (node (lf 14497235092) (lf 138003608961118) (lf 14497235092) (lf 14497235092)) (node (lf 3244303) (lf 999900282278887444) (lf 3244303) (lf 3244303))) (node (node (lf 12147925139) (lf 1117018059967332359) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 9150503904843137646664) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690018337) (lf 855768600722751496) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 882787997316579350) (lf 3195205) (lf 3195205))) (node (node (lf 6375612447) (lf 1116978477548781596) (lf 6375612447) (lf 6375612447)) (node (lf 13758931139) (lf 1130488177992351752) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243941) (lf 8191327221019652587528) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539313) (lf 972881983854805024) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10000343173) (lf 1035926879670681652) (lf 1071957878195994672) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 8855446060660679245876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886871749) (lf 138001058660388) (lf 130305886871749) (lf 130305886871749)) (node (lf 2039929) (lf 909804097522712588) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 1080973871060746312) (lf 999906875724660804) (lf 1433739)) (node (lf 16040468655) (lf 112157300195386) (lf 16040468655) (lf 16040468655)) (node (lf 8120967257) (lf 1130522267014070342) (lf 8120967257) (lf 8120967257)) (node (lf 3211553) (lf 6493974572352735019030) (lf 3211553) (lf 3211553))) (node (node (lf 5972877333) (lf 1117024657037197323) (lf 5972877333) (lf 5972877333)) (node (lf 172627285393434) (lf 1080973869248757832) (lf 172627285393434) (lf 172627285393434)) (node (lf 6778806339) (lf 6272640657369000624136) (lf 6778806339) (lf 6778806339)) (node (lf 3440973) (lf 6051252716781923729434) (lf 3440973) (lf 3440973))) (node (node (lf 4362346527) (lf 1116987273641377836) (lf 4362346527) (lf 4362346527)) (node (lf 98531217785703672605851654) (lf 1130485979237498892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098538) (lf 666609716033650700) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3416479) (lf 828753601907441700) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 119856096297014) (lf 122058542874718) (lf 1368199)) (node (lf 101166882275492) (lf 136347495383094) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731147) (lf 1130522264866586662) (lf 7449731147) (lf 7449731147)) (node (lf 3129438) (lf 5903651739295679725588) (lf 3129438) (lf 3129438))) (node (node (lf 5435957257) (lf 1008926172358901850) (lf 1071967769371410506) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 1117019159478976570) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1558297154224275530) (lf 6051162634893771505672) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522861) (lf 855775198732140566) (lf 3522861) (lf 3522861))) (node (node (lf 85232590831888008332066826) (lf 1080949679992520732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 8855446081551400173658) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604253569890156580) (lf 891813890416492552) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473755) (lf 855777398023864346) (lf 3473755) (lf 3473755))) (node (node (lf 1008894837821505680) (lf 8486484153190006341676) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120453641) (lf 138001461182484) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 8781325796003048243212) (lf 7449927759) (lf 7449927759)) (node (lf 85771235573788) (lf 891802893152731172) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 548883) (lf 981879286095626284) (lf 104464745562150) (lf 548883)) (node (lf 15235113123) (lf 1116991671687888948) (lf 15235113123) (lf 15235113123)) (node (lf 110514207752328) (lf 1130494776270176282) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507192107185) (lf 7453232280287582666764) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 80999653353768227677749252) (lf 126453166161978) (lf 1071975470918910040) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 119853881704502) (lf 24741897609229) (lf 24741897609229)) (node (lf 745555) (lf 138000521101360) (lf 745555) (lf 745555)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 123154631311456) (lf 12013723795) (lf 12013723795)) (node (lf 3959840787) (lf 1008911876761583680) (lf 3959840787) (lf 3959840787)) (node (lf 778331) (lf 828744803935240200) (lf 778331) (lf 778331)) (node (lf 3440955) (lf 101165136936982) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397525) (lf 9150566931048665137180) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 1080989262411546724) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 882780300735184904) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457387) (lf 7453250305681208459296) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 98965375107124) (lf 104465013801002) (lf 1597603)) (node (lf 12148056197) (lf 8855337974269622157364) (lf 12148056197) (lf 12148056197)) (node (lf 981897982156300426) (lf 1130500274231050272) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056419) (lf 909828289194442764) (lf 2056419) (lf 2056419))) (node (node (lf 385035) (lf 918844284206678088) (lf 999917877283504216) (lf 385035)) (node (lf 1062944631225090188) (lf 900825483422728250) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376071239) (lf 138001998397510) (lf 6376071239) (lf 6376071239)) (node (lf 3408153) (lf 7969885233938512265236) (lf 3408153) (lf 3408153))) (node (node (lf 12147925125) (lf 126450951569419) (lf 12147925125) (lf 12147925125)) (node (lf 101167217803412) (lf 9150566955237920948296) (lf 101167217803412) (lf 101167217803412)) (node (lf 1585320401457315872) (lf 693629116385280008) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211591) (lf 891795196571336726) (lf 3211591) (lf 3211591))) (node (node (lf 10805829787) (lf 8043591158634331406380) (lf 10805829787) (lf 10805829787)) (node (lf 15369576645) (lf 1130496974085505032) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243913) (lf 5534689831825006821388) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473779) (lf 7305793446681575456800) (lf 3473779) (lf 3473779)))) (node (node (node (lf 11074117765) (lf 1080962874132037643) (lf 999903582692818992) (lf 11074117765)) (node (lf 1035923583015338118) (lf 9150611980239078457396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129756131049668) (lf 1130525563267301412) (lf 129756131049668) (lf 129756131049668)) (node (lf 136905775325369) (lf 5903633724897170210836) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695879) (lf 1008918476045942860) (lf 909835983359918150) (lf 1695879)) (node (lf 12819226791) (lf 1035947767908483130) (lf 12819226791) (lf 12819226791)) (node (lf 991321) (lf 138002265931850) (lf 991321) (lf 991321)) (node (lf 3162407) (lf 7305631311597431685142) (lf 3162407) (lf 3162407))) (node (node (lf 2214764553) (lf 8412490002516081475612) (lf 2214764553) (lf 2214764553)) (node (lf 12886466734) (lf 9150566957436944203852) (lf 12886466734) (lf 12886466734)) (node (lf 15369789635) (lf 7453232278088559411208) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 828750302701420570) (lf 3178833) (lf 3178833))) (node (node (lf 35736342732817) (lf 7379562415175108132908) (lf 35736342732817) (lf 35736342732817)) (node (lf 927851487757353094) (lf 1130496974353940492) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177933) (lf 8781316788803793485836) (lf 16175177933) (lf 16175177933)) (node (lf 3539325) (lf 7453250307880231714852) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9731907717) (lf 126452897726518) (lf 909834889216999492) (lf 9731907717)) (node (lf 101166882259080) (lf 1008911876090232886) (lf 101166882259080) (lf 101166882259080)) (node (lf 13893198023) (lf 1130500274902138922) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 828747003763834900) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 1026940571136852058) (lf 999917871512141912) (lf 9731940489)) (node (lf 16174686383) (lf 7527172407557188288576) (lf 16174686383) (lf 16174686383)) (node (lf 12765570287405265141786) (lf 7305541231908302716936) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260721) (lf 8781397859094644441110) (lf 3260721) (lf 3260721))) (node (node (lf 120407194837147) (lf 1116978477548388380) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115221553312) (lf 9150612001129799385178) (lf 106115221553312) (lf 106115221553312)) (node (lf 129757741859012) (lf 999900281473581064) (lf 129757741859012) (lf 129757741859012)) (node (lf 3408225) (lf 765696604417376282) (lf 3408225) (lf 3408225))) (node (node (lf 1008911880453062800) (lf 8412724198492798189612) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933703852101) (lf 1130493676490096662) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192058031) (lf 6493947545257412608012) (lf 132507192058031) (lf 132507192058031)) (node (lf 1008892087766876188) (lf 7305676356389798494246) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 1138821) (lf 1026915279751708683) (lf 909818391173873702) (lf 1138821)) (node (lf 29140078338053) (lf 98963160514612) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663051) (lf 138001461231642) (lf 1663051) (lf 1663051)) (node (lf 16175186096) (lf 7231889365801174908940) (lf 16175186096) (lf 16175186096))) (node (node (lf 112711552868493) (lf 131950724382778) (lf 107764890861636) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 1080987063388209206) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728659) (lf 16845881528) (lf 1728659) (lf 1728659)) (node (lf 3326217) (lf 7453250299084138692628) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 1117015861950873696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9150611986836148224064) (lf 1482805) (lf 1482805)) (node (lf 123160269373646) (lf 7453160220494521352200) (lf 123160269373646) (lf 123160269373646)) (node (lf 3350935) (lf 972881983183716374) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 8855446047466539712540) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505183301) (lf 1117019159479009382) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 8191246156226359771144) (lf 131407143297191) (lf 131407143297191)) (node (lf 3285391) (lf 8781442900588476366880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 981883680853491723) (lf 7453367404769078444074) (lf 2483101701)) (node (lf 125906229502117) (lf 9150503893848021368884) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921925) (lf 1130512368859136032) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 891817189219811340) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 1026930675263766600) (lf 130854635290728) (lf 647199)) (node (lf 3288719399) (lf 1008916274136809530) (lf 3288719399) (lf 3288719399)) (node (lf 5570617367) (lf 138003609010270) (lf 5570617367) (lf 5570617367)) (node (lf 3195163) (lf 972858890352525332) (lf 3195163) (lf 3195163))) (node (node (lf 253975) (lf 1117019160485757030) (lf 253975) (lf 253975)) (node (lf 170427993604118) (lf 9150593976835685220424) (lf 170427993604118) (lf 170427993604118)) (node (lf 15101313240) (lf 7231844327605877866504) (lf 15101313240) (lf 15101313240)) (node (lf 3375433) (lf 972859988790345750) (lf 3375433) (lf 3375433))) (node (node (lf 10671579287) (lf 8855247897879028072492) (lf 10671579287) (lf 10671579287)) (node (lf 13758931077) (lf 1130512367248523272) (lf 13758931077) (lf 13758931077)) (node (lf 66527500738633) (lf 6124985642184786214924) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424633) (lf 8191246169420499304480) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221798021) (lf 1116991672963498036) (lf 972874283515314224) (lf 13221798021)) (node (lf 12416589991) (lf 1080962874132480052) (lf 12416589991) (lf 12416589991)) (node (lf 129756131000460) (lf 1130500274633703462) (lf 129756131000460) (lf 129756131000460)) (node (lf 136905708208312) (lf 6493929535256949604372) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7600842271574581133446) (lf 1035940073810214988) (lf 108858631127110) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 1026943867054456890) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272265) (lf 1130534361910591562) (lf 15101272265) (lf 15101272265)) (node (lf 3326247) (lf 8191075027137100775446) (lf 3326247) (lf 3326247))) (node (node (lf 1261056276323024916) (lf 8043591149838238384156) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12819218590) (lf 9150611993433217990732) (lf 12819218590) (lf 12819218590)) (node (lf 1035953273856082082) (lf 855777396815904776) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342673) (lf 6272631660065350516762) (lf 3342673) (lf 3342673))) (node (node (lf 87046201075363972919820304) (lf 9150449846254446313516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 1130512367516958732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 6493929530858903093260) (lf 15906480301) (lf 15906480301)) (node (lf 3441023) (lf 101166076461092) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1138699) (lf 131950724382774) (lf 1071964475802632260) (lf 1138699)) (node (lf 58827831861283) (lf 981894675969933366) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714439) (lf 1130511270018580522) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 6272613642368306118676) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 119856096428122) (lf 11879456905) (lf 11879456905)) (node (lf 16174686381) (lf 8486403099391829803072) (lf 16174686381) (lf 16174686381)) (node (lf 120410684874907) (lf 5682263782215928414216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391797) (lf 7453250300183650320406) (lf 3391797) (lf 3391797))) (node (node (lf 981871590655615114) (lf 864776897476165660) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033746499) (lf 1117012562409242714) (lf 5033746499) (lf 5033746499)) (node (lf 129757741613220) (lf 891817188951375880) (lf 129757741613220) (lf 129757741613220)) (node (lf 3391845) (lf 891813891624452122) (lf 3391845) (lf 3391845))) (node (node (lf 3422855203) (lf 1026915280154820652) (lf 3422855203) (lf 3422855203)) (node (lf 57729259970569) (lf 101165137043478) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957436039342) (lf 7453178237092054122508) (lf 131957436039342) (lf 131957436039342)) (node (lf 1116978478555529244) (lf 882806693175001126) (lf 1116978478555529244) (lf 1116978478555529244)))))) (node (node (node (node (node (lf 155653) (lf 94561892663307) (lf 999900283486847014) (lf 155653)) (node (lf 11476967587) (lf 1080958476085968940) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485877828) (lf 1130514567211335702) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856913457) (lf 7453205258689818394636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155211) (lf 105557411708939) (lf 1071965575314260038) (lf 1155211)) (node (lf 783720904639398026) (lf 1080973869248479286) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192777) (lf 138000118644778) (lf 62128917192777) (lf 62128917192777)) (node (lf 3350935) (lf 7305631310497920057364) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 1026943869403299936) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 8265123235300205346880) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956382669815962) (lf 7969660047360073564168) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359031) (lf 8191147084731138834454) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236557) (lf 8265060165114212745244) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1035951066711900256) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 104462732296200) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424615) (lf 882790196339834906) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335431) (lf 1080958476085461003) (lf 792726999885283370) (lf 1335431)) (node (lf 12148056227) (lf 864790091615698996) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385855918090) (lf 999883787524096026) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 765688909446594572) (lf 811059) (lf 811059))) (node (node (lf 7526974222789667537028) (lf 1008911878707740736) (lf 999907981678854214) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 1117018059967332406) (lf 130303739125901) (lf 130303739125901)) (node (lf 14161584277) (lf 16845832272) (lf 14161584277) (lf 14161584277)) (node (lf 3326221) (lf 891813891221798932) (lf 3326221) (lf 3326221))) (node (node (lf 3556941829) (lf 125353654567012) (lf 3556941829) (lf 3556941829)) (node (lf 101716973740197) (lf 1116998268758081600) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610177917086) (lf 8781325793804024987656) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522881) (lf 882787995705966614) (lf 3522881) (lf 3522881))) (node (node (lf 1302559) (lf 8855473069064303984668) (lf 1302559) (lf 1302559)) (node (lf 112713432342723) (lf 1130480481410842632) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108012517094375590) (lf 972852292208951304) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3441009) (lf 972878685319921696) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483200005) (lf 1026919677798285323) (lf 104465954111536) (lf 2483200005)) (node (lf 56628540137507) (lf 9150566944242804670516) (lf 56628540137507) (lf 56628540137507)) (node (lf 12248998395249496195084) (lf 1130534359092019232) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958517) (lf 7453376395475658784780) (lf 958517) (lf 958517))) (node (node (lf 1433745) (lf 109958276907019) (lf 909834882237677636) (lf 1433745)) (node (lf 11879702699) (lf 981896874993221690) (lf 11879702699) (lf 11879702699)) (node (lf 1540282755513368598) (lf 1130514570298343492) (lf 1540282755513368598) (lf 1540282755513368598)) (node (lf 3490077) (lf 828747003898052630) (lf 3490077) (lf 3490077))) (node (node (lf 10604437638) (lf 131950724382826) (lf 10604437638) (lf 10604437638)) (node (lf 136352328261812) (lf 1035937872572366920) (lf 136352328261812) (lf 136352328261812)) (node (lf 1859683) (lf 6272631650169745866760) (lf 1859683) (lf 1859683)) (node (lf 3260747) (lf 999881587628425238) (lf 3260747) (lf 3260747))) (node (node (lf 14966841503) (lf 1026915279751790636) (lf 14966841503) (lf 14966841503)) (node (lf 5302198343) (lf 1130534357481406472) (lf 5302198343) (lf 5302198343)) (node (lf 61030076801067) (lf 7231790286609372577804) (lf 61030076801067) (lf 61030076801067)) (node (lf 3219847) (lf 972865487422292000) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 109960223064118) (lf 111063426596938) (lf 581639)) (node (lf 12416491657) (lf 123151745237046) (lf 12416491657) (lf 12416491657)) (node (lf 7449747535) (lf 1130512369261789222) (lf 7449747535) (lf 7449747535)) (node (lf 2048236) (lf 675621313334919188) (lf 2048236) (lf 2048236))) (node (node (lf 5435957261) (lf 1117004866834595916) (lf 1071965570348154950) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 1117018059967332410) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 1071978764957499486) (lf 1794139) (lf 1794139)) (node (lf 3440941) (lf 7969732112650693017622) (lf 3440941) (lf 3440941))) (node (node (lf 50029725442067) (lf 918820090991263772) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389105) (lf 8412724223781565628506) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 792708308187611144) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 8191102050933888303130) (lf 3359067) (lf 3359067))) (node (node (lf 123708011454621) (lf 8265060173910305767468) (lf 123708011454621) (lf 123708011454621)) (node (lf 40136939708425) (lf 1130494775867523092) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211047) (lf 675616915288408076) (lf 7584211047) (lf 7584211047)) (node (lf 774704907143184412) (lf 999903581887512612) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548871) (lf 900814488306286603) (lf 909831589474156582) (lf 548871)) (node (lf 12013854883) (lf 981883680853508148) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 1130534358420930582) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657386792662138928) (lf 738667311682322444) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1155085) (lf 123154631229498) (lf 12348883024) (lf 1155085)) (node (lf 1417261) (lf 1008926169741606966) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298454544) (lf 138001461411888) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3514795) (lf 720657311219318804) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 1035951066443415563) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 8855419045659984740416) (lf 3959857203) (lf 3959857203)) (node (lf 794719) (lf 6124994647185017716744) (lf 794719) (lf 794719)) (node (lf 3522871) (lf 101165136740374) (lf 3522871) (lf 3522871))) (node (node (lf 1279039888305635340) (lf 8412697168098940895260) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 9150666047623862812768) (lf 14161600707) (lf 14161600707)) (node (lf 13208364209916567371846) (lf 882780299124572168) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3359083) (lf 8781650062872800903194) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597579) (lf 1116987274916986924) (lf 101166479114282) (lf 1597579)) (node (lf 125906229436579) (lf 8412616116499787612212) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416439491) (lf 1130493677161185312) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 792710507210866700) (lf 2023651) (lf 2023651))) (node (node (lf 139275) (lf 105562445267008) (lf 118760007204944) (lf 139275)) (node (lf 792728653582860428) (lf 131948912394294) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118761350267028) (lf 16845832296) (lf 118761350267028) (lf 118761350267028)) (node (lf 3260687) (lf 101165002719252) (lf 3260687) (lf 3260687))) (node (node (lf 99516339626117) (lf 1117018060974129252) (lf 99516339626117) (lf 99516339626117)) (node (lf 101167217918116) (lf 8265123239698251857992) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332689952801) (lf 7231817306008113594376) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 891795194960723990) (lf 3227973) (lf 3227973))) (node (node (lf 2080595991) (lf 9150666010240467468316) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 1130491476527284232) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 972852293282758664) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359091) (lf 999903581619077152) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074084997) (lf 98965107064884) (lf 891817191635730480) (lf 11074084997)) (node (lf 11745419427) (lf 8486529193584326639668) (lf 11745419427) (lf 11745419427)) (node (lf 112713566560397) (lf 138001461313572) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988130267224) (lf 8781559983183671934988) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695883) (lf 1117002667811340360) (lf 107759119499332) (lf 1695883)) (node (lf 11745452199) (lf 1117004865827602490) (lf 11745452199) (lf 11745452199)) (node (lf 794713) (lf 1130525565549002822) (lf 794713) (lf 794713)) (node (lf 3277089) (lf 828750302432985110) (lf 3277089) (lf 3277089))) (node (node (lf 2214780937) (lf 1117024658312331376) (lf 2214780937) (lf 2214780937)) (node (lf 172627285327898) (lf 1117002666804592712) (lf 172627285327898) (lf 172627285327898)) (node (lf 7181492323) (lf 828753600028393480) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 6125039693076896153626) (lf 3457357) (lf 3457357))) (node (node (lf 6509830175) (lf 981879282807029804) (lf 6509830175) (lf 6509830175)) (node (lf 127007083520195) (lf 1130491476795719692) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545428901930) (lf 7969660049559096819724) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441021) (lf 855775199671664676) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1630343) (lf 123154362794038) (lf 12752191592) (lf 1630343)) (node (lf 96768164659336) (lf 900825483422728246) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 1130525563401519142) (lf 6375989319) (lf 6375989319)) (node (lf 25636487262) (lf 6051225691885624573972) (lf 25636487262) (lf 25636487262))) (node (node (lf 3288604689) (lf 1008926169741606923) (lf 118754235842640) (lf 3288604689)) (node (lf 11216124835161333661712) (lf 131948912394298) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1558297154224275482) (lf 6272523563778688778248) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 7305658333195195957270) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897477251082) (lf 1116978477548355612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115624272048) (lf 9150593986731289870426) (lf 106115624272048) (lf 106115624272048)) (node (lf 13134604255219358924836) (lf 909828288926007304) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3490139) (lf 7231889373497756303386) (lf 3490139) (lf 3490139))) (node (node (lf 1008911880453079196) (lf 981879283881033772) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57730333745223) (lf 1130534358286712852) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927727) (lf 5903651734897633214476) (lf 7449927727) (lf 7449927727)) (node (lf 900805696441352220) (lf 90166933454884) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 548899) (lf 1008900880973791243) (lf 1071961176059789350) (lf 548899)) (node (lf 8338730055520019054755) (lf 900818886352912436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972888033719779464) (lf 1130496975293464602) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175186156) (lf 8191102043237306908684) (lf 16175186156) (lf 16175186156))) (node (node (lf 81000833945388945089052676) (lf 7114014731) (lf 1071978769453793374) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 1080983764853276726) (lf 26941055082509) (lf 26941055082509)) (node (lf 680003) (lf 1130525564072607792) (lf 680003) (lf 680003)) (node (lf 3211529) (lf 6494019607249497178132) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 1080987064931844192) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 9150593972437638709312) (lf 12148170915) (lf 12148170915)) (node (lf 778319) (lf 855766401699463176) (lf 778319) (lf 778319)) (node (lf 3473723) (lf 1071957876451164182) (lf 3473723) (lf 3473723))) (node (node (lf 88521223397517) (lf 8412724189696705167388) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 1117018059967381604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 7453376393276635529224) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506539) (lf 855780696961450016) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7158066364012550996100) (lf 900818890580885556) (lf 999903582290165802) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 9150485879449511854132) (lf 15369412773) (lf 15369412773)) (node (lf 981896882577490058) (lf 138001058627616) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056403) (lf 101164465651724) (lf 2056403) (lf 2056403))) (node (node (lf 647179) (lf 981894675969933323) (lf 118760007336024) (lf 647179)) (node (lf 1062946280693858444) (lf 981890277923356730) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376071191) (lf 111063426048074) (lf 6376071191) (lf 6376071191)) (node (lf 3424537) (lf 8191246162823429537812) (lf 3424537) (lf 3424537))) (node (node (lf 810733704834072708) (lf 126453166194790) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 170427993702438) (lf 8412724213885960978504) (lf 170427993702438) (lf 170427993702438)) (node (lf 1585320401457250336) (lf 6493974564656153624584) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227975) (lf 8781541974282720559126) (lf 3227975) (lf 3227975))) (node (node (lf 10805829783) (lf 8264952087519248678956) (lf 10805829783) (lf 10805829783)) (node (lf 13490495621) (lf 1130500272620437512) (lf 13490495621) (lf 13490495621)) (node (lf 66527500755017) (lf 5682263784414951669772) (lf 66527500755017) (lf 66527500755017)) (node (lf 3252619) (lf 882793493264105504) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 1080962875944468532) (lf 104465416650800) (lf 13221601413)) (node (lf 11879637157) (lf 1035926877456089140) (lf 11879637157) (lf 11879637157)) (node (lf 112713499443340) (lf 137999715991588) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712122584) (lf 6051207677487115059220) (lf 16712122584) (lf 16712122584))) (node (node (lf 1433759) (lf 1026932871938015243) (lf 8781560015069509140550) (lf 1433759)) (node (lf 16040452263) (lf 119853881704506) (lf 16040452263) (lf 16040452263)) (node (lf 6510288969) (lf 999910175803162698) (lf 6510288969) (lf 6510288969)) (node (lf 3211559) (lf 7453205264187376533526) (lf 3211559) (lf 3211559))) (node (node (lf 5972959253) (lf 8855211860285916020764) (lf 5972959253) (lf 5972959253)) (node (lf 12886466718) (lf 9150593979034708475980) (lf 12886466718) (lf 12886466718)) (node (lf 15369789603) (lf 747672311913824264) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 855771900465643546) (lf 3211601) (lf 3211601))) (node (node (lf 53330676293661) (lf 8043645201829859950636) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 1130500272888872972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 5682272791614206427148) (lf 16175177901) (lf 16175177901)) (node (lf 3359103) (lf 765702103586127908) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13490004101) (lf 126450682740747) (lf 107764488208452) (lf 13490004101)) (node (lf 1400875) (lf 105560230330422) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 138001058709546) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 855768601528057876) (lf 3195139) (lf 3195139))) (node (node (lf 10805715085) (lf 1035947767908483083) (lf 8781650096957661364312) (lf 10805715085)) (node (lf 132504104607919) (lf 8043681241621995257920) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245066955) (lf 7453115184498247565320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 6494019608349008805910) (lf 3309873) (lf 3309873))) (node (node (lf 120407060603027) (lf 8043645193033766928412) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 1035947768177016922) (lf 1597507) (lf 1597507)) (node (lf 129757741858980) (lf 101164197412872) (lf 129757741858980) (lf 129757741858980)) (node (lf 3490145) (lf 8191120065332397817882) (lf 3490145) (lf 3490145))) (node (node (lf 1335331) (lf 8486511174787770613804) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 1130494776001740822) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957436235982) (lf 828747003226963980) (lf 131957436235982) (lf 131957436235982)) (node (lf 1026906486276390940) (lf 8781415882289246978086) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1204357) (lf 1035922479140667403) (lf 8781559997477323096102) (lf 1204357)) (node (lf 55528894341157) (lf 1116991671687921716) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 1130511268944838682) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175169712) (lf 7305676342096147333132) (lf 16175169712) (lf 16175169712))) (node (node (lf 95118293049477) (lf 136347495383051) (lf 999906882167226436) (lf 95118293049477)) (node (lf 97318390292645) (lf 1117015860944044086) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 108864000139334) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 828759098391920660) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 1117015860944044043) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703204) (lf 1035933474525855808) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008928926708908190) (lf 675614716265152520) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375425) (lf 999903580947988502) (lf 3375425) (lf 3375425))) (node (node (lf 87971467575444) (lf 9150593952646429409308) (lf 87971467575444) (lf 87971467575444)) (node (lf 11953832472922519257092) (lf 9150666050922397696102) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 891787499989942280) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309935) (lf 104465953980448) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630585349) (lf 981883684142137396) (lf 8781541985277836836906) (lf 4630585349)) (node (lf 125905692565637) (lf 8265123228703135580212) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 1130514567882424352) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 909831587729326092) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1026930672914726923) (lf 891820483728162884) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1026930672914726970) (lf 7449485359) (lf 7449485359)) (node (lf 6375923735) (lf 12751642728) (lf 6375923735) (lf 6375923735)) (node (lf 3244315) (lf 8781650059574266019860) (lf 3244315) (lf 3244315))) (node (node (lf 450583) (lf 1117019159478976523) (lf 450583) (lf 450583)) (node (lf 12953526453) (lf 8486529204579442917448) (lf 12953526453) (lf 12953526453)) (node (lf 123709958062240) (lf 7305631303900850290696) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457353) (lf 82470352060438) (lf 3457353) (lf 3457353))) (node (node (lf 12819095707) (lf 9150395803058917769260) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 1130514566271811592) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642313) (lf 6272559594774731063308) (lf 66528037642313) (lf 66528037642313)) (node (lf 3449251) (lf 891800694129475616) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 9328607286) (lf 8781623053369664536624) (lf 1105927)) (node (lf 11879637129) (lf 1116991671688314932) (lf 11879637129) (lf 11879637129)) (node (lf 1695823) (lf 101166210785318) (lf 1695823) (lf 1695823)) (node (lf 16711876792) (lf 828744804740546580) (lf 16711876792) (lf 16711876792))) (node (node (lf 1187857) (lf 112157300195339) (lf 8191327255104513048646) (lf 1187857)) (node (lf 62126769446959) (lf 1035951066443415610) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711950553) (lf 138003608223824) (lf 16711950553) (lf 16711950553)) (node (lf 3162411) (lf 720658410730946582) (lf 3162411) (lf 3162411))) (node (node (lf 1261056275651919880) (lf 8264952078723155656732) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581121) (lf 8855473095452583051340) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 7305676339897124077576) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 6493992588950267789338) (lf 3359063) (lf 3359063))) (node (node (lf 106113677910173) (lf 8412616112101741101100) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646665) (lf 1130514566540247052) (lf 1646665) (lf 1646665)) (node (lf 1080994217999302828) (lf 828744804203675660) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3473791) (lf 1071957877390688292) (lf 3473791) (lf 3473791)))) (node (node (node (lf 106507) (lf 136347495350279) (lf 909835988728627270) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1008916274136809526) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1130512369530224682) (lf 16040845519) (lf 16040845519)) (node (lf 3285391) (lf 6493974571253223391252) (lf 3285391) (lf 3285391))) (node (node (lf 11879587985) (lf 1080983764853276683) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607917) (lf 900825485704495168) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331868874) (lf 6493920521460625080328) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3424565) (lf 7969759134248457289750) (lf 3424565) (lf 3424565))) (node (node (lf 981870491076804746) (lf 9150449837458353291292) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5570617411) (lf 9150666044325327929434) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 909831587460890632) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 101165405175834) (lf 3424613) (lf 3424613))) (node (node (lf 6644080675) (lf 9150611975841031946284) (lf 6644080675) (lf 6644080675)) (node (lf 57730333810761) (lf 138001058545686) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080995317645164718) (lf 6272613637970259607564) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1116978478823964700) (lf 891813892429758502) (lf 1116978478823964700) (lf 1116978478823964700)))))) (node (node (node (node (node (lf 286725) (lf 94567328596012) (lf 101166210678822) (lf 286725)) (node (lf 12013838499) (lf 1116987273641803820) (lf 12013838499) (lf 12013838499)) (node (lf 99135164195684672269221896) (lf 137998776270870) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856716849) (lf 6272631652368769122316) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 105562444922938) (lf 111063023091786) (lf 1269899)) (node (lf 95669055742090) (lf 1117002666804314166) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553310987325458780586000) (lf 1130534359763107882) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3416479) (lf 7453205263087864905748) (lf 3416479) (lf 3416479))) (node (node (lf 5570224147) (lf 1026943867054456843) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607889) (lf 8412697187890150195264) (lf 132504104607889) (lf 132504104607889)) (node (lf 1826911) (lf 666607518621007880) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 104465953898518) (lf 3408183) (lf 3408183))) (node (node (lf 15944730714125) (lf 8855355975473992138780) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 9150621011627589025888) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 1071961174046523400) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457383) (lf 8191246166121964421146) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597575) (lf 1116987273641295879) (lf 104465954062378) (lf 1597575)) (node (lf 15369281699) (lf 9150449850652492824628) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 1130525562596212762) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 8781415867995595816972) (lf 679987) (lf 679987))) (node (node (lf 7527046280383705464964) (lf 1008911876090232843) (lf 108864402686022) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 126450951569462) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564237461) (lf 138003206307928) (lf 14564237461) (lf 14564237461)) (node (lf 3162383) (lf 101165002522644) (lf 3162383) (lf 3162383))) (node (node (lf 99516339626131) (lf 1080989262411497483) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 9150666030031676768320) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843297) (lf 6272586614173472079880) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 7969876227838769135638) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 9150620974244193681436) (lf 2214846491) (lf 2214846491)) (node (lf 13490495683) (lf 1130484879457419272) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720617126) (lf 999873890375827464) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457393) (lf 101165808025632) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630814725) (lf 1026919680415924276) (lf 972878686393663536) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 8412724202890844700724) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920104460) (lf 1130494776941264932) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712130791) (lf 8191246158425383026700) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 1080973870792310856) (lf 909834883848290372) (lf 1695889)) (node (lf 11879702695) (lf 1008918473160097850) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 1130514570432561222) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 6125039690877872898070) (lf 3522845) (lf 3522845))) (node (node (lf 2214780949) (lf 136347495776267) (lf 2214780949) (lf 2214780949)) (node (lf 32439015923739) (lf 8855473093253559795784) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 8781650060673777647638) (lf 3342667) (lf 3342667))) (node (node (lf 8191210140627843104918) (lf 94565113970732) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630151028807) (lf 666609718516678668) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 7305577262904345001996) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375485) (lf 999887085186564128) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122439) (lf 109955995058187) (lf 12752191568) (lf 1122439)) (node (lf 12416589961) (lf 7114014774) (lf 12416589961) (lf 12416589961)) (node (lf 5302214727) (lf 1130514568285077542) (lf 5302214727) (lf 5302214727)) (node (lf 25636487262) (lf 7969669061156398088212) (lf 25636487262) (lf 25636487262))) (node (node (lf 2214731785) (lf 1117004867103031372) (lf 111057654382666) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 126450951569466) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 1130534363252768862) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 8191093041535610290198) (lf 3457325) (lf 3457325))) (node (node (lf 50031738724379) (lf 981870486713974812) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389089) (lf 8486511200076538052698) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134604255219359170628) (lf 104465953783816) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391835) (lf 6494019610548032061466) (lf 3391835) (lf 3391835))) (node (node (lf 123708011454609) (lf 9150503889449974857772) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852103) (lf 1130496974890811412) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960551) (lf 8191029985643268849676) (lf 7449960551) (lf 7449960551)) (node (lf 810733704162213916) (lf 104464611344420) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 286731) (lf 981879282806915079) (lf 972881984257458214) (lf 286731)) (node (lf 15235080355) (lf 1008905279020384308) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 1130491477735243802) (lf 119310502109321) (lf 119310502109321)) (node (lf 1657386792661942320) (lf 828753600296828940) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 42333143932933) (lf 125351036928011) (lf 999917876880851032) (lf 42333143932933)) (node (lf 26941055131685) (lf 1026940568519524406) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461164236816) (lf 1130512369932877872) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3547567) (lf 6272631656766815633428) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 1035951068926492768) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 9150566950839874437184) (lf 3557187603) (lf 3557187603)) (node (lf 6510338079) (lf 6272568599774962565128) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 972878684648833046) (lf 3359035) (lf 3359035))) (node (node (lf 1279038238836817932) (lf 8486484144393913319452) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 8855473108646722584676) (lf 15235342531) (lf 15235342531)) (node (lf 13208364209916567371814) (lf 7969876220142187741192) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3391851) (lf 828753601639006240) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 98965106638900) (lf 891817191233077290) (lf 1335443)) (node (lf 12148121765) (lf 8486403092794760036404) (lf 12148121765) (lf 12148121765)) (node (lf 8043708269824413548682) (lf 1130494776672829472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 104465953816588) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 1116998269764829248) (lf 122058542137424) (lf 253969)) (node (lf 1062946280693907620) (lf 136347495776310) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14094467220) (lf 138004682702958) (lf 14094467220) (lf 14094467220)) (node (lf 3293455) (lf 104463537602580) (lf 3293455) (lf 3293455))) (node (node (lf 10537312389) (lf 1117018059967332363) (lf 10537312389) (lf 10537312389)) (node (lf 101167217918100) (lf 8412697192288196706376) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332287299617) (lf 7305604282303086018568) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342661) (lf 7969885235038023893014) (lf 3342661) (lf 3342661))) (node (node (lf 6375596059) (lf 7379508371979579588652) (lf 6375596059) (lf 6375596059)) (node (lf 13758963909) (lf 1130493675550572552) (lf 13758963909) (lf 13758963909)) (node (lf 57731273498697) (lf 999873891047030792) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391859) (lf 104464342908960) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221568645) (lf 98963160465419) (lf 909831590145245232) (lf 13221568645)) (node (lf 15503515811) (lf 1026919678201331764) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871693) (lf 1130512369127571492) (lf 130305886871693) (lf 130305886871693)) (node (lf 206716307144808) (lf 8781650055176219508748) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1302663) (lf 1117002668079775816) (lf 972885278631592004) (lf 1302663)) (node (lf 12819226795) (lf 1008926169741606970) (lf 12819226795) (lf 12819226795)) (node (lf 8120901705) (lf 138001997692998) (lf 8120901705) (lf 8120901705)) (node (lf 3195173) (lf 855771900197208086) (lf 3195173) (lf 3195173))) (node (node (lf 5972959255) (lf 7527046286976412385308) (lf 5972959255) (lf 5972959255)) (node (lf 1414162721943142426) (lf 9150666034429723279432) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181459523) (lf 855775197792616456) (lf 7181459523) (lf 7181459523)) (node (lf 3490125) (lf 6272613645666841002010) (lf 3490125) (lf 3490125))) (node (node (lf 4362346525) (lf 1008900880973905964) (lf 4362346525) (lf 4362346525)) (node (lf 127007486189767) (lf 1130493675819008012) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630361895557480490) (lf 8191020978444014092300) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473789) (lf 828755800930730020) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122313) (lf 123151745204235) (lf 130854635896942) (lf 1122313)) (node (lf 101166211170440) (lf 918839882200645686) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731143) (lf 137999850209318) (lf 7449731143) (lf 7449731143)) (node (lf 25636487262) (lf 6272586620770541846548) (lf 25636487262) (lf 25636487262))) (node (node (lf 5436088337) (lf 1008926172627337306) (lf 1071975465952673872) (lf 5436088337)) (node (lf 11879702701) (lf 136347495776314) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224209946) (lf 6493884492663606050824) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 7969741119849947774998) (lf 3211569) (lf 3211569))) (node (node (lf 85232590957989897410068490) (lf 981870486714007580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272032) (lf 1026940568922259546) (lf 106115624272032) (lf 106115624272032)) (node (lf 125909316706469) (lf 101164197216264) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 7305676349792728727578) (lf 3318163) (lf 3318163))) (node (node (lf 8265006124671624773776) (lf 8855419034664868462636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166964745) (lf 1130488178931875862) (lf 48933166964745) (lf 48933166964745)) (node (lf 110620845065368920025317422) (lf 6051225687487578062860) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 981870490002604060) (lf 828755801064947750) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900883859898412) (lf 7453376409769309945894) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 981883680853540916) (lf 1351717) (lf 1351717)) (node (lf 118760746303624) (lf 1130500273828397082) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507124990128) (lf 828755799320117260) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81000834017446539126980612) (lf 9329000506) (lf 130854232637544) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 1117012562409111606) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1794259) (lf 138000521297968) (lf 1794259) (lf 1794259)) (node (lf 3227913) (lf 828755799856988180) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 1080987063388209163) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 1026926275271098432) (lf 12148170899) (lf 12148170899)) (node (lf 778271) (lf 7231799291609604079624) (lf 778271) (lf 778271)) (node (lf 3506491) (lf 891817189890899990) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 8486511165991677591580) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 9150666049822886068324) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 891787498379329544) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539307) (lf 792721500716531744) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1089541) (lf 900818886352863243) (lf 104465013997610) (lf 1089541)) (node (lf 15369281669) (lf 8486421107193269551156) (lf 15369281669) (lf 15369281669)) (node (lf 981897982089117834) (lf 104464343015456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056371) (lf 101164465848332) (lf 2056371) (lf 2056371))) (node (node (lf 647175) (lf 981894679258415176) (lf 122058542219358) (lf 647175)) (node (lf 1433647) (lf 1008911876090232890) (lf 1433647) (lf 1433647)) (node (lf 5973270551) (lf 138002266832970) (lf 5973270551) (lf 5973270551)) (node (lf 3490073) (lf 891794097059708948) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 1080990361923141643) (lf 1237015) (lf 1237015)) (node (lf 170427993702422) (lf 8486511190180933402696) (lf 170427993702422) (lf 170427993702422)) (node (lf 1585320401054597152) (lf 828750301493461000) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293511) (lf 909809593470238742) (lf 3293511) (lf 3293511))) (node (node (lf 12819112095) (lf 8412526040109193527340) (lf 12819112095) (lf 12819112095)) (node (lf 125907571875973) (lf 138001058430984) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642341) (lf 5903624713299868942348) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375481) (lf 882793494874718240) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074183301) (lf 1116991672695062580) (lf 972874282441506864) (lf 11074183301)) (node (lf 12416508069) (lf 8855473082258443518004) (lf 12416508069) (lf 12416508069)) (node (lf 129756131049612) (lf 1130534359360454692) (lf 129756131049612) (lf 129756131049612)) (node (lf 16712122552) (lf 6124994653782087483412) (lf 16712122552) (lf 16712122552))) (node (node (lf 1695903) (lf 1026932874555457612) (lf 972886377069412422) (lf 1695903)) (node (lf 16040583343) (lf 1080983764853276730) (lf 16040583343) (lf 16040583343)) (node (lf 8120967257) (lf 1130525565817438282) (lf 8120967257) (lf 8120967257)) (node (lf 3227943) (lf 720658409120333846) (lf 3227943) (lf 3227943))) (node (node (lf 5972860937) (lf 9150359765465805717532) (lf 5972860937) (lf 5972860937)) (node (lf 105565935485086) (lf 8486529206778466173004) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007363) (lf 8781397851398063046664) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 7305631313796454940698) (lf 3244369) (lf 3244369))) (node (node (lf 4362346513) (lf 8412580083304722071596) (lf 4362346513) (lf 4362346513)) (node (lf 1035937878814244998) (lf 138001058463756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 6051207673089068548108) (lf 15906676941) (lf 15906676941)) (node (lf 3383707) (lf 855780697229885476) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490069641) (lf 9329000502) (lf 999906881764573252) (lf 13490069641)) (node (lf 58827831877675) (lf 1116998268757737526) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 104465014104106) (lf 16040714443) (lf 16040714443)) (node (lf 3219847) (lf 7305604288900155785236) (lf 3219847) (lf 3219847))) (node (node (lf 11879456909) (lf 1035947770391609434) (lf 1071975465952804952) (lf 11879456909)) (node (lf 12953460909) (lf 8265042170506912530496) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 630578721601978376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326257) (lf 828755799991205910) (lf 3326257) (lf 3326257))) (node (node (lf 711654513434574986) (lf 8265006121918684200988) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 8855473103149164445786) (lf 4765294659) (lf 4765294659)) (node (lf 125909249589412) (lf 1071957875511640072) (lf 125909249589412) (lf 125909249589412)) (node (lf 3514795) (lf 8781415875692177211418) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 8855446056262632734764) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1130496975025029142) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957436235950) (lf 855768600991186956) (lf 131957436235950) (lf 131957436235950)) (node (lf 1035913683047514123) (lf 828759099599880230) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1335429) (lf 1035922481624170540) (lf 999890383050244134) (lf 1335429)) (node (lf 55528894275589) (lf 7379562419573154644020) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979623499) (lf 1130512368456482842) (lf 58829979623499) (lf 58829979623499)) (node (lf 958563) (lf 7453250294686092181516) (lf 958563) (lf 958563))) (node (node (lf 112711552835717) (lf 136348770959418) (lf 107764891058244) (lf 112711552835717)) (node (lf 97318390292621) (lf 1035953265466703926) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 138001998348358) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 855780696156143636) (lf 3195149) (lf 3195149))) (node (node (lf 3556941843) (lf 1117015862219309152) (lf 3556941843) (lf 3556941843)) (node (lf 1387172460461703188) (lf 8855473088855513284672) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123160269373598) (lf 7969669054559328321544) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408193) (lf 104463671820310) (lf 3408193) (lf 3408193))) (node (node (lf 87971467575436) (lf 8486529180390187106332) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926681079912863791333380) (lf 1117024657037197418) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846534) (lf 8781541966586139164680) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342703) (lf 882806692772347936) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409392645) (lf 1008905281637974068) (lf 909820588586516522) (lf 1409392645)) (node (lf 125906229436549) (lf 8412697181293080428596) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 137999447359520) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126035161941164210) (lf 999903580276899852) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1187979) (lf 1035937874518523976) (lf 7969885260326791331908) (lf 1187979)) (node (lf 3154468903) (lf 1035937872303685690) (lf 3154468903) (lf 3154468903)) (node (lf 1540282755513466950) (lf 16845881448) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3277083) (lf 5903651740395191353366) (lf 3277083) (lf 3277083))) (node (node (lf 86871553228934) (lf 1117019160754192486) (lf 86871553228934) (lf 86871553228934)) (node (lf 136902151184565) (lf 1026930673317609544) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101313184) (lf 720650712538939400) (lf 15101313184) (lf 15101313184)) (node (lf 3539273) (lf 1071939182068891670) (lf 3539273) (lf 3539273))) (node (node (lf 14966579355) (lf 900814488306368556) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 137997836746760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 6493920523659648335884) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473785) (lf 87967910199328) (lf 3473785) (lf 3473785)))) (node (node (node (lf 73735) (lf 105562176487478) (lf 999895881279586352) (lf 73735)) (node (lf 12416508041) (lf 9150666023434607001652) (lf 12416508041) (lf 12416508041)) (node (lf 5436465227) (lf 138001058676774) (lf 5436465227) (lf 5436465227)) (node (lf 2056411) (lf 855766402504769556) (lf 2056411) (lf 2056411))) (node (node (lf 1140957193) (lf 112159515033676) (lf 972886378143219782) (lf 1140957193)) (node (lf 62126769446957) (lf 123152416636986) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711885001) (lf 16845176912) (lf 16711885001) (lf 16711885001)) (node (lf 3195179) (lf 6272631657866327261206) (lf 3195179) (lf 3195179))) (node (node (lf 1261056276323008520) (lf 8855247889082935050268) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 21475369008) (lf 9150621000632472748108) (lf 21475369008) (lf 21475369008)) (node (lf 57731139264581) (lf 7453250292487068925960) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408215) (lf 828753601236353050) (lf 3408215) (lf 3408215))) (node (node (lf 123708011454623) (lf 8486403088396713525292) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453701) (lf 76973666336780) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 7231799293808627335180) (lf 1957999) (lf 1957999)) (node (lf 3506559) (lf 891817190830424100) (lf 3506559) (lf 3506559)))) (node (node (node (lf 221195) (lf 136348502523958) (lf 108863999836230) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1026930672914726966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 1130514568553513002) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293443) (lf 828750302298767380) (lf 3293443) (lf 3293443))) (node (node (lf 792721505079361672) (lf 1080983766665396314) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030833297) (lf 8855337980866691924032) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331868826) (lf 828743704423596040) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3473717) (lf 8191120063133374562326) (lf 3473717) (lf 3473717))) (node (node (lf 981871590588432522) (lf 8265042150715703230492) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5570650179) (lf 1026943867457142880) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616163) (lf 104462732099592) (lf 61029942616163) (lf 61029942616163)) (node (lf 3457381) (lf 999900282681540634) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 1035922479409578028) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 138001461198870) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407076245678) (lf 828750301761896460) (lf 131407076245678) (lf 131407076245678)) (node (lf 810742494416699403) (lf 909828290939273254) (lf 810742494416699403) (lf 810742494416699403)))))))
set_option maxRecDepth 524288 in
private def p33161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac4f6c60519091afe3cd86be801b00bc8cd8033003e198c169808523560abc407865f049e0d4c8c7835b06ba029c05180d7034a07140e081b70872060421b837304be185c0068bed17f22fcc5f78c0518120a3c2e384e713d92fb60308be30b8e2fb450285e513fd2fb62e3865f17da0a3c6088c5318aa139c3028b7897db30cc0a68bb4801b00345fb4be3858202046488c51187a335c14780ed08e2468a006cc3118e630546418c7f01da0af403f810508e2139c006480f8cc6203c5f1808517da31c41698caf055e46ae105828a98e32fb4407866318e206948d58c45238e0abc64cc2cf06b531c66388c99195f46e41a94c7197da31c45f18085101e0a3433182d9055e0b3c145802f233630ac03f91d5190e03b462291c1195d47561678be3010a0a2c012918f08ba465406d81c519cd321e15d806323a2468a5f6cbed034a2f8c40782a1190e02041538c990572071467391950382303403081b7188a03b405e86a70ce61bb414691d385ca47461ae8352939b273436951af832a47125f6d1af17da47445e24bed86b603445f651d184ca32ba66dc7c30da52f8e5f180c919b52f8e40791cf238e31143318be30566336c0e08c0d029a474266dc80f239e0b2466d51d184c62f1266dd1b906ad315e3e286ba97c72f8c40791cf238e311407091ab059201f4146865f053a0a2c62b802f006601048cd8c2b030a024c34e86730d7247441ab80d7038a070421b8ce7181a336c08284e702d5474640791b9239f198c15882b501120b3c102828aa39b11d429251cb8f861cc28e4c46100ca06bc05e86a70ce61d4c28484868e8b05ac05e86bb0cfb1f14354400d82d61aec35f86770cfa1aa43a280bd001a108a8e3c1b705920da41ab480f901e32ba8e2c65f237f021c0bd519986b60b241b9480f901e019c0688bc5238246fc622480fa33247044078c9923870d941a951c1836e0d9c1ab480fa366321c407828f18ae46646228265178a46fe1ad81c123630534606519b837a461a8ccc80f2366321c06a82c919320a3c62b835306ce31145f6826517892fb60a9814d17da3034670c109027d27363e18692901f338440789cd06a5203e32f8813101e46c48d98c87018607140e081bd036e339c6068c2b020a466c8df49cd86b60d748d98c870cbe33844e689ed04f2204c40791b101024662670d1b319c2321a8ccc0c501b20b2464c9199188a0d9c65751bf99b62d7c25e8cd0a3730d9465751b3811246ca670c08106a60d748dc91b106b60adc16982c918e232640318ce0a33b03642924ce1a33a338289bc08b226d46f634086d8a37715242e4916ba2d61e328dcc1c50a26339a8dbc7d90f1f1f2c3c751b58db202f434086aea34b197c8d251b3859e0a1a8d8d1ab235f311465791ad86ce0d4a8d5c1a50cbe069c0d48c2b181a46a604391a4a34f07fc12351a5822205fa8d1c2e5234302f48cfc6ed0f861a9a8cec65f01e20b9437686730d4e02f422f84612325466632f80ed05ca1bb437986730cfa1a9c36680bd232a339c290852703b606048cc817b1855466e6158c452332465403f865f09ce27b44e6827902d61aec33b86a9017a03bc67051998302060c0c28bed17c6465e02880a2a32b197c2368469232733445af8cdaa323033c068835aa31f030c3d3c0c506b51a2e34587a6a31b443c326518ba2da19a28c4c23516b1461e32f9185810e05fa8c1c4790a490d5623c853a86a70d5406a8352a2cb035c1ab470d875e12a2347c68f0e19083e8b2870e841b0834107863ea30345a4298517f8686195a8bec4df0ca945ee03b8412a2f307442995177a2da19aa8bac1670315449e3dc86878d0e1f2489351738f721bee3e586faa2e30f2425f516f81b2148a8b6c7d522d71a443e3c7c70cc145a68af87728e3b1a4438e47cd8e3a1c163eb87048dfb1f3433046898dfa0d843448720a2cf1f548b2c7d70df1458e18f82098cc2082437e516186c21c7c8afc6870f9219823d8c13d066d1ade3d886288d1b1a3435b47658fae1d928aec1e50a85456e3448709066d1d763eb875ca2b31ef437e42f5860e0bd406d5157805e00c42ad5155899a454e09e84c085070b3c1415151859a0a128a7c62d229b137432a4b5f811611cc1c5843696b30cf41964b5796ae2d642d585b716bd2d665b185ad16b92d5e5ad8b590b622d5a8a5d14b1b4a0fa46cc514ba28636a41f68d96a2930b9c8a3c6d30f861bb28a2c0c701ae07aa8a1c3fd07ce36721e9c06d07a5450603380f900f144fe06680d3006944f6321856d227719843be82098f7a1f32103c207041218fa89cc06d08e60f4a89bc475086d44d623e80daa26706e428e465b8c8e196a0f9c0f900ce103c03c41ed83e6030c0f6513189c21972897c0fd061144b63e187528bfb0b2c2fe451f977a139c5e0451b8a3e035c28d512b8cc20d7c3e487cb0e3d19463e486870f721942894c4d70ca1449e3208660a24b18d43325123883e13ac890c6610eca447e3eb87c6a23b0b44143511b8c82193c2b491198f721dee3e5877aa22f198437387a90f9d44562ed8664a227193c888c669221f1edc886c7d70fa9442e32084d30ca1442608c8178a20f126424d8034a20b1904328510385be1842880c311069142e685c90a50b16404287fc20b059a094a87ec509092613aa326c6410c9943ee240848516a9) (ReplayFast.packedGroup 6 0x2f435386ab0ce619ec37686d7192e0d4c1ae85e505d519de90f82811762018c407846b01061e6415e8b5d236646b433b8c31035202f4355867b0dae05345d98265190a31242c181f7049119de4078799191e020c2358bb10502487c5ae91ad13da46cc8ee8063057a06dc8e08367018a03640f481810cee46bc0c98bd317ce0a54624826502922eca33bc0830cbe2fcc60a80bd0d5219dc35d816b09ce149464151ada36603c464049eda36627b40d491ad186127b603182bd13da46825aed21f05022ec4031880f08d6020c6478799057a198c14691cf16ba0abc1328c851766181407491a1034a06a45f991af18612d768e78085051a487c5d8880f08d6020c3cc800d0cc6197c319862b059e0a2c8f0802f2336488464380ed181e185c2d08c430c0a160c5bb91fd1732107c0508b5ca44306a40d68c0ea43f2ec4407846b0106323c3cc800d243e2fdc04482cf050e0a2c8f0828d005e2fc48cd80ed17de069c643521f8b8e2f5a90ec6df23b347641734bd78cc618cc31586170b42302c290c6050b062e62140cc8f17fa475c8f080d9036e0d4c14081ad0362197c60c852119550a0664791d723c20b3c1a9835d036e203c235879918ea2f8c5eb91af1832203c8eb91e1059e31d42e38bb108d6020c3cc82bd0cc6186465280f10c0e0a0290dc28f179d48660259140976300345d88c5ea42f197c0d681b1182631b4290c52123892ec60068bb1235a30ba5d8c80f001a1e64647921718b22fd4030846b01060af407681a918de18148d0828f188e09940a68bb0a42f2fd4030846b01060af404482cf050e0a2c146802f2336304c0d691e1185e03b48d0860518dd4856633858b198d484e3e2869ea343468417351d18b16160c667428183fe018c32f8b79050219cc37691d105d5447e0788c688fab18a4330911f0f590a0635386dd017a05a414046918d221f543355211a21a1de2907d13b0ad1483602980a2a417020403181ff192e09fc36a92098f8a1b7a8ead1d50dad46960f283729847018c64b473988f2478a170c2bd0cbe181c8ff82e104ee2dd404091a518d233246118c9708de1ce436b5207a3da2e62902cc67177a325c074914893ff27fc2f180b6a4071a9c3e1869ca403021402480a2a3ff178c57351fd8cbe2ddc5748167134947ee01c8caf00e2092434980150ce61cc41e547398cf605a48fc46858e7202f434286b0995f1b4c36c86730d021a4c39b8caea3f31aac05e51f7977e0af432f8c4b182a31f46408bb308de181c5bb8ae902d247d605e86a70d5619cc33d86930e6a32be6578070a3e702f41e586ab23df1ed439a51eb83820d6a8e6c6d90ede1cda8d2c06300ca3192669c081057a197c66984650c0e2e645bb8ae904ee0b9c37686730d4e1b4c05e8c9702d2304a669c65f18d2332464b846f0db21a0439b83cb06f647346694c9983ea0a2a64bc1ff0491323e0e08bd580d205123cccbd50f322ed407391a5186532260cc81e88f3300344078c8f1932322462d8c7303fe47ac16180630cc618cc31582650c2e168464b82af0b06092436b867b0f32324c3018a010bde47b613b8ae8991f2f540db8c3301de324a616c4bd191d2f565ea8085101e47ac0068c5b0586018c61680d5034a06f460b807f017a1aac33d86d7192e160c12481f503fe0a2c6394c2d97aa02140068c5b101e47bc64c8c7306b603648f98c2d23d947ce0ff82c300c647cc8f28c1723d60b0c03186d70cf61aac05e81af23c632528f8c58b079547be03f8081182e31cc8c382cf005e0a2a8f6d1eb0586018c05e86ab0cf61b5c1ad82cf18e607fc8f951a5a3de0d4a616c085234a30b48d78c3297ab203c8f5800d18b60b0c031865f239e2f548d9807d18e60d4c8f891f523da02f41ad80cb01b2469461991f717f230b40d891c5192a14860f28520a34b069c0d48c17234a2fe28fbc65f23ca305c0d78525192947d60ff82c300c61aac33d86d723e709242c18c96a3e30d4c5ea80e1186647be1b38c88a3db01f40d281b7017a038461951eb8cbe11ac2378c9116be323a8f4c0db005205028f3c5c706f6139c21351e5810e46928f1c65f0a490036169800d19bf06941ad4bed8c0e181466f40b79402179c502400d901e2fb400682d3016e47860db835a816f475c8e791b305a6095c12f835306b60d740e281c1016e47845f18bcd179605345d251e198662ed40a68bf897c7020414880e3001502de32f80b708d611c42378be323bf2d7c6664bed801a473c8d982d3101e2fb41ad51dd820204148cd8c14a3b7024c172869f23b31f14377400d801a095c8dc81b723af0dcc1a94b1f9646179c58f51d58f6a1aaa8dcc2d306b51bd634086f4995f00241e5400b857a197c17291a30dda002c03080650ce62fdc60186dd16be09fc2e38c04989701fc0408c14977f03c40748bbe801b0b4c006835a985b305c0d68bf897e730540d68bf6975f02140cc9196801b07040db800d17e630b40a68c4b04be2eba006c1b7038200346198bf9029a2ed412f8c88801b203c1698085235600345f681f9058202040db81c1038a0694035865f0c6618ac1478c5306a6094c1ae82e50b3e1bb45af86730dba09fc2e38c0500c22f8a629c0ed01e230fa5f6c1b7037a07040e281a518e630545fb8c8318620af403f806108e203b405e86a70ce61bb415e835306ba)) (q (ReplayFast.packedGroup 6 0x1a7c3e286ef05ca0adc15c8a05851631e24fdc697183527663318089010a0ac4411469786a61c746088799182e27640058c7d06ba1a5c60982bb00c631f432f835b2382035c0d281c5181e310c61380ed16be308404184692345276633b91cf010a31f433191ab177e095c157471d98221c743cc8c1117561c7664d82d9174632fc895863304c2198c2ba89fb04b618ac4ec8b1705f60bbc59185ab23d62c72387c35f0e3a1c3a4fdc2f706860c0c50289fb0b6e281a8f5c5a10b4a11ec2fd4bab9832471c6078c7d04ce47ac5d551e583ca0dc25d5cbab17dd4776186831d8c8a0c7263dc50d0cd5304663d8c10998b326c12b825b189a0a3c6464c7b8f320a348d68c79190a2ffc64d8cc5051e0a4c6468bd904ce31ec5dc4be197c232da8ebc14d1871474e65b846b198546b604391ac998b326c043828d189a09941308bb9191a33145ec829118f208141444cc5990a2ffc63dcc7b198947460de835a98230a3460d91b318fa0d6c60a81c1036e2fbc6078c1918222eae0a68baaa35b0a24143802f01aa461a8cbc1f50511464626b86518ca2198288fc1b3235d337e2d6911a99b32ebc1b94c1184ce099460b828f182132266448c39036605fc0858cc582922faa644cc85190f05345ff4c858376479263dc0870cbe042c0cb817c8f3331f40de8c7b0f320d5a63ec2d70592002a3ccc1bd0f320bc41ad4799837a31943cc4c7b837a0b640058c6585ae0d6a62ac31106952ebe07a8bae98a730542e38c208a3f147c5d54c498c3a17ea33bc677177d310e319862b185316942ff4bbf85b2002c16b83530d2f47841b94677a3660b645df800b05ae47048f5835b01ae06940de81c50bfe17ec62586011852097c2cd867718862fdc5d48bf118120ae402f86972341310e33b8061188630c46208c3b057211b48d04c4380c2310c15c91a10d2e05345e04c43829a2eca34bc46d08d22eec34b8cc69853197c319862b17ea31646178c6d0b4a018415c80ed16be46842348c66816f11b423480b697e703cc9004be78216466a5ebc0c30192465a5dfcbd7177e0b5c8e091b318a60b5c15d824300c618cc315835b01ae07142ff85fb0c0206f42d28c4b07822f9c8d0867b08d2320a5f6c069038204fa5f3c2d70576018c643845d0bfe17ec2be86012292325a5ebcbbf05ae337a5dfc2d9001527b61868bd68da7069461881a7035230548f28bf685c30b8490d8bd28d2f197c5af8681829a300a33dc65f18fe2d7c63e46738f6a1b5a170c29505223122140c7b50d2d02de6338b5f18c9002e1a980b7001a0a04633880f0f32323c33989ed18b2020432f8b5f18ca11bc31586330b52447c5fa82e10cc60d741b38c2f0352002c30b8c6f04ee18142c08ae88ce7197c5af8c6508de2fd4030911f057a475c1a981b723c20d7406c82cf242e316404080bd0d4e31a433986070dda0baa05bcc8f101e1e6415e865f00c602dc8c891d7231e478406580d9059e1b4c5af8437004200c41ba8385233619ec6018c0117ee11bc2c58c970db21a0439b83cb07ba0f9403c8ba88cf7312c32f8b5f00c60af463a8c9f183207fc237858b035a092436b867b0d5632944ffc0f101791b4e05b8281194102de03182e10502323c4078799057a003433186330c5602dc13286170b421b4c6028bbd19b218142c1814d187a47041678c7f240e4812369c265042e018c15e865f16be2efc8e886d313fe08c41178bed126e2ddc5748b8f14ae17a48d08643061a05a45ebc31d041e0d2a5ccc7d70e1d1b4e32f8b5f23a227b45df82bd0da618148ff827719091b4e03192070bd22ecc63e8bf7190a05340a483f118622f9c8fd81b723820d9c5e980c5191102de17082810f32003440786630c6618ac30b85a1016e314462a89ed0c0a160c1578c49240e27fa05bc6330cc615d41368b990da627b415780b70c0a1784642828f13fd02de04580b7051e0a5463e8bd3190a162c0798049171e029c2b2844d18f527b6045865f17ad1b4e0fb8063057a198c90a8cd913da09244ff86050da60abc33982cf0dda478417380ed18792e66033865f16be33644f686050b0602dc5c791cf0aca03cc0248cc5081601e24f6c28d051e46cc63f42e186a60a04647865f05c227b46028bf701162f5a4f6c2e105021e64006880f0cbe18cc31589ed01162d7c2d48b9918b22f5e167828b006610dc5d8c0d706b52e6632f8b5f17320b3c63e858b154f04f45534b998cbe2d7c045835b01ae071421b8033051631f45aec4bd190527b663f8c6701120b3c143828b23c20a340178c3d233603b40d48c2106b601fc0e28c8708e2335a170c28113da328400689ed23ae478406c80cb101e1e6432f84370062466c62f862b0c66197c5af85a90cc6186415e8c9f0b162e64170920a93db02041408c8f0f32003440786630cbe18cc31583670c2e16845d88bd70a422d740d48cd901da27b45af846f199d2f8632f8b5f19912ec632f8c6718de2d7c3028c650b022e6233bc0ed01d22eb2140c799001a203c5d882810cee171c5f080ed06a60d9c5ae4be1901e19dc2e3921f05022ec423580830f320af400689ed034a06a40d68bf305222d741b386630c6618ac30b85a1163e0b7c5cc858317c246bc6144b1f963a179458f4bf383fe09fc36e86730dda474a5aec6630c6618ac30b85a10a42310a4f6c063057a) (ReplayFast.packedGroup 6 0x281465d807f01ce1cc4601c65f08d211b465b8b5f19652fc606b80d5174217ec35781c10192300c15d82bf18f22fc46464c038d5e07046304bf185f60a1a5d0c6af03822e845f7ccc3058631825d0c6af0382330c35781c117c62e8465d4bcba3be335a5d0cba10d5e07045e58bef18c22fc40e08a0497e311c40d2805f00fe0704398858b0afa035c06a80cf019232cc63c828b00660f6a5f7c6af0382276460d4bcb8d5e07044ec8c1b1742032406b865f0d5e07040da8471034a017c03f80bd0d521f143a18bcb086e0dd45af86ab0f6a1cd45f78c2f187e30ec1f591f097df1abc064865f01ae070423881a500be01fc05e86a90f8a1d0c5e5843308722d7c35387c30ea632e4659852d07d6121a5e5c07f08e2197c5d18cb709ce171c56a8427068e303a5d0c6af036a2c2e073923c8d5f2f8c55a89d9034a0354064805f17de2fd4604807f161648a43578bf7051600cc5d08c0d05862fc439880e901be2f2c5fc4bf181ae033c2be858b07b6300a5d0cab513b22fbc5f18c090192035c06a86af17ee2fd41439229161601fc0d2805f0bfe17ec2be8ba10e620aec17d8bf88e6346d412446af956a2f8c604922917ea2c2c4ec8bef00fe069406b80d500be0afc3988c0d0bfe15f412486d90ede1abc05e8ba181d6301a398cab517ea0afc5f18c09245227645f7807f1742069406a805f0cbe1cc460284e70b8e2b541a38bff23c22fc407380bd0d521f143a18427181f0dfc1c087d48e63035c064805f0cbe2d7c2198437180610e41ba83850b16300401e83e507961cc43e1872907392f8e55a81c3038a2ffa585c0d5019207d40ff828b17ed2ad64ec8c311836053461c9239140a04dc06a92432476303c02f8c9b17c6325c6618ab5191a03a46194ab581ae03542fd85ff0192197c319862b0b4a2d7c65b84e7156a2c2c17d828713aa09dc63c4c9793b2306c03f8a05034a035402f865f058611c464b8c8d0f96092436c876f0d5e02f48ec80df196e2f6427392171616171c63c4c978586017c07480bd0d4e1aac3e187b50dda1b5c17582490c0217842be8b1e97c7276460d807f140a069406180d50192017c0ee836b191a03a415d8c33198611c48d1828d050e31e45f1828f17b248346264c338576035c06a85ff0bf615f43008249228e0baa618c0d5029a303c91c80d723c20d4c64b82bb057e0b0c6198c31188a46cc17e85fa992f035c06a80c900be30d41b28c3301d248fc62285ff0bf615f430082eb0de21ed436b8249192e326291fc5df0015303e0a689d901aa490c91f8c1b23c2303a921c1b9038a30e291fc0d5029a48ec1ae923901ae03241a9923f140a041403f81a501ae0354067805f0cbe32e40758463017a1a9c35486ab0f861f143da86930cea1aec3a186d7049215f42ff8cc30b1632cc5af8cb709ce05ac0c0924306ea00241ea83dd00e1490e06180c900be005c2118037007210e40528bd8a3b3197c8ec47cb8b0632fa3d7c7cb0f5e18a2920c0eb197148fe15d82bf0586323463c8cc3050e0bec2fd523d81d630fa91dccbb23c2310291cc14d01aa30bc8f08c60a46f0a043784a0581aa03240fa81ff140948d6293851aa46715f42ff467b8102020c33d523185723232917c0d701aa119c2358ccd19ce48b62cd85fe816f197c05b467b897a19ea8eccb5f23b148ae296848c9933326461851d7829a31028cac471232947568ea824a93b3475c0de89d89797485c5e552298cbe11a42368c0516be300a8ebc1b3037a475a913c2c923a119f600b80bd0cfa19d2370c76f0dc14896084921ea4470b2c2fd5221859617fa14ec2050539487e03481c302811cb63da872ca43704245f65217810a0a7c1435203a40602f2903c6a9017944b605e848d225a1a9a166c089059948166138362853b022414e8288a4030a0435051fd89261424276427d810209f2327c6410c9d47ae3ec87118f961c428d5c75b0e361a92351c6e10ede1a8a153c08501ee0a9c9064c278f761c82166c20b059a0a2a33fc76f0cfd305e32787c98cc21ee43e587c893db19144f64c118fb21d9e3e587668f771ef43dd4bab8d5e02f24fdcc1b13b332145ff471d8ec61ddc3ef46dd8c8a051c18f4697861a0c7a0bdc65f18221c7434b89d913f632146468bff00c21b7461c80ed035205ec06a80d7037e32ec5d58c79051646ac0198c61086e0aec65b808308d246843008bbf8bf6305a5d5c0ed01020ae45d58cc30bf617fc300857d2342482c2368c610b3632ca5d5c471175505ee6428bff0dba30e40d48061191a276432f817f02f600bc018810b0346309c63c8bbf23d6330c5d5845d08d647ee21b8cb697570ae404080ed175547ae5ff8c4308fa11ec65d91d9897a32ca621c66318912efe6468c790572020407689d90cbe036421b8cb7177e0b54630920b03fe15f413f85f50dbe18048ec4bbf991a31e415c808101da2efc6614c27990a2ffc0d480ed00c2197c8d6828b0142036415b82d10866330c65b8083177f11ac5d5cbbf23411b764ec8c8d0cbe06cc0bf817b235e00bc085818117b22fac03e80e3007e024c34f869d0f8a1f0c37786dd17560a2c15b82d105ce305e6618bbf8c0e32e25d5cbd900fa323463c82b904fe07fc0fc8c61189a095c64d4b1d991a197c1ae8371036605fc0bd91af005e042c0c08bd917d601f4071803f0126))) (q (q (ReplayFast.packedGroup 6 0x814623803b002e01c408183ef07ca2f9463584a718c51076044805f016e197c2c5852501b20a2c0fa873082cb022403f805f017a058c05b82c5053a2d74143828b051a07d40b28739198e1aa43e286750d4e1f0c34e807f00be313c5ed803b0839059603f805f017a1aa43e286750d4e1f0c34e8bcf007630746338bd106f6059260ec05f18392f3e35487c50cea1a9c3e1869d00fe017c6288bcf06f600e40b2c165012531062c58ba1190130ee33182d1189130c632f80b7185930be32f8c2d88fa149260ec58b0e61303e33186070c32179c5764b5d858a485a0b1c5131976058c289800b016e0b245ae8356883b301c049841d02cb059400b4c0d99660d5c1b28c9e9817203c6614c078072025a602c0e908ce2f825d0c45f00be0dec5d04c0180be2e861f583ca96bb0d946554b0b816e0d6a4ecc7530911058e0b189d905ae32ea4ecc0b706b632ea235c35b196d058e03f865f13b2022c23b843308722c2c15b82d7197211ac0b14b0b8cc62764045865f08ee10cc21b838508b6009c05b80db01ee310a4ecc4e7016e319465b46af81120b4414580330cbe11dc21b46818afa1cc2235c0eb07d6472209bc0bd007631a205bc137036e490405b41c7981a339a09bcb0b016f02dc4ec80d701aa197c09b81c7183e2d7c9168c52838f04dc4ec80b7059a312c0d280d701aa017c34081c7036a06dc0dc8c0116ba02f435487c50d761d0c659922d0cbe32cc5af8c7919862ffc082816f068e2e8c65b8c0f084d071e5d080b7059a1abc0e380d501ae04dc600880f058211ac5fed1c318e91abe0e380b708d604dc5ae868113b20b3462581a500be02f435791c3038230d40a68bfc8d5f1aa43e287430d76312c0d2865f0d5e05ac0098c791966330c5af8427196d1abe06180c90cbe060463c8cc3196630e45af8183030a32dc5f58bd90b8e014421284390149071e05b813716ba27641668c4b034a035c06a805f0d5e071c3ad81c10e363004358c6b101791a0609b8681036e06e40b14c01977e0b04659922d19852efe1668c788d031a045d0c1c50a0e2e8461c4681977e1a048eb8c088d032efc32f84e70d022d7c61e814d18091a0609b86811875071e23580b713b2071c8e1813701ae03549168c9e977f04dc0e0816296bb035c06a865f16ba4654666922f177d2d769168ccd08c6332236fc65f23251abe09b80b701ae03542fd922d0c02333461d8ccf186233220b1c65f196632ec5af84e7196d04de4ec80b7059a312c0d2805f180e302c09b8c2b182a307416080bc826f301c05b82cd0cbe1b7c0b18b5d15aa04dc0e28c7919861abc2e38cb6826f197c36f816316ba2b5409b8c0707822764319862b038e203c2f3859f15a52d7609b8b5d038a321c9214b5d8dbe04dc6058c0713b202dc1668c4b034a017c5ae8c4101792d7660086df826e072436f416382c604dc6058c0713b202dc1668c4b034a017c6178c2d017a31b45ae4c2d826e11ac4ec80b7059a312c0d286a90f8a1aec0b58105185a2ffa617c1371816301c4ec80b7059a312c0d2805f185e02f46208c6d838a311663c82c11985310605b82cd13b22d760e38b5d101d30be6008507038a2e849214c01826e11ac4ec81c7238630d40a6813701ae032432f8c0909ce301421b8c45070a300209bcc0b180e276405b82cd1896069402f8137038230bc63c8cc3058202f435487c50e861abc8f38cb68d5f276405b82cd1896302c0d2805f180e330c63c82c1017a035c064865f086e31141c28cb082c7058c35781c9036a1b7e0db8c6d18811abe35781c50dbd2d761608b5c8dbf1abc0e0846b23862ff425e8caa8d5f06046058c0708d6276405b82cd1896069402f8c79198630e41608183030a02f45f58bd90d520a9c5eb87c5189a0a3433a86df0d5d31be05e8c698d4e1f0c3498070983b301c4ec80d70192197c6298437188a0e1460e4c0d897a3032629c0b7059a27640bd8c531855109e2e3842696bb2d745fb4c458d4e1f0c349805f007a0f940384c0b980e11bc2368ce70372070c8d88c44980f302c236846119ba06e40e18c3f029a301a619c52d2259302e6198cbf038207146054c33986631046348c39036a31b625e8bfe98d311ac8e181b7186931069218cbb036e3102619cc330a0e07145d04c3388d630cc65d91c3195530ce1f880d701aa17ec30085ff0afa017c63481c1097a30ca634c0d70192197c65c852d091a1d5c3da873507960dd41bd91fa9867072423589d9038e30b68e18bfc97f30a043ab446b816e035c06a846b191a07040e2800d17f232549168c2c9817338c25e8c0a97c30fc402f91f4977f2d7c66b4a05868e1f52357c0b7059a31e44ec8c4b01ae032402f865f007607e400b827f06ea171c8fd446b940a02dc06b80d50bf6003423580d701aa2efa235c0b701ae035450285fb001a11ac1668cc518f111ae05b82cd01ae035450285fb001a1abc6618c3308ca11ac2378be09867276405b82cd1896069402f91a0985f32ec0e18bfe97e30a3c63c4be38d4e02f25d0ccbb0386321a502c6630c391abe9188c78816f1abc0da8a05185e039c4ec8c1300fe2fc40d2805f17c631b405b80bd0d4e1f0c3a980d701aa2e842fd860118de31a4618c52d0802123255ad19f05d528165f880d701aa2e842ff857d0d5e06d40e08be3156a069402f89fb1872) (ReplayFast.packedGroup 6 0xdf20b2c3470026198c09b8619001a058c0b2847915da197c0b1800d026e004c3318619068e05945af8bef01b2033403f805f181632dc3038b792342171c146828718f10596319862b19a216a436b4137816e3194006801302ca04dc3554165801a02dc32f813716ba00341a381370026058c03f805f0cbe32cc6308b5f18760aec65b8c79017a07fc3548c470f8a17fc2fa86bb0e86032c062860123420a34148828f17b2313402980a7014610e40c0842504ee05b209bc47b1965003600981630cbe18cc31586630782059430c8137001a31c42d486d717ca316c2c5816f8bc62dd209bc137016e197c5ae8165038e0b3462281630026198c30c816f1919071e0098165026e058c1e0862b0c6616a43318619016e197c2928c8d0dae071c03485c48daf181c5f245c5816e05140e34165826e004c3318165002604dc35580b70cbe2d742e246ab8cc630722e2c13707d6004c03f80b700be171491880bd0d561ed436b8c6106fe469c2be85ff01a204f40a28bfe8b8b0d1c2e282bb18c1171609b807f00be02f463c86af05a248cc50243478026323209bc01302c6197c3318137059a2efc0068619191a0d1c5768c0b18f211d4303837d996e171c5bc434782c6004c09b82cd177e00343318619191a31140b7c3eb00fe017c32f80bd0d4e1aa435587c30f8a1ed434986bb0e6a31e40b7834718162e8c3038b790b8a179c600837d0fa905be0b1807f00be05ba5dfc0d9016e11f45ed80d9016e0d6c23b80d9002601fc02f8663177e48c45e74bbf977e04de1e0801302c618cc3158663026e18642d48c0b17ca181c5e88c8c97cb197c5bc85e716ed04de06c80b708fa04dc5edc35b15d904de06c80b706b604da5e8c0b7179703641ad413788fa32ec06c80cd07d6004c03f805f179631e4145820518c2323462682bb026d2f3e05e8a050afa2f3630e85f6979711dc06c83eb002601fc02f9231017a1a9c50287c30afa1d4c2fb86010da52d762928aec95970e94209401380260b1c05b835b15952c2e2868b6882df05bc002807095db06bc65d4acb9936096c0094a058d561ed439a8ba1196d1cce05b82c906ae0d948e38c348d3b475405e4685857e469a009c013016e109e164835a802732e4009842708ba2f3a213cc61002602dc32f852502c601fc23c847d08ea32cc6058cb70b160dec5d084270e6610ce3e287428703022416280da85ff022c219401382c601fc02f865f0d0a004c3408cbb18c232cc0d7806d16be32dc17f8bef181602f435386a90f861f143498743084e0dd400a8c4307ba0e0217fc0b7059617ec2ff82ff0afa32fc63c8401057e0dfa340c65f08c6117c5e543818d020f521bfc05f017a1a9c3e1869300e2001c39842ff81120a1c17f80da80271a140b1807f00be197c06680d908ba32ec5d18cb3035e2d7c23d8cb717de302c05e86a70d521f0c3e2869d0d761d0c213800900260dfc1c0816f1596281463c4acb96ba0a1c5ec828d087a025a213c427084631e421e8b5d17b11a160b1807f00be197c319862b078211841f5868517ca2fbc2d48cbb18c2302c0d78aca8d0b0fac23083c102c601fc02f865f0c6618ac65d8c61035e1a146058bef0b522b2e2c580bd16ea1a9c2f187c30ea61b4e286848c8d0b11840b1807f00be11dc65b837b0d0a2e842c28cbe8d0b1ccc39a87c50f6a1d0c3558423017a10f415f8bd916ba31e20b1c16301ce03a40758cb91926471c61f446b85ae2c2a0b2c2d71891058e0b1865f016e059429244378cbe1076045843682cb058c23c847d02ca32cc00580b701b2058c23c8c0d02cb058c23e81651972002c05b80d902ca32e41ab8365194905960b1847d0a0e10740b2800d174645da0b2c16308fa198c20e86191816059416083eb08ea11e422e807f02c2017c319862b0b521a142e3846b017a05a434f85e515d91a1605b805f19224854669446b8d561ed439a86a70f861d4c1f5865f1742162c62d851b0c0e30a220ec16308ea107465b91c31941107620e816308fa302c0b284790cc6171c2358ae70bca1854576446b8c6618ac2cf441d82c611d406c80b708d6117403f816308fa302c0b282c100be05a405e86ab0f6a1cd435387c30ea60fac32f8ba10a36149c2f2848c82cb058c23e8165083a0b340068c78883b058c23e866302ca18641f58c0b08ea11e422e80d9019a0584319862b0b521a14143828d083a05a434f858b181e316a34fd1ff15d1107634f807f00be1074648860723411a7e15e82c318b51a1602f806f18e631642c591f682cb05941668bfd18f105960b1847d181611d423c845d01b2033403f80b700be18cc31585a90d3e2f44565816516ba31e462c91c705863104369868482cb2f640b291c7034e2f32565c663011a10f422b8aca97a331fc90a8cb7050e47fc1ab82fd15d12b2e56585e715911a7e0b1845d01b201fc05b816902ce2f6c34f816516ba31e41ab836518e905960b1847d181611d422e8bd302ca2f425edc16308fa302c23a845d18fe319c0b2c2c302c91a7e01c843d012a1a7c3e2875517b5312e03582c701b52f96319862b17c9311e02f86809887017c00480709853149c2464c1d85aa31225f2c2cb18512f6e32f83eb246a121a5e7c0b723c5107603f805f017a02dc32f837b083a467404486a90f8a19d435387c30d2601fc02f828b03ea)) (q (ReplayFast.packedGroup 6 0x44d25f5c47907b12f961c18be388f20f4a5edc30d06912f66220809497a3054c7c94bcf97321f1a5e6c38307a52f1601983be97870aec2c18605229217124ecc74113b12f060178240977f082418e4bbd87060f6a103c20704812eee140807097731a0c37c4bb78aca392a3dec5850f7a308a5dac2d7176711ec06d427f8572487413f4bad8ea6121a5d4c2d706b12e9e89d856a974b00bc089832f04812e8e8af870687131c941b0438787120e1c31f42ab80a60aac22880a68faf06bc3a047d3866a1f4638286f88f9f0aac33247c58eea14c23e1c3dd09c5091e33982468f7b47341e547b580fa476a1bec07d06f91cc603187308d3b018c34e47a9810630123cfc065195d1e76231922a8f3701f4603451f857e482a006c00d0a3d1e161ff914280e3017c038456b8c8615aa123c063048d025e03e809684ff020413f416b80fe05aa1e5c0650795024e03e80928497018c12544238106108a04ac07d0129026603e809886431914190431f8c8a0c7a191c645064515b6321856c8acf190c2b345698c8615a235bc7bd0d6d1df63de87848ec31ef43b047098f7a1c2235ac7bd0d691dde3de877c8cf31ed433c46d18f6a1b423a0c7c317c519c63e186708e4f1f0c3a047258e4e1c9238cc7270e311c0e39387028dd71c9c37546c78e4e1b1a3bac7770ee91db63bb876c8ec71ddc3b1474f8eee1d3a362c7770d891e4e3d487928f0f1ea43c3474d8f521d3239ec7a90e791dfe3d4877e8d071f5c341478d8fae1e323c1c7d70f051c6e38d879e8f171c6c3c5475b8e361d6a397c71b0e5d1dbe3b7879c8f131dbc3c446cd8f361b3233ac7c50ce91cae3e2872a8d9f1f1436746618fa619823d9c7d10cc11eb63e786608c531ecc31446838f5a18a200bc683002d19e633c80168ceb19d400b46718ce2005a342c0630d091a5e322869696bb191c8be4b1d81124542141c089050510be045842e8157021405540a7810a029a218c08b086110d6045843484a701ac129428b81120a2a142c08905090a1e04482868513022414444ff8cbe13fa280c65f0a01140e32f850289fb197c27e43d580da0f5203cc06700f1029604280a48147021405140a9810a02a20a0c06902812bb6043910882f3021c0bc4177810e05da0bec08702f9141632f850487af01b41eb43d980da0f6205bc41b016d2ad63238654940b0e2c89c41f3809e07ca4ffc06b21fd27ee0068bc4901f00345e047cb801a2ef23d5c00d17751d1e0068bb48e8700345d94739801a2eb239ac00d17511cce0068ba68ddb00345d246e7801a2f0a36fc5d70cc91b660da86d780d2338235dc109028701a40a146b98f521b9a356c6650bae0cf4120413f80d204fa354c5db055d1a9e353818503063722353ce05030e3a1a0a2c069036a051234fc5db08a519fe0dc853903d50f6e03683da89d306e429244258a720b860dc852282f7451429140b782d2489c0b482c906b6035c1a9865f0c6618ac17080b7060617ec5bc85a1084a203a05bc2e1016e05ea170c169238630640b482c906b6035c1a986330c5602dc18185fb05c102de0b482c906b607148e180b6884b17945ba43478e361d1a170c5a1101e178c5f2417f8f861ae20b4cc9b068e05a40bf8cb6849301f407182950082024a0bfc0870cbe18dc33181c700ce097c1328249036646bc07c91c502fe0ad40c9801d235a0cc403c8c8d05c22c7431581f1068a1086270865484933214274808302c227ec6308c39191a32fc62681a9057603b40fb8249230e035406b81bf1976300c398857d0b0617fc605424983ee0aec041816102f604040858beb008a10943988249084219fa212c0830b0616146058cb308f6109465c467f802e19fc36c45c3801a2eda274c06100c62fd20b4c169001a13a209fc1b5027d14860da80da89d32ee412f8c9a82d305a460d4201811244720b4c3470cc601fc65b8c61191a08042748c0b23a614840dc8cb90c3203c40b485c3193505a66058c610c6618ac39c85a919661b5c2c581690d3d170e0068bb904ca31340fb82bb00c61f2c39845218d7613a627481b9185d10960fb80f108be0aec03184250e621a9c2be87c30bea17fc376860105a22fc417344e998c201fc5768cbb08d2326c646800d1772099462681f70576018c3318cb901e21cc42be84e905a22f32274cc8d01e2313463c828f2342182465f4201868e32dc61c86a923a6302c64680ed034e318415d8063174601fc319862b0cc6185c2d08cbf0d5a160c29084e90e62170c10087d48d7732ec27386ad98163234319862b0cc6185c2d08cbf0c0a2f92354c5df1746462a05ec0bd0c0e2ad2340c4e90fa91716031824888d71ab405e442588be27fa1bed203012d0d1e0e382671935071e0068bb882db0bc406d40b789ce32aa006c00d18fa02dc1ad800d801a27ec60d865f010e32220b2c607091104de8e58692801b003407480eb192604dc00680e70e65058e3d587270e4a0d8a09bd2410019004e2d28ad2801b004c006800b08d6003665c800d08c2119422f868118621b7a006c013026e002c0098663026e18640068163068e071c0b280b70cbe2d7409b8bef068e004c3318619001a058c03f805f181631840b686070dae02242be91a10e620a348cb4165868e004c33181370c3200340b18165038f0b340b6c65f181632cc63c860716be) (q (ReplayFast.packedGroup 6 0x48c611782b2a41b02140438e759cea38069068e81030e38028adc7110e0d3d568ad87da9ceb39d47aa522fa24213b2916c3372457441434787c0a453098c1b95227861a458a90ec7d1066d485e01480c90281485635b87da990f19046434e759cea06246fb520d830606146e1520b80aa029a901c623097d47fe322915ea3f709dc8fbc7c717320d22108c211042618fa8fac50923e31d9c3b98532a3cf020415c8baaa3c7020c2348740a3bf03dc14f80a6a3b703f48ecc1b701b5475e2258664a3ab03f48e9c1b901b541361b583672099473671b803f1d59316662c8720a393013403c51c78b7616dc5a351c58b6216d42d68b40a233446432751c38a9215aa8d7c43d087637128a8c60d0d161efa8a3c64522ed445e2a3854d154140e66e681511b65304660884ec9e4f03d46e5427f8b8e09fa671c4e70845024e14880928d470ffc1fb8f268127024c351827c97f32fe42444cd381120b3c06d4ccf8cea1a52664c46f0b020f2a65fc1bb02220502636c47322a1314e0de82cf06a124f63b687df126f178c3334921855203dc053490da2b21c8247ac2770bc640e246cd105221e19aa43ac0a10345207688686668fef151c2b447518eea1f7a362c2f706e5187e1a1865c89e708bc196418f821605da0c6c18d0f2a20740c687950f2e1b1c03f807d09e61fdc0c7811d0e9e314a0c6c61f0d8a13cc3fb807f00fa06340e488750ea2150c48647518d8a1d4243ac61f103b1b1403e84f30fee01fc0c6893703a224323a8c4f30fee01fc03e81d10319187e3d980830102187c66744f38ea213cc63689208ea321d43a8808300fa1d3c3b68cbf0e1a12a48a388d889e7332449e8875103a23d403f80830caa18ac249851309e61dac3c98ce30cc931e632287c698d318e42b94c538ea2020c03e84b1072e0ebc22488d890eb207447a807f010624dc486850b19a21da43b0849322aa21d249bccc909ba24f2499c6610e320d3240ec65f103a1992460c4970e1920766298937103a2484671879312661f74454c5e30cd1207662989370106020440e85db1266236467087950e9e332449e808300fa316c2238449121a12041cb88c109c2212624b84a8903b190c88b881d18a624dc6348cc9127a01fc03e808105360a6410b821d05b20b7c42488a9067e0cb41b9836d062a06640c982831be1314e634865f18a531a632f8c69126e31e43324c718f26319a634c65f0cca31a48d7890d19a6316c49088d90c8631c28d7ccc9127a13748a44c698e921d343c68ce318d1314e33285d50ba2314c40e89210f2e1b1c37591aea2a30e2c1ea47518ea2454431784a8a2a3332432a893c8ea31d448a8881d0bb61994664893d0c5619528dac5670eee1e428a8d1510ea20e5c08e83b9124246d44248cc9127a0d0432e51b580fa020410e829b0dca45643bb83210c4a15aa8d8c5d10c3946be08e807f00fa02040c7829b0fee08748d84751872e01f404188d922a211243a886c70e9a46ba8d8c131109146be08e807f00fa063c3fb81311092469e32287aca33f1eb43458610a33b18cc33251978caa18b42ba51958616464e381831ca2a345444604c71a2d631c28a8d14911ea12ac2488cbf0ed2144c3b084d1098204f443a4cc98ca2332426788c09993332432884c7010601f425884ab072e0ebc65f88d90ed61d342245149892e12aa8a3c3970891450e24b84ae99c7020c04085d119c624da89cc23b066144d61dc84aea25b1f1c3c685cc99a7020c04085d70ba2236449b893318b6334c670511d876612c2884c235066543fe18583369d0f1eb43c985ce9c0b0ee42bc4ce78e26456434b4cc999ce23d408e864100fe020c03e87c70dfa1ecc3b291590d8a13c40c7862719921fda673c64119ba339c49b916b18a5339e320808301021f1c3c68ce3926633862f185cc99bb197c3324cd783ca0dba669c78d0e91334628584ee997f01fc0418491092e32fa667c5cf126533361818372999304c418f8848998f04bc2574cc58aaa154c01a4cc3892e13f265fc4f111e932e68828c27984e0d8265bc1c90a7d32c60988330995f1eec8854cab85be0a62652c6b90e293286375829a993f08d41964c9989b6325e1d984a8992b01fc0418c93892613c2361cb990d853236363866099131f1c1868b99069d321e3e4864c99030bf430c4c7d861a0d3a63ccc530ba21e3449086430f8d31d61688c73840a0a12638c5d7126631ac4904c5b810601f462d4c6d8c861eca635c08301023142634c92118cf190c3d64c6389961946320865098c30bdc1b64c5b8906111a62cc7bb2209314e04180810ba224844998c518a92173a627c2cf23a13136031873723de46f48fc800f0b89312604280f501b5311e1c1840907a518a63c38628988b0dec1f88137879604dc0384c4388f206cc57684f703c61472620c03d01d20fec0384c3f9c9a162c7224c3b8092029222cc5db08b12bb627b8aec9873031c06285fa8bdf180c2c085ee986b045c0bb4c31821606cc0c9817684ff0a3c0fc827e985f06dc0f84c2989ca14722c8c5910b2e18fa60ec6130611306e1c7838d0c7d27364e685c498331adc3b484ea981f103403c4c0d88c61d02605c209064114860348520980f03540f44c058a8e15aa601c5d30cc930060e28bee97fb14bc2434bf588f20f6a5f8c2bb0b0618142f74bef85ae) (ReplayFast.packedGroup 6 0x142c2754e638bc215342e442b18bb6028415843a987520edc01a4e5980aa02aa6bbd07b1aee0f948424df78c8a3f5a3d2c7770f49234e2a48569112f464c3c0486b90620d3a11dc0850112176411d82b29063021404482f7045e0ab23f4c22f06650d3e1a787e9113e24a444d864122be1f6445488969047273403847f9a05a38dc14890488fd30d3c19087e90cae033406586471062146c449886b112e17fc2f390948fd31374190865c869f0c843f488d3069e1fe426e86591046033406580c90c8e207c2ff835b0bce41ba3fcc32111be485c6fb87f904ee022409e8ef69bef0c8406680c9010e37dc27281670a4a144c7bf4df7864237dc13b924b11f537de06580c901120d6c813434f91a6237c1a78321019a032c0648089105a1ff46fb8855129a0d6c2fd88f5129137de4738091249a02140448e169bbf0c448fd4c25852a385a494c32101960324181835b06d9234e469850710d6022c043850091df23bc6f2843b1bbd23be21e843f1e49234e19080cd019603241ad852320d521c6323865690d7144c28688ee908704f47884831819a032404580870c5e148c28247e990d6210c4388085010e234c3f4819f034207240988509106213343228913a2d214ca469c16710e2139406680c9010e14748fe85090eda30943d9486b8642210c46f87e902ce234c4014843a49621aa1a7c32124b20d3c631884311961fa4925886b02ce234e04480871cde3da2465d2450f6e442a43dd10d0cd1211e2e886649087237c04580850112021c92588ef034204c4421891304ee40ac20f86df11a5210e421801b011200ac4848241043a3f3c13b8912902f08748ee4801860618723f3c16723f91f9688291ff0f710d3e4018321242e492c4098087069e1f940b3813d1d890d3e3208085010e237c0d08817023a04c489488010f721bec34b4321a42e0d0c7ad834f0642211c40187e711be318c40b47e7a496204c19e8801010e1f943f3812302ce04f472848558ba648ea3e0c31f0e061f04882484785ee37cc320808501120ac415685d9042e211c43d8929128a0c442a4833d10aa477437f86f90e061dfc34187c10ad215ac24891290b760e5c48c88cb1123136c2544847842e0cf488587b90ef61bec8ee88512466211a419c77f0dfd0c861a783431eb6021404488071be6226c19087b90c9e16dc17b88910fd708c41564321869e201c1a18f5b10ba0c843f586fb106537ce042808905fa4902419c33d106637be1858123063d3756185831e8fcf00a400d833d02690c8632088df2492223410b87ef023a0cac419830b0fce0c823f7c085010e06821a7c3431eb6485c1a787ef10b9237e042808724ad1fbe04580290036022419e883306161fbc09a87eb02460c7c37c875d2496222c269813d0926130472c8e6309ce39b23f7c8330616190404280871eba079444691290f721bec929831e869f0d0c7ad9259069e0cf47ae836b06ce07943f788df010a022481182951c31237e19e8f5d06d60d9c0f287ef01123f443209191051a006c0158f5d03ca0d9c35688d32496491a3f7c641010a09dc7148851122647743f3d17322510d3e19e828d06863d6c92c9217010a006c01580871baa0dac1b3834f0fde09dc3f38df31bde1ab46fb809111bd1f9e014801b026a02140b387e71b860a4474f4e6f84ee21da3f7c3670052006c09a8089010e3dac0b38e990fcf492c091883c869f021404480870fd21f9c18887ef1ce20d3c6f88f670e260a546f6d15923b91fbe269813d1ce202fc0458089010e3bf477d867f0a023bfc27387ee9bab00a400d833d026a485c6ea87e91bda39bc738c2770ff139be014801b026a0224737813d1cb139be06680c9017e022c00d808924961fbc737813d1d9139be0a3815302aa3bec6878efd09ce01e477f84db0a3937b604480870ff209dc7618e6f028e3d3a6eac02900360cf409a9217010a021c73d8f4b1cda39c46ea81471bd93d2e19e924b0052006c09a8e7b04ee48d2738c291052606247a882611e9539b604280871b6a0a441498e7104c239b2889c6412225496e72082931fcd38a6149828f1c513f5e10491dc9be702140438293051e37ca704ce0905223f5a91dc08b010a115a73dc0892476496c0c281871cf5496e91d8085011236f40c18dfca4b3032c064808b06b605a291ad2350ff1495e0f2819ea48f022c04488ef248e244a92ac41f09d5494e08e81a09ca739446d981851ca5491618887050f613d6e44f8f5b248a1ff40b392519206492e04580872495491e13b841f206149164418311010a021c19e885b0c8a068408e91629ebb0214043819e9eb7021404392450ffa4944924882d248e021404480871bde252413b8df1052a3d9a6f7c0850112021c6f78f5b05223d72928c33d10b6493e10b89eca49b09dc4a4524b892e140a924c0850112021c156924786d6067a922d245248e0604042802900360224043833d026a216c0918db51cda0a4c737524783020214014801b0112021c130833d026a216c0918db51ce20a44737524591060c44416808501120d2c389915905ee0ab410b91dd067a216a29ac7df0eea14d2921c7ad0d16182a920c5d5056148fe3c98714a47b1eb43bf8566a477021404480871be23d3c0c48e6e988b119c6225239a2d6172a307c7ad0d16183a91ac16711f548ce2a485b70ad1))))) (q (q (q (ReplayFast.packedGroup 6 0x1b40338cf91b12365c1fa8d9c99f3019c67c92931b2533e61f183df1f751f0e75a8cf900da019c3e18d891b3a01b4033929787ea365a949c3e9253549660348067097a1cd23e1c7c319f23ad425e806900ce345c1f18d22a24b44942574eb5a4b20fec1fb8eb5252d4a3e14a8096a4b33ad467c806d1e433c8485e4eb587e20f943e18cf900d212f47954cf99d72129c0338eb50f8601a425e8cf907e239a28e0c3e91a0d43062f2858c9f6717943344f25829a3a1242fc0671e4a217c7d98d6e90bf3c941f5885e9e4b019c0368d6b1e4a41fa7dac0d301a2009c21b91c102d13ae603680671d721e148608fb51b2d43061f683ef1b513ae675c92591f693ae60368067229636b23e1ceb921821f0c93a528d83fe1cc22b6c8330ad949d61f7925987e20fac87650c18f863ed475c4c23857e308a7dac06d1d613ae63e1806d00ce452c6ce806d00ce452c6d6806d00ce452c1f38da8903b1b3c37743c78baa19921bec2bb03ee0a541be8097078e1a8433985c48f8720743e18eb91f6a43041ef8067094e364a86ec0b70f95430640e87c31d723ed47ddc0671b513ed603383e907c6129c6c64eb98f86207403680671b2e3ae41fa84a71b113ae63e1806700da36723e1c7c31d720f941fb806d00d24364796853924b13ece1f8908c9e4b10048414eb9903a3ae43e14f218802430a75cc4a700da01a475c83eb21823c8429c8fb29d73432c7928539029a3ed23e1d28d0f863ae41f88fba9d73034c067852324e91f0e9468eb501a6033c03687c321ba4a3c2544eb59d6a20723e1c7c3026e133c48d4eb580da019c2538eb91d6a3ac46cb4eb9894e01b40338eb11b313ad603680670f093ac675883ff0802437a758d0d70806436a40ec06d00ce20746808eb108023ada40ec81d07d63ae240ec067103a340a3e1c52709921f0c75a83dd026e138c949529b87c63632949c0671b4949ae2a885749f3f49ac3334eb59d6a1f0c949929b1f7613247cf4fbb87de3eec879529ba526129c94b929987ca433294bc06d21b54a4e1ee813708060fc42718f9f81a6033c036852321b93ad63e18eb51d730fc475c4eb581a6033c03685231d69169e2d3862d0b453d5e06780c103e13d360d48f4c9c073c240a68f9e9bf337e47ab81871c0537e60c481831bf11f0e949840107fe1f0c1ee813700da138c86f52958c4e12fa7d9c14d1f654a4e264806d0f86019c6cc928d87ba4a32948c5db0142116a947c4970a394a3609b84e2a51707dc92647c3826e1f0a944c0270032174c2e883be8f87019c1f483eb07ce1f0c6d64dab81a6009c6d5528786f6108a942c82910ae087449652818f7249be37d831ca4bf08742b64dab8ba610c242fc06d00ce35ac1f48d74903b01b40338d0707d2340209bcdab103a04dc09e84df10c904de40e80cf24de03040f88dab026e137c92f413781a6033c034885e800f0054003813690bf148c76d481d819e49bc06081f1103a4a0493f9283027a217a941c06d00d2019c69183e91a314a06036806908020fac799814d1f7949fe03680671a860fa469e52738ba215ca871c06900ce438a937cdab09be49cc1a1881d00ce3eec937927b87d60fa46d7527390ca04f493952798bb21992939c06906863eec7884daba4f220749398fbb00da019c6d583eb21b949ce93b9279019e03040349273068607c492f8865027a3b6293ccfc324ef01b40338416903b3eec40e4fc3899a134445c4fbb81a6033c291481d903a0d0c7dd927700d23d0493a80cf018207c40a68fc2a4ef3eec93b927924f549f6395839ca4f749d403480cf018207c40ac8edaa4f30d0c40e52779f76054493ac06d00d2019c6d58d21096e366a939c0d3019e01a4939927502a2148c788527581a6033c291908ea4e7034c06780670a4635ca938cd71029e344a7ddc0d3019e148c7dd50e39cfe438c67f806900ce43e60a38d12a1c701a473f80671a6d39fe73f814d02a6397273fce7f02923b327e3cd1d028e340a7ddc0cf0182422c42184df2116019c6d38fbb0686438a7ddc06d029a3f1c7dd83f1027a2192871c06d00d23d147988edb07e2497a421c34303e1207606780d30a4621c440e884290e735cc78881491d55210e06780d30a4601a44218872a03f407c870858321c5407e2c2858b21f12076036806b21e243642c2901e8ee320743b8526f80da4202936c66b24d71f143ef52698cd6499e1af92658e4a1f82931c019004a175c2ed824090bf21b40ec885ea4c31bec18f525f917207644504e65829a054c732525d827a3b1c76e85851da549660a68fb8a4af01a40338f0d1ade05347d152538aa21692926c2bb0e611e7e3cf85c48f9b1f341b0524983ee491e16185c4a483121c5ddcbbb0ead48d602480f300f148ce23d83d4a3d3035c06381f0a36b031c06285fea3270e1421751918206061c0b544f789ee4612049c2b901252eae03081b1175545ce07a819501450e4e1c9863ea25301641df907b894e105a815c11502813f5e1de80570af1309e613864c9eff11dc1c984308ed71e4c3b54f698f1a1be27b3c41b0b913d6e03491e89ea31ee43bd85669e9712641df4eff89be1c3277ec5490acd3bee0db8cd29cdb142c73686230b9246dc3334e6d8a1624f47364ec9833e067402880a69d3f15442b94e718bc615248da85c89cdf0c5c09583309cdb) (ReplayFast.packedGroup 6 0x1b9437186e90f761d943a78449072e0e6c462884512222104254849711a9210626f910b128d20de03f808118f920460108051228610d2277c0c5018e0a14019843081671d2c14c84f100fe020c03e80810a0e02cc4a188210ba2248c10e829b0dca1b8c37491590eca1d3c277844911f20e5c24b884e81670a643a585070c8a01f40408837108202cc46482170cc2328440848c980fe020c0408f71037e01f470f85d10c8a13c440d843900f63f4c42980f71242410c81f920b0032012481d8d5f07ee159445e841305e611e406d48538102020c322861b0bbe44b2059c2990e96191440d80b30b47031414340b3853219143a5881b0f86210441b85d1001e02cc041807d10a630742d18e2b1192081412082851c96013402d82d119ea390c7268c410b0627322d1c07f00fa020c6fd81bf0f86307430982c51c9639341428583004a084c0c6838108f2168a464c07d010601fc6fd81bf00f609b4033861b08fa0b4406d48538f8613c421c80a7003e01240298285058a09b2420c2990e961914278881b087202b40088003016a01fc041807d010211d421882ff006600841c2838b09f20a246f88f6d1ede029c0798f731a4e0f7c038869323960f2c2a68e868b53162c2d4818c906f1914278881b0872209641285dd0f5a020c03e80810d721d343c9829b0892173c10b83970a8a15da415c479188d206e2ec85d51082249a408c4f100fe020c03e8837104a174440d8c6b0f221e543dd874f0eda112427783970736204440684970952137c885882a906f13c403f808300fa17642ea892718d61e443ca87bb0e9e1db422484ef072e0e6c47e88c9092e12a426f910b129520864a185d510411d2e14c8853106e141c278864500fe020c03e87ad0f8e1d343b28c5b089213bc488839711f21d2c4244853853220dc278885318b624443a5853a91ab020c87e88f890a71d348d3474b898e20dc27884db09ba020c03e88c5128e12042de84470c9a1eec3a5484f895e0474191484589b614ea41cc1e50a7d20de041808119c21d26322916a89e31914041808109e217442eb88dd11c245ac67044f189e2191446a85d3124e248c8b58c668dd731ac10e8ca10f2d13c632286eb0e92176c27846eb810201f410e829b0dd61ffe32286608e931914420882089e3210446e4299853220e42eb87fe8533020c03e8299106e13c44298481088e1d243c68c71109d0a6614c87ff8ffe2112420d16b18d50a6627888530532020c03e85d7109e20e463887910f2a1e4c3dd874f0fba316c22388410c12181c7a8853b098e138432688589ea3141c3334c7189e2214c633c08301023382278c08300fa174c2e8884f1072211463587950e9e1db4224839b106e13c44208c6721fa20ea633c84f0ba2211463587950e9e020c03e85d3107211241cd8837072e1e443dd84970952131c26f910510b11ffe4278c7118d50a6603e808118ce214c2ea85d10ffe213c4228c6b0f2e1bac14c4c67810602044278ce10f2e1bac3c9807d01020a643ff85d918ce2112796c64722fd13c603f8083072e136c2548491092e13c441d4f218f46183275cc0df012a4804038479f8c761692003c0070f3d3ac62dc85b30b7a2e42709c3eb19e52d162f285e3168936666b2914a8f0b35946d487851b59359693a8eb0969316ac2dc85b7169135565a191c5167913de08c84f697df019c0798bee987703cc61d4d49892e13fa67cc1bf031d33de2ac8034963b4634333485f86f210ec21147c384162c72368c04707ea15941cf411182222fb22fbc20304a517d62fa80d90bed1ab602a80a286fb151c1be457186161f521becf510c9d04e62c59246804f01a4033802702724a0c68e413b8d421b4411141398276009c03483eb07e23cf2013c13b02720f941f583f1004e4332123c195014904e667c8027804e3ae409d87c3027205241ee824700ce34fc2718539097a369a123c4dd097a04da09cc1470f850176333910f2209009e3e1814700ba04ec1f483eb10be019c6cc8fb5004e114467b402790be0f7409d83e907d6019c0138019077e33dc7da80c1003249e4053405d82760fac75c87c310be00fc1be824707ba009c00c80251b323ed47ab836b0cca15c41df84390bb61ab407283e907d601ac033805d1aaa359409c8d488ae303941f483eb00d6019c02e85711aaa368c6b28d49087a04e26ccc3eb24fd0df61be802701a610dc332437d81a6009c2258430848f019c93f8539097a49ea09cc1f705764a3c1be86a10272091a29bd1690a6d365e27c81788dc309f437091e6983b01f40418e1282771f0c60e813a88a311443324c1d829201b40348c1c9ac70b7c1b14cf39e420fdc1fd90da983b3cb42008f32908701b40348f328d0b062407080948277019c0368d9702761e146cc413b80ce01b46cb88430f8601a468c8d6b0f560f740138019027a051c09d8d3d0a72366c33286850bb617641df8cf88d0b118c035806d00ce354406880c119e61a1415d82c31ac6413460e8d9e8d0b4a74035806d00ce3544068805d004a47e4339868525354a76068806d00ce0094040929b850a3572679c0d1018201b4033801901ca03c46798d63014e174c1b583089f8718bc2554fbb8c7212ba75ac3b918d212ba421c06700da1f0c6b5806700da01a468c83dd019e03047e18d9909c6051c4218d3c99f3)) (q (ReplayFast.packedGroup 6 0x4abe3b0876897272e4c2db85bd167d2e4e5c985bb169549be327911b0f72189493752ad87724aae2eb8572a55307542994c8d8c8a3232953c4e309514a962ff861aa547137429d52a18246458e3229162a277190c89d529f8246073c34451b78a1a46da94eca9713e24a6e10e8bbea52703dc05150bd898e19421f6c3fd07f20fb485e528f892e12a48a4838500b20efa941c555044e15d2115c555045615d2940d17b238532be3208caf0df949fe076928aa4f7125c93ac05b00ae12ba92cc2d92255489e1a1830304d53f4e2f389431fa532062ea8c80a233446477e510f85b2443a8dbcfd3236e489a923c5d30c2944ee89d8efca483131c3f24f6d9eda199a913c5e70ccd305660a82fea44309d4159520581ea028a900c6310c76167a8f3c4bd1b9d2efe1858645177d476e3c48736a38f177c8e2c3030c35469e286866699bf151c66f519586161a0a8c6c30306d945ee4198322a2d7499c33451698c2a488430e514b86061ba2896c21d06164a04882510f83920d8a884c0530155413610e904386160c721c9c391072541063d687931fa540ee10b926a9fa715342f385c89f6b177c2d34f93a32a19827b8c47701b53a6e1858e9a9edf0b641574f6d8bbe185274dc21706393a1e2d6864e9cdb14344894e4d871611cc218438987121f82725c231055d391632289cc9c87142c8bb4e2b804e22e2714c549241d389e16b86189c470bf430e44cf899e1932710c4d11699387e03c826c9c3b144c8bb4e1b83a225e270bc1cf1971382e27184aa9c1316dc2dc8b4c998f0eec6634e0783d214fa6fec6410c86294a6fdc0271199228601388a09187009c4614dab805e00c414580d9083931c606a80d718e131f60b08c7c9b33047418f4d5f83920d82693d205220933d608e81610341083e1078bda994319149134c71851600cc20e4c6787623a7a62dc50912251a263448dd498b311dc2fd4c1f8aa2307a61fc1d5032130ae3d1860a91bb0bdc46e4c218bca199a60fc6470b3d2d1e2f185e7168d307609e8f14982b11dc609c2fb0c351e166cc878497df24341b14bd981e227625e8c4770c312ede06a81f0975331f410791dc974b2d145a54aed89c214ea4e6c50d22ed132e2658c5892871e4c3ee8668924f0ec4209492385fa1ba247ec217064520d601388348413082419148e1846215ea46ec2310569235601387ec9193121429b48c583aa2c9a17cc2f9056922f662a885fa3d619a2429c643109f1524743484185a217ea412c0eb248120860848ba48f6b038c3da437d8b5a0df2049c0e30125206e7148e088bdf11bc2f7480d810a2fba3fbc041251d1eee1f892928f3b178c736479b8b5a471a3a5c0e517b11d2616491da8dd3174c30e46e581de1e72371c45f10bd1a1601f86848d5f16ac3fb45cf838a2ea22d4c33d2211168e06f879a89ef01fc32f808318422d7c60f8081182a0b3460986af185618cc31585a889e3197c0be8031237e035c20e81bd02d113be067806700da1eac32f80d324b2149440742a3837e13da14cc1bf15d902ce22782a509de1d2405340ad8e960a6427884390c8a02cc37186e5015a168c412807d0102020c70f84f10bb20a8c4938e0b18d61e543a78bb70891168e372807d010602b40408e1f0baa203437280ad0b9e01f43728081010602b470f85d50b45173e03e80830dd2173c7224285850a0b44162861a8b9f01b403e80810106387c03f8dfb0b9e186c1c081bd1c791ba603e80810106387c2ea87c307823074041807d0b9e30fc2d3818c8b9f175403e80830102080470f40ad85321d2c05986e309e210e432286e9015a209205ac2ff0862125c1c284ae815b0a643a580b30dd21b94278843900fa02042e880ad018e13bc218803300420e141c582411c3638747038e2107be45ec3dd40ad85321d2c05986e90dca13c421c807d0102173c05a847708e6387403e80811c4e388440d80ad0022000c03e808107d601c434991cb1992389205ac6e5010201f403f829909e210e4059874b0dd202d42e78df11b561b8c03d82ff02e6036c17988528b9f173c406c0d9050d173e2188033051102d62e782990dca1d2c059807d0102388c27884391c42203401080b508612036372807d0102388414c874b0166388c2788439101a02d623b84731c3a02d440dcced1c2e2046133861a816b02b400183eb016a01c2406c07d010201fc6f882ff086213ec0188385026a12ba3ddc8bd043a203205ac0ad016a01f4040869b0eb612343ce8527228a37f23a4c01f00420a1406c84308b9f0a643a580b30dd21f0c37184f108721d2406c82d108620e2c2e747498f8613c421c8285006610c423b84730b9f020c04085a7031a1d242a685ce8dd7162c00346e585321d2c05986e309e210e432286e50f76209440880f50a7e1b8c3dd808300fa02042e885a3208240fc7c9852d102a1bac48348118dc61eec2788439014e014402480a900fe020c04088111ee2357c74d819517a1204621c80a7003e1f0c14282c50872029c024805304d91eee2788663010601f404085d90baa1f3c15289271fa631ac3ca874f0892159482146e585321d2c05986e309e210e43dd80c705fe10c40108385072213fc37280ab032e12ba3ddc4f108721ba49058811014d1ba637186e58c8a206a371c4f1010601f4040894310421744491821d0536) (q (ReplayFast.packedGroup 6 0x177c88948e18bb22382702c5d71c0920360e2880c8fef038c3fb422b8bb208aa6fec6451bf94ade5af81688ae319142b84bef97de1a5a1b1d15f0dfa1c7c8ac92b706c54f8e85e8542a7c308c493553df809601e29eeccaf155d4f6e09187c0a7b30b2c8ea490d921a0d829ebc0d501ae17ea182c5d1060a08d48ce5381810e021405f80c927014f5617985f30c354f4e2e88800a7a308c48ced19d0ae94f3e07980a6a79b154c1d68572a79707946664d1182a6051c68843058ba218742e88305279649aa182c5d1060a4f2e13182610b861992182c2f3060a0c0c2e8857b0aea0ef42aa8253068a01e413753c9997e3da29e3c0c90a454f16292853c8b33166431f53c383ca068a9e0c5070a794e161de9384976f03145db53bf836646129dec47f2301322613b8c88a77709dc1a6429784ee0a5a87cc4cd13f13da673f8d3721f233fa3a3cf690b9519de3a386770dd94ee61dc845aa76f0a3c1af53b5875a12642575021851e2f6a7e7c5d10ae930968108c251f9d206e40d90231c320a547e84e678116399a9bfc17526fd4ece16282868e87148c2804677a36619dc14887428e97010c3a54e8b840a0a225f3c4ef033e068c04393af02162f9c02c81691ccf0e1401a4d059a823a2c682814d1ccd35066a08d1f02a63b626a0c147029235029d8c2cf05154e769ce89bca75f00cc017865f230a466c06b93ad886e05a25b6c5130a1a2db29abc0c326ad4eae16b85fe82e305c40ce81b502354e9e24f8175274e4ea69808502a74f13f427f843102ea44fa3e8d0430fa243fa9d2c17309fd2f465e882fe8f530ae43d453a38a1a2b8a9d0c38327294e7e08a863ea73b287413b8a5ca7370fa42008d6aa73315d431d85530aaa0cc49cbc12700694e5618a831700694e161d69384a7270b54129538582624e3a971d38525c54e4633591eb06994e3e7378331062a00d29c6caef0bce2baa9c5c13106654e268838035025212aa336c34923d619b29c3c7090fb50436086810f0c7d4e160dc819ca7070c341858a64a70307c40cd537f893e13fa51cca3908fe28ca9bec4d115f9014e02980a6982f190c60b537b88f2105a89bc8c1226d4de631e84a88adb15b418e4a75827a29d252bc5ad0b6e295a89bc3af0e1a12c424c85430a76066489b8454a4df0874937480b804e202a9bbc0c501860d629bac21704d14dce09e8aaea6e30e0c1eb536f8a9217229b6c271239209aa9b5c5af1739454e2899152a6d30cf46665367827a3c3a9b2d3430659454e2499152a6c7282410e8a5e98571dec6154e298bc638a29b0c33f06dd4cde2d79336a6bf141c41c535d871219a29adc647084113b6289849309d94d662708542a6af031c2925355a2da3eca9a9c5e323154d46283853e8d23141c348534f823a12aa9a6c643122533de2ab8cf6a697174c1d78452a68b441c38ec3ab095d130609e866b0e3a1302998c11d2689470e99891fc912f225c8e153498c86087437e93478eee4564191831d023a18942b5c56b095d4d161cb84b0a68708941198034a42b485433553418ba6116a99fd1ab090d38a6321915f0f8e38a43d1878d0c1a0a3c98f46e185721b8299ec0f10c0e0af48d052ff82c24bfa957c5dd0cc913b609e92af09d921ee43d87a0a2d7178c8b54c118926144c608866aa6770b7c9335339863e051c19b53379e5a2dda99ac30b0d6d4cce2839176a66305840ce51f1899a47c487e532f82620cba995c64326554cb60ec84cd2653120c29b47718e4a4ca22b5c3970ad514ce2f187710a654cae28681d9099a244a994c1d91ac54c9e2f1931ea2cf19ac8b39042a64b1f64991c64322bd4c8691a826c9287250c98fc5490b95210642085a0a63b0b7c93448d386860dba308c21d11a5058e0b18610a2070b7c881872306bd2436486831ea6371bec3595319827a124c28491fd255f4abc260476b8ed617225d9c06d17654c5e419856aa62b190c714409383fe024a978d2f10a05444688891048e471a2c3915313822a050a988d2af21f9460628691809edb457c3ec8f6ca61f08d42bb460f85be183a986c12d047e0cc27b6c50d1ed94c2e1a18ccc95ff120c23f8afea5ef4bdc02a81a0a2ab124c2849154a61318c432b530785be1832982c4910a054c0e0638522888f106c223530188ea10c297fc11d03394bf62f192d2a5f7174493552f98ba215ea81dc5d120754bde0ce81a101ea029a97ac835004e1f944664ea981b20f4c2d34d719e1e35c40a48ea89453120c2428a289e7f04f479f52f38a9a17842e552f188ea148a977c5a50b3e09442fd52c9883e4b22976c4d3190d43a60db819c8a17142c2f3841f21d14bae05f80c903e23d72974c0c7241514ae29590af0a5e3eb2295c52b0a523ea2973cfab215a14b485952e58616458a971c19d034203d40f852e1872a00d296fc3b925bb0e1421852db883e1e7296cc2570cad1f163d9850d09921f1296bc50d25a54b5626f861ea5a745b43334d998922189c6cc52d18bc61f1c88692c6a2a3454432748fd823a23f2967c5a50b424b3623d83d298cf175c63352cb8bc6469a964c4930a2624f427552c78a26199a6cccd99095d4b162eb83b91d3d4b0e31c85a0a58315442bb52bf8a1a308295ed25f0f4a440a95dc12306454ae62869178a56f0a5419152b5843a44f2959c7c70bca44348d352b1897e) (ReplayFast.packedGroup 6 0x464a365c03f01c2076c3658c572426025421c843d1a3611d48c984e509f246446844e61805e050a681c15311b30724399854309b6137446c8d03039214fc2a1882b1cb63982681d22b0e6607242a184db09ba236429f882b1a0523660e4853f0a86131c283808d278623644c1530b88ea464a924c4e502f10b9614882b905c9470691b82e49cd305347344cfb867e1972399d22b039214fc2a1850709b6137425392490e6633ec973930b13c6024459583b923814c2e2ec91c196862d3432191c0a5cf17542e989e301222caa8e0d2fd169d33ee91581c90a8614fc41584a7030a062467d8cbf1cc2340e68091c11a051cce0c487330cc939860a68e6507d63982924c1c927c539e600e924899f739dc73c83eb19f549be0df81769cb7070c5ea4cfd9cb6344467e4e519ca2053467d526183923da26f8c08100fe37c205ec2bd017948ae0e4922b01f6030c062835b06e1492601883be870f00cc0188319070d48b604082b9051e468a915c1c92235482615c82eaa237013c03c9119881e150a4d2c72f0d4926064c085b913493e4e29592e69eaf03e40f84f2197aa050c061801d00f13136239838b07b52ff62c192490db61e2c2df499b989a0f2c00880150e611ffe38187fe932f0f9c5fe4985870a4c024bfc06100c60ce24bbc5d5055d125624a867892d3146429d495d85aa17da4a8c45f091120061a082350f4b4c24196466f88ea10ba327c131229118a630587a50acd163e4bb88010c52193c4b4899d0cde163c4cd466f86860c0c4bf930a8b1f265c2f2858f05b20bdc4a8895d130a175c4ca89990b5619bc790495d8872265c2c782f70bca18041a185dd0cae18c48c4895d1d0f19148c5458f86860dcc7d987dd0b1e265432b865d04e618b40f9857692d3193c4cb880112d2266c2d892ec92d317542e88951132a26642f3866f0f723a1a327c8010c5225dc32785d5060617444a8899512d233344bfd18d04e606dc3dfc0f903d5193e4bb88010c52193a337c78f263e09dc4b8464f93363cb44ce866f067a25744bf89950b6e193c93787b90f7e25443c7868b0bb626644c285e322324dbc21d860a92ff266c796899d13321fcc4bf85bd1ead19be4cd8f2d133a19bc4ca85d7130a1fcc4bf85bd182f120484647f38aa20ecc2bb466f933a16dc60b899c8c5325dc10b8f93132a18a44cb8f2d133a19bc4cd85b7223615244cc466f8c52265c796899d0fe61fc42ea830312a226642a4911b0b7625fc4b4866f06d925a619e896925362572337c303199a06dc30d93d50bbe17c488880db098e03e420b859b04e118a6321854726ea266c2ea89511332179c9048cdf133a18a44ae8969061619bc18e5209867a0d0c4ae899d0b5a49ba314cf2d06064da48c691452756186a2c6c6290b191e1e13a8bda8b1f17942d585470f0e163c121826a900325dc90487b7221a48ac796899710023ecc4cd522b92ee26748939209a41225449158801133649844ce864f245a16dc4cb926b1329498679683430cae265c318862d16b215d44ae8995043a16ac7ed522ba45620044cd466f8df2443438286830cde12e419b522ba456265c10b8f9326ea26527c9c217046a25743228f9312d148b62d8864ea4573cb4885899ca4130bdc915899524c2085c904922d13394826796899724124dd67d992110d5d498617b82af24c2444c4ce526185ee48ac4ca922d8c9e16dc904522b85ee08c41579113133a193c2ba8551132e16c4904c61d1335444e796834313fe09aa7bfc5490efe1e4c9f485689eaf178c8894f559eaa19aa1a3c1b302ed09f61bd846700ca020c0d686b1240e0d1c9049213084609f40b3809882cb03c40b24c6f80be31ba309c6130cc93cd621d86d09ddb00842184e5b82a6053472d4ee5842e3e4a76dc9150e3d3a7e16c9374915f318c4574e578766176474f491b9236395a1cfc72d073d3b660a481531db5395e3f8850d0fe204dc43f8857061638ae09e89279eaa31ea48dcc630fe12456388890b861a0d2a482c1370a1a1fc2475c13d10fd22e60a38360908712f480247f1a7da1fc241fc149028e350a3f8c06b00da1fc448585a70bbe38ac41f84c72222246a3f8ce2b107e131c48d91050f6e1d74421802711721fc4036806900ce16b42d885830b0a241448a8f350986131449392730922124c2838f7f09fa23aa421ce2b12361fc472b890b1086162c8894e579c564f9448d486d8bf6169a41fce2b123601b4034883f09a63cba41fce57004e1fc4715891b00d2019c2698d1f1dda3b6468280e7107e0cac772910b03ee00ec3db8071221a1a4c66d81390cd120fe715891b09a620fc436830b1c5648b448d4eed80d2033c06081f106ce3c6a72bce2b1236229603484d31e1d1fc6034806b1dd201a40358e2b1236134c0338d0d0fe2054c7638f5706ce3baa3f8c06b00d2033c0608e571dda20fc19e8131114a07c43f881cf1d8d3bb6715891b1dda21b2667cccf00e13bb6185922b067138ae036806b00d204dc9308e2b27da3bb425984df1ddd4fb609e886ca4c321b409e9261107e0d0403680691e263c2c2c288711215498643693ed0686030406781f110da0c2c068806900ce0d6487f8d151d9e1c1c0a99260a7db01ac033826f042e1f429f5c31106694fa698f821704ea0aba9f3c63f09460cc2939c3b324e54f96036806b0b4e)))) (q (q (ReplayFast.packedGroup 6 0x206e1f888b690133a040a68e5e900f160c2c2935d029a3c5a03dc05f0116021403d8089010e3fc47b08e11201a3bac8058fcd03f2037c01c810507e20dec667451d819a032492584dd0a39200e3239011019603342ff88030a2623da401c08b0112141473b8803203212f47794803810e16042e38f6309ce23ea3f5c5d7247515d6445827711f5141628285830b023fca282d03d0b0a3fd2047c505019a032c04785750fd6098c12e92fb10d91fae2a887eb27ca0d3a3f5c551019603241a893e5019602fc18492fb04c2359a2bac7eb123214140478575019a032c2ff8803100e35723f5c5050bb2023c2ba80cb0192021446e82fb06a2200c4044575810a15d42ec88dd27ca099c3f5457584c6099c06580bf069e0c242e885750fd718b432b80cb01920d440158253232224fa3f1c645225519b606580c906b109f66fc8dfe811f023c2828925123109e6676827919d60a3c677427985220a4c6a3408f8a0a022c042807b0112021c33687eb0fc6252490b889f1af634ac6ad8cf11afa358468a827904ee09ec071846706f606b4082827d08d619f420f86bf011e05aa3f5c5050cda033406587eb0bfe200c40485d10c2d200e06580cd0bfe00ac12988031aa1202606580cd0bfe24e449a85e31b0d1fae06680cb183e1fac2e885fa900f504c49a88038b0a352a3f5c5510c8e169496c926a8cdb19b43f5808b0112021c40188070622200440d82651012195c83288510c8e142c13b883d10963dac63b854d0d01206e04280891035202610b826522ce1f4425e9062900f0214044887704ee386481182951fa209948134803900e24944014807a42e24949259411102604f42898f1c8fd724943f588071012174444d82df10ba485c0428089208a099409e8ee11dea0a4c6ed4809819600ac40486570c8e094c8c88892901302fc00d890e8fd71fac44387eb115a218c1888925101209dc0448c7723ed243e1328079232e103c2bd47eb810a02243f5834e8cdb25240658089005624244588925105a19b4129825925f6253416f889f04ee408a336c925105a25244418089121e24fc2d39217113e177c1888277205e3be425e866c924b021404487ea92130c846a24505819600ac6a785051262242449f82530b5624944a2890f810a02248c88265121d25164a680cb01920d446f98918924b14144988909127e16ac4a680cb0056094c064830304ce0d448c849098a0a24c49e389089233032c064834f06a1242604480851212097412c890f855a206c41649098c8623fe2d385df23151e7e318879e8feb0214043819b241a1fd2282c01b017e01e428284df0cb91416282801b017e01e426f940d102123ce09e8e5491c71e2c36d48db851e36fa46bcdb90aca3712285c08b010e18bc28145058116021c46b862f0a0a140ca08450591ae02fc00d807915da006c05f8079011618bc04385050c8e3bfc2fa850a91af195405f801b09be01e2285c8db0a16235c2d588e28a17022c4798919128a142c47f48f38b56242449292db11e5236e49c890f126a23dc96d88da9a9f35646a7940e9aa7032c06685fe9a97032c06685ff019600ac129808b1aa602246a58d570b0224d26a7c0cb0056094c064835b282624d42c28d4ea827032c06680890bfe5054a094d4b9a96171c6ab54159ab6171c6c35413811635f26accd59278f032c064835a9ab3503c6ac9217278e345425e8d82a78f191c8a680cd278d35664419217027a34526a2cc61069d33b66768d45052a3562a08c0cd01921492a07c0cb01920d6c6bd53ad91ce107c9284d9f805a006c42a8417275a104a6a8cd9f0b063542a06c0cd01962ad42ff4d5d811235740458d951b3e171c4a48c1f1269188e0198031063115ae24886230ad5502e1dc8fbb1c095026018849d24df140c93784fca80f116c22b8397083639c2a02c2b301ee0292a01c22f055d3b6e76d8360a803106c9b753ff81f2472252bca57149a16c452846258c4a0c729fec2fb0dd14fee0f2853ca7f307dc9fbc2bb0b894fd621e8824a7e7269c2d589aca7e34f3c30a40bd81e202f29f7c33d23194fb61a18c609edf44041af82751edd3dfe16c8f7e87230e4427a841c821b043401a4cf98a0633e427e4bc5803e2f129f4c05101554f9611893e18bb215d29ecc3b909514f3e23e93d8a75b136c1df525580be01840328d18a41303a43049208a47b14b40ed404980924f3a915d3ad070a05a27a9c49324a937d62ec93e09a2311f4688454ba4563d4c6fa4399852a005400486d524261b3c3fb82230a960e6491e53e38bae15ea938c10b021e13fa915c1891be9464683185851ff143ae2158394933716144cd46eb88de1baa86ac0df00e14076168828aa0371c3c8805017866e189c2614e859cee406c869858b21d539de73b90170b02407273bc5850b0643526ffcdc71d0a061473b4df59bfe060c6fa4f53830e3d4a68dc931105a087442d413b80820a5409d87f69a230b5c2fd448b8916129c684c1c90a851bce36686f29a0749c40ac814d1e1d32de017813491b30eb42ee4735805a0efa399c10d02691b2e082816a891707242a188d924561ccc0a38d03196e20ac72d80e1011a07241ae85271a3a1cd468c8f6908c21b2c0d38d151a120d9404380ff1a22464468d843d0d0a1a943ad84870916009c3038c011a4946468eb847509f2) (ReplayFast.packedGroup 6 0x2448fcdbf121f099c6e0490d81e21824246482380123742173c28f05cd16fe2c08dc511ae0f8c66491db0b7d0e4623a83908e37020494646eb81e20b0c1f586ea834b160c61186db0e36208c2e381a51b91208e5f88471178e45da007c6050b0619cc040800f1b7a2f0c167828d050d19ce15d80630e6246840fa81ff051a0a0c6de450f84ca37020d2cdcb0012371c5af8dc3034a143c6da81ad17aa36ca287c4f91b9e06c40888db286ff372c2be82bb00062f241bf846108ca118c6e38dd31b9e17bc6db814d1b66070c28740038006003c41145ef8afa06e423c806d0b3636ec6e882bb005a19cc06d8dcb01f233a420088fb1b9217bc50248fb8106117c1bf45ef81f211e421285ef083119ce6e8859b1b760aec2be82d11b7a02040ff8c230e621b6c3ad86731b961dbe22f86f1940a3722339c1b908f20f7429185271b96182422f848f1b9210e472645ef90560e140dc84751792143c81c8ce908160f4a287c1412056044c2c84011828236ca004c58107d20af430380f108c201945e3800907961cdc8f787890ede1d5c2df85ef091a4c8c3e387d90f1a31ac8fc85110cd500260088607057a03c41f4846100ca2f1c004875723f212342879176801300540048607057a03c437882e7051a16041f482810ce601c42e28ce91b7609646dc828f0f8636f2378c3e90c0e03c423086f10dee47bc3ad8cc902ca12341ba837b0a1a10e46e493011b9d23de6df82bd01e20fac3758dbb11ee095c6e048f79b7e37442c083eb0c0e11840788db9007601c434c869b0f121d6c2e08c630919239e2308dca91bb32fc6da48b799ce242a455c5d505f6500a451c5f704e5226e7d288939a6e0544766488b91160a4c1478dda9117375c1488ee0910f380c6b4488381d62eec42e485f88c214bc1f3848c90bb10ec4a84855839e4d72425c04f00f120f61f583df1b25207e1fa90d690270c0c13947a982621fba3b5c23525f51d0e26d85428d0f136c88e468189b612aa016c6810f72442c01646818d0e00b213dc3890cd500b60169251005a1a043fe827b0e8621ac9754743805a1a043fe8f5d005a09ec44f885b0c8a247c06480bf011602240f887430ed60b6417b882d04ee1eb435c82971a360c0c3f5894d11ce107c241903e8ed700b434087fd113e216c1868645010a02243b582ad0fde085c08e8c0a8ed7032405f827b069e07c23a1c02d12911a060168949005a09ec48f81d1019202fc0c081eb0e8602140448087083e239c3408f4f0ed6227c13b882d0bb648c23b5c1810052006c043885b026a048c73547438116021c7ac868182ce227a275c41f0ed613aa03dc0cd0192022c0438742805b01ec066802d07b601ec066802d16ba0f4a2bac29305223a4213dc07b019a00b413d83d326b60f6a13dc27b10aa239c4a480cd0192022c92589030a4a107c249851319aa448a285c643237509ee404827a8a0b191470e427b9292253406680cb0bf6178c13d427d8c8a45b213dc0cb01920d64047c669198245b203dc27b04fa032c064802b04a621ac1a8807b113e224c1a0919080f709f4435827b011e01bc03d88b10a0a22aa03dc27b019600ac129827d242e023c03780c9010e0d741a887a90a0a220c188883d0a1615d403d8585027a3c5a2bac27d011e01bc06480bf010a021c11a832b126216ac2d7894d119e367c0f8819b1c021ff2285c0cb019209f41ae835104f600ac129808f00de022c043826f20ca08d449886430a8e1a0448193050fa9141606580c906a200ac12980cd01160224043834104de08bc41e86570a1614942ff8e850a0a42e4273857510251ea606580c904fa0d741a8827b0056094c047806f127e0d0413787a9045e207c13b893484f709f413d8831868221c2401c6431c391ea60428089100509ee2be827d011e0214044889f04f6169c90087a9105a24644a482771007386401c80df011602248188c45205d1ea60428089045e13cc353c25b055909ee047827d113e15f418d80cb0192022c04280890bbe1a9c1468831045e08ec1a882ad056624c417d85db129a25242dc88030f5209ec4a14803811602149d68e3c8f53037c01c90d50d2a1b3c1108fdf188a3f82353c883113e20b42ef89490a3b09dc42f910084fb023c28e885b11060c2c03780c90052006c0a088030ffa04d40918dd50df21c14443890904fa0d9c09e8e5c84fb022c04280871cfe212c13e8e7b1ca621741b286a7035a05343d48e7c910f006c01481350192050405f834503d23da2401c08f0a3a200a43bcf9d029a3c1a436c1491d41201e09e8f069007216c441830b0fde0474403831e8a3b202428e8803019200a40a080bf0036021c09a81e9109701bc425814902a63afa425ce511cd520f67c085851ec1147628e880390063d72403c13d2439200e40480cd01960324014802b03920504336883d0caa18bc323850b04a617fc29288030956047443688071146212c455486d81920334292888b1126212e289901e900f201c4258863861a243241ec0c9017e13740f8481b87e233ca28ec809019202fc0f4851c9013032c064835b1211147606680cb019202fc4048f5b249620f426f851d011605240a98ed91daa3b4c273881a907b01bc0ab8d409013006c01481350196032441e814106b2202242ec335066e1614792483d819200a41a181411cfd)) (q (ReplayFast.packedGroup 6 0x6a40078dc708c20fa44cd400f844636dc0d48dd111ae092c6e6840d0ede370c6e0800f04ca374c1ba8db886ff0e34257427f9ba611f42f78dce840736fc30488d708f611cc6e98dc904a6080c1058db904fe36f215bc40100be020c15e845d177631bc8d78037070644fa09cccdb239604e400a8cc88233235c1bf40b1805207040a09038805300c40588dc70b7e36d4014845d08da119c36d8dce8053236c0588dc70de236cc25b8dcd023236ec34e8dcf004600a415b81a91b6e370c11185390b8a33a46e985991b961bac6df91d506d247a22ccc0d908490ade2cc81191b76370c0588dc7126a04646dd85bf1b6a1bc46d98061056e00bc38d87311b7a07dc1418c531b720a74146835d234636fa2ccc69d1b9e16fc6da80310106372423a85988db737242ccc4f90839046608c83cb85a6370a08cc5bf1b6a046408b802f179216646e583cb19d202c46e387bd11ed16662cc8dd2879702c41e58dc68b8b11f421245bf9b8616fc2e246d389ca4d5a34ec0b11b8e17be37884bd1b6516fe2df8dd305ae370a2dfc8db0de236cc09e80b11b8e11bc3788db3035a0adc03f85bf1b76162c34e45bf805e16fc2f788d71b7e1ac616382528bdf16fc2f786f11b6606b403f80b11b8e0adc3588dd31b82097c6e88ce90b022f82358c5bf005e4e4a2f7c0b11b8e00bc23793931ba516fe6e880b11b8e239c46d857d0de236cc0d6807f0162371c15b8dc104be2f8467442e785ce36ea058c6f11b6604f43788db300c20adc01880b108ba11e4239847b1b9e37246e58dd30362020c41186b10eb612d46e685bf07ae0f742048dc51ba2180c42e45bf816211e46e786f11b6611740d88dcb10460adc2398dc901060184358875b08f6374c063801d079e01e46748dd10802180c36940b1806202c41e9424b844616fa058c3dd0de236cc01881c11792370c05880af017606c40d481ad1b9e36dc6da8223022e046467487491b760f6c12585911e4e06960d28dd2849717bc6df82b7006207045e483db0afa16441258dd30db6181c3ad848d0a4e148a3a4c2d3175502c66e183dd0de236cc15b8031004600a449283db19d215f481c814d188e36dc6e28dcb1ba21d2401e882301622f646df8dbb0c12166c637861b10f12f66001869c924b088c20689251b6d17be2f78bc38592370a2f7c6f11b66008c01481c10bdd2eae01480230382036c3788db300622f240d881a9035a373c6db8db51886045c5d54bb58f7a36ea5d5c59507b506960d28dd0927337242be8c4c91b7208c6e5481d8b063742378c1c117a916562ca859d0c7d0ade15b81c106b6370a2ccc2530b27164c2cc45c583820d6a288c1ab127107d62c182c30b8a1b6c3ad8510804b00bc0e080110afa00941278dba804b1bc40158025038207d404080831b7a372416284730bdf17bc06d8ce901fa20720fac2c308ca208c0fa87308de300ac01281b10352373c6db8dc308f21d221bac2bb044636dc076847b0352018c20686f10afa0f546368beb06ea0e0c6e48dcf1b8a478c8d787290da23742378c2bb01da07dc2e286d5237a1cac46d8dcf08c62eac04186f091b711ec502882b07a637246e283751e6a37422dfc14f1b6d07066e181c1038a36cc6e785bf096a37322dfc5bf19d2236c6e3840d01ae030c1e98951804201e2492c14f1b99208e07580ef104516fe2df8dc291b7236c25e8dcf038a370a487c031028523ee108828a91b736cc0e08dc291af03b407488239b6e088c67442eb857a0baa40ec14d1b6d1ef612d8dc085d7181417545bf836e07044a88db6834b01b401680db19a60b4c1648dbd1b7636fc04081ff176a03a40d2924c8a230b0c22e847908e6373c6e58dc9080203ac47d8511091914860758c6e8a1f03f429043cb84ba208c6df422384460b9e12f8dc08447374407c8dbb0b7e088c6e681f305ce371c2068bc3228247246de8021006e36e446b81ff11b50b9e1118dcd0f7a373c0f98dc50b7e36ec6e8802d01f216141f1837708da0f2c39b91ef237a1d5c6118dbd05a20b9c6d9852108ee372c6e4890f1b7e03c4304885c85cf088c6e687bd23cd088e6e58bd90b7e374401680f900ce24946e3847b178636f411180db0a4206e46d984b51b9d088e2df8dbb1ba20b2c6df80f10c12143c0ff82bf1b8a36e446b8047051e0b9c40e822291b748cc2be8c230daa1b3c6e0822304ce236a2dfc5bf17b307cc6e6804f1ba203e403c840b1b9624946e345bf9ba236ec6e98dc517e216fc6e683f90a1e2f622dfcdd317e237146e88dbb0b7e2f641fa8dca8b7f374407c91c9081a372c2df8dc697e33744302891e97b336e446b8bfc978f0f741fd83d5070637125e1c47b01f2019c04482d101b614840dc8db31b9e12d46e6840d228200849664bb5805a16142c18dc7176a374a5ddc60717b125460a68db28b9f0504089939e86cb0d942e74945897a004249cc463186517be03380fb01b502c605880bb08c2117c23184651b8e37246e78dd3011631349e785ef1b7d1ef603380f903e606e429c8dc51eae24e46e38dcb06ee11841ef8dd1005a16fc23e80db056e0b4416a8dbd0f7a36ea49cc40d17d63cb427149358b0a374246ec1b1035e23746d9493181d601c22dfc9251b9a07cc6e283771ba600243018dbf04c616fa492c02d124a03e403384b31b9e30046e149259ba6) (q (ReplayFast.packedGroup 6 0xc040f083728c2b04f430a4945840a407249cc64724d6095c929492788322ef420b49258ba6337202ec05d1492284409e8615143505ee0dc817a8c2b0c44493405d995e29748a6805d14b632bc52e864714aa17942fa89251422185409e8f488c2b32bc52e86150a0e017452d89390c5a191c52a85b30b5628c452784e127ca187c4dc931d144924e6657914d14b924d618887b09263137425549259cb6185208ac109022a12aa48fd02b0dae12aa445c167245d21de323855124d64b64967485189ba187a426c64308d91b56991871e8d9f191c8a6405d80ba185629d84c709ba1852267d1270b76133a30ac65114b90176367861510ee297428385df0daa131c02e46d590a2213436786d490ef137455a86cf0c2a11f48b446d59116150a367c5d1149e190c99946758c8645821ccc5d905ee392a187c30f173a179c5cf430f8bc617945cd422190ee359a090c1f700c60a54020807d0daa0e6490986cf0cea0924110830f0242458a47bc5e318563bf243dc87b0c15092e2f2824a91174fc430e46eb8dd6222c6ec48e78c46306a46ec13d02b5236e8bd86ae91af14349a6489b9f1e3ba40a68d4c91070b4c129487986823c3a411c33f0cb11b0e0b381cf22ea1b0c62a4659865a18c432c481d89ba19723dec12325c91e6e23084888f23010c1ce89a501291e2632287ad0cc21dfc38186250ad11dbe6f6879085eb0bd41b8474986020dca39bc12f094e4b82398c1c518c9156e1e5855b22ae007c09a456d861a15b238dc3b127c51bd603693a082fb05dc0be81bf09f91bc64778f228dd702344458edf052a3bd2372cc1b07a51b6e0628c06824f04b40938cf68d3b03d4054446988d2338a34cc19f00a206720f7c0bf019207ba349c27725e5172e2e5923f069119ce2ea8cdc8c53042c0bc45ef821606cc0bc45c581ea014405245bfa6120cba0adc12302b64c6c6ea45b598360f5a003c0071d6216fc2dd85b5171d16fe75885bf172d058e24081628b7f1574758936a8b37175471145998aee18ec1984473877612ba236c1cf22c10f560e78c2687a3176c15a43cb8062008409a4381941227e424189e686eb022c03582d51ee10d9e045847523a50d9628491f0801f003c7168e0d051e38921a8c9ad0246297a176cf0d1d4e05246b742e785ce43c4302905885cf180c303905e85a314345b342c38a1a2daa15fc1b30f7d0ade6b882b71cba055c68942b782a2052c67f429d8c8a3222149c277079240a213fcf471b62052475e424b8b56151c3144239857e1c6a111cd031135080e18593da83ff0c5c093913883eb0ebc25841c184ee44020d2c1c50a45046611c8133066102f69a2803481630b5c8ec402980ce103c9c4401181da0042012c04b181d003e007902505263f62007c29505223f52004c0ef1819001e6aa879b16922d3a001cdc300061bc46d9800f19d205346db8dc106ce4dda001c0071b8e000c004847911ba373a004c0071b8e003c67480030de236cc6e18029038206b46da808700da06c46e78c010349000e6e58029000e371c01280091b760aec0078ce911ae02c46e2803d07ee31bc0018083127102c605e8dbd011200a40038dc700da00940048dbb0576003c67488d700be07041c180b123f2020c6e4847301b60b446e981190afa000c1ee8a04823300246dd881d031902c60038dc701620f4c0588dcb0052001c6e38025001236ec46b847b08e6374c6e4860701060f5c2be86731b8502f66e58029000e371c01280091b760aec0078ce911ae017c0e080810e3647e42be8281017637141c180b124660f546e980d9017a0d741a88dc28163003c6748dcb050202ec6e280071b8e102405840bb807a0fdc4984029801e33a437890390052373c2318dca8053001c6e3882b1b8a372c0078ce90176001c6e38025001236ec22f83f71b92046462640079b9600940048dbb0576003c67488d707d6118449a800680130f2c6e5806b004a0b640e08dd1005a036c01482031b8e002413f4029801e33a46e8802511ae00a40e081ff1b8e166c23c84731ba6373c6e4824f028207d415b41ff8afa11740078ce90802009430488d7038200246e9847d08ee373c6e48ba10e6e47bc37a8757121a1b942938db703e20d7490482ed1b7a0a343e141f5836236ca09cc03d07ee220a012c0251b7d00de1f58930804b37445da8025005a07042c185851ba6371c1658bb2804b003c674802500d201ac0368db311b636ec6e383f11b8637041308db9007601c434981391ba60d948f340258446374c01681c1004a36ec0fa8bc301b500960ff82231ba600b40e08c4b004a371c12a8db911b6092a012c45d005211e41e883cf1b96373c14e8037004a44fa14ec00f19d2372c2008603104624c434c869b0f121d6c2e0848d0c96149c29484e31b9907fe0ff8bb48497003c674803b005207046228dc908ea25146e741ff8446374c0078ce903820b0c0fa83811b7a236c6118cdb0d2607fc6e3846f049507fe0078ce9178e003c6748071007a1bc46e29039070610241ea41f58586003c674845d11b6092c6e38dcb0c0607d40ff8dbd053a07dc6dc424b87e2001a111c02d001e33a40e082cb1b96036c411847b08ee371c6e48ba10e6e46f4622803b1b7209546dd8c23053a36f2008c2bd23f1003e48f8dcb05ce00a40e080110576235c6e882231b6e) (ReplayFast.packedGroup 6 0x24b627792630cc91cae00c80d1067a030420b82f7014601b40348067004e32bc41487fb10fe37ec09e8f0b1a26377401c8b9d01221a54472872b075e3c2446ac3770739230e068806900ce0adc1b58d04882f2354461806d00ce22bc20b48d59bf6230c2698027106a219488287b7119b1c1418587b0918703440358067067a09c245fc223065d1ee66b883308d5f04c46be437d8262088c65843598662088e31e84aa83e304c42574137a29a13747e140d186b242f41be80d106b2088c09b80cf018201b403580690d5e1ee426d87f103e2076492e887e8f730df41ac892d04451abe496893a86fb0d642638223004e04dc6138341119a0df470b88d486fb088c0138c270682233406888bf06b213bc6b4837d1ac218e431e884719be4f9a1bec359004e034445f8c270446009c1a088cd098e441446387b90ef60df445d823511850df609886af06fa085c1cb8d7d996235c631e84ae9ad3088c0138341119a131c88287b90ef618c46b488c71962085c11a86af117535a63178d6189de04c425792890cc9309e1ac8835184e009c92088cc99df191437e40d186b2088c67780d11bf60d046134d55861619a43ec87db26ba1bec384933881a30d6411180d1125b0d046aa40d199de088c6b0806b00da169c06980d1125a0d143b585fa9ac34c8c035806d0b4e177c3ec86689a4f08bc6584cef86b2131c693435986b233bc1ac802724ee37ec45f84d31a4f01ac03685a70bbe4442677c027156a49dc45f435981a2033c1ac802700da01ac034927710ca04f47758f170b0a3c7a475d0bb202a161485448c38b6201ac033826d11860b644754cb9a76e4402475c5e122a122966778f1c912717647b743d181420f42111c223114a224c457c4db1235224e03388a500da105a111c8a5019e03040348067044607c40f484db02620ada111c8a5115e04dc03480670446136c3f881d91d9a23ac03487f103b2019c44948a5915e04dc03480671bf622941cb8d271ac2357446a81cf1127224c65c4d61906a349c4578dfb21c60474013806900ce088c26387c106162192693c8a5072e22bc6fd8027026e033c06081c903d221946ae883509a6349a6aec1311ab312bc6abc63d065d337e10b8cdf117522964578dfb026e01a40338d57114a131c25392611971349e88287b90df601ac033830b063a3a7c69348a5804e219409e88af114a37ea6abc0d1019e0d648304d5589c2246a613c4dd123522be4579131120922be06880cf06b201b4035802720da195c3239191117d22866778f1a8acf151c2d58566826f04dc61384db114104de3f8850d026e22ba613c067184d35463b09202907b20f46d4929921b52f2618790ba859f0b3c5e4483d9c2620f46ce4d4f8bae3ad26a5c62f09be325a2e3d0bb2156171c81b4d478c06182482e4d4595e216e45614b9397262e547048b9e947b14342898a3c9a830e0c20580c707a5207e1f1881e9a6f433c86f83df21d930460b38c109a57117c21e84872356025a67fc5d50c3933ce26d84b099e3441c2574ced86ee33b2677ccef097a12d48514cefa14a12dc859479d97062e5c5ca879d16e533b6032846f23e530368498607208d23be31c8c0c8de323bc3788de308823cda246c4650c0e1232675c0fd06d20c22674c543037214ea673c1d112e5218e1a88af1164e218c52f4ce399c6069c0d68ec699c73d34760486d90da359a155c2ab0345336e23b8430893f127c08d47d780fe1f5a66ac1bd18690436033804b0219334e10e8df68aeb15d40014ccfa1de181482b4cc9896e3ff2356c4d3099a2cea22bc61d08ae03dc356423d8bb208f411583a899830cf49e54cb38c7a126424d934319610e261c48fb2896712cc25a8f169913190c3304437837e11d48c38031086d31de318863b0b411ab622b86ad08a531b629f8c65818e035c0f44c6389b622442588c4b893604d2622c78f28011cd600d8734979f059c5e74c4385f646c2619c08505590d5e1ab82c91c4d30ae61d82ac8ffb48343fe423d847a15ca2bdc11d194108f6662823d0af5309e036841711410c6610683190b29308e4d185b91359303e0e493c0981b046c67b451fa026147c81b4c0b9e263b8c2b28f08979f2f3c62a4c079d1a20fc76e4bfd97fa3e5c3028fc097fb18243018f9a97e3419c822860720dd218e0e7886297db179c9ae4be198aa47ac33544cb89962c624bdc97b1626073c4cc48c5971a23144d64bd9a7060c7a0c1c18306c12f2631886370c7a23ea5e3c11317d92f0e31d86310c6e18f410882cd203a168225fc4930a2612fa5dac49317692eee2498513176b4ac47a94bb396ca0e6c5a844cb83b2132a42fc0ef10bd20f61f4883c85cb10aca0440e381c60b920b2c46502c929560178a549757136c89b446788ce4a1a5d0c5db19b919de8e7867692ef0bf44bb4b9d807243522e2c1990b8917be0c985ee971f01f46f841bb837646a25a4ccb30cbe4ada596c5b9266d2976232933c94b7191c2d04a55803a4e9a527c6452669208600e882086ff0e0c1bf4a498a1a2cb2518ca0508ad228e45182708c8319043228a44848f03d41234a2580aa0e1422683be943706f46694a11825e04a467b43b18bae0ec4229497b83a207644bd44cb89960d824dcc50d24d9269677f862f22f91f9e63d875125511d9e28487e70ece1dcc26691789337)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166208ac1150285385e5ea8c8f036a0dba4b4c4db109223044b48e17074e10c2634c3cd08290e862eb8c68802f005c39783a08b5b2a8c2d68aa89d0b0ecc97c4e81875e116a73fcd671f3a054c7504e7b805a08d445942d18a260b4273bc33d1ca539ae1818e6784e609c42fb82d306d9397e66a81bd1cab063c1974e53826235741978e51876a0e9c432412d825a08cc1128e5094cf47745334e318b4e3934718412d865a0ccc09688649ca3019c432832e9c970f340334e33860646341b981b727aa0d6a718c4fd0c5e4b0a17ac0c50186031c0f0835b05e938b61e684129c4f073c1b04e2580ae00d2711c5df248d387e2ea88ab045e0bec4ff93210569386611687ec9c2f33e48a4433b84860cea709cc0d049e08541008ea9050d38369ab853e9b1300b42cc85a92312206e1d6831518191eee40d87bb252e3622704d39b1ade0fc483f4e07a7ae0d6a700c161053937fe46385a08a8331942a04dfb8aa2494c1c192ce8b3308d42cc4df989b622446f68499093637ce11b8227006937c65af84109bdb15dc31c84a88b3300b42bb85990aab154c2aa8c0c8ec71d8c3ef866a9bc7035c23e8e069bb70ef44614c69877231a49ec4457a48e174c22b85df1ecd376699286689baf144c5b247339a9211d467c455b8ab61cca6e9c1dd02e63b2267cc49719f11aae06193028b27186c35585929ba3174c22b4c0d826630326e7c523037e140a6e6cf0d029a35ba6e5c5250a7d33fe17d8cfe9b7f106c66148cf892e233a628c3a70069304620f9040981b04ac01a488b8926144c445491582c22452599d16102aa458a28cc5191071127e0ba849e919f197c93d82068f3304a400c47498c0a0d7a34cc1e70e91105e6069088801b105c6578a87001a260c561831116863044599867313c604f434c8a35243a413234ccac313063044599867313c6125c32f866525ce2d3413b91010e2a1ae43c98c51053500366578b430c862a1c561800d1676390c6df400d9b8e105c6578a8715862d0c46781e5198228d46e58b33169a0c0c8f2800d13c6413413b820e801b17543328799231e002c8e7869900f21fc40508bd10019372e5618cc1146a2a1c33989e3209a491437c4dc7995e371c59d8b431b93190c4e64dc7995e2d0c580864322c237168bb8dc383924d423d3c1b70f4e07aa524c513149137063d489049b6704c43d48db29b7b02840cf4db9827a0c446de87b0882f105c5a18a870c862b0c6dc8dbf96661f1c6ddd10d173236ec3354dbd8e0e3d543888dbb8a0e183462a4db9958636de18888cb827a144c7aa460d82c2352220bc41711961832628c21718a239bc20d926e882f105c53f4db584ee4c9a6d9c9050955105e20b92ec8c1b18349764db18fb222a26d4c6092159367e78d8d81029a3eaa108c2110511194654384d30ca22a1a46ec1d1099a23726c9c1672631361e6f78a869afb04f47894d698ff60ab26b0c7ed09551f360e787cc8237046c23980349a27031416a8e1e887f0c34308443b887e344c21e843b1c61344e83984411c6510fe71a9087087e41d267bc2b91fdd028e05181a099e31914890437d82620df425884ab00b63d2a66fccaf169d21d68218dd5042e047443a4387870e0efa662d15b126932ce0ec87cd8f9a24d2624d28f198521d643a910f07a1309e137826b180303ec03c460d8c1a2b0a50dc6230dc928460f99235034524ee7d38d75029a3c4a496c1bd21d1246e0e8934c82db0c040b64019803233c2477c01911dd241600c8cb2847b006411e48f380322842472c01914351cde00c873686cf00641b348c7803233da093c019024d0bd600c82f48163006405840bd803202f2461c019198905b600c816c917700649e748b380324e62457c0191ccd21fe00c938890cb00649ca485780324e1241ac019271d20be00c9342875300641d4482980323bea405c01923a91fee00c8c488fe3006460040db8032036a01ac01900691fb600c91068f834134536472b9e5a2cf2391c21d0f110aae19e82f7045e0aaa306cabd0b6e2b02277c5db01420aca26bc68b1efe183220bca850b6e2a1a155c7e904e648641b94203a1a2431c2738f84815702ac72c8051095d034e07b830881a300649b240cf9ac61c8c98340c19cb632fc6a440a3a77e068a036c1b3032607a2035c3ab095101a62e28199026a043c3864067803204b49cb401981a200641a180190cba006426e89048047131c30f40198032034401180d3019e01a40338d5d115e246c424852527f5019e034801901a201b4033833d115e1052034c01901a2105c17b830309de0ecc013c3af255d0066068802309de030403481e50cca009c00c806b02623574155833280d74bd4013c4d31bf50066068833d106a009c432830b1bf6105c17b880b09de008c034866503ca00640354069804637ec068841705ee13bc00c87f100d20cf41b58665004e202c41a886509ae0c2c035d12d0f8222ec08e85d71242068a034c027082e034418187f1004613bc0358067118e01a41b4866524ae438c24181311166498c13740698fe237ec26b84e320d1008e03484170032008c39581351236028c41784d30fc9028e01384d31186028c26d87ec8147134c10188af106901a600c80230e5604d4060841701a20bdc051806910521fec42b812300060244472892d1bf61c6c43f928511e5) (ReplayFast.packedGroup 6 0x8940118d59026621ac464823509460aac128827105e229a4502899921ba1992128c25504a20dcc1b681df06b51ab650287bb195e26a45a645ff854e3362011c2ab00460cb41998315069e04cc46485ff00460cb431e84a90f4a138a2ffc4a70706206c41187850019164e4f889cb13a227e46c98956852710ec545402380460a4c271936927de0c0c54c9145036e07ac05f8d470c3612ac2ff83290b250a4e56f80238d5a0a4c011864b046a001c5248dad174a4dc46b248d797622662356c2930cb6192c11a8233044a32bc356886b05f223241c1878516862cec68188d68d5b0a4c4358d470951192e26886ac845b08b41d688c88527138c011c64b06ba0a4c0114bcb8c862f3a5d8ca050f752e9635685f521ee2d1e5a38ba4949321245248aa789a22a9a524c6ad1492146c87948c990ca23225c4cd5709592e1612e879e8a43400c0a88ee881bf148463780df1c692dfe5bf85830b0a42125bfcffd0b02402259cd21906652c7e86790c90802363a3d2c33f0f492c4e9ff8ccc95bf21c47354aa988b60bfa553d0cf1b5a0fdc8764a99818a03540f54a698aae169c62c83948b4b29a42d24a75814a031447d4a69983644fc37242d785ae381a500c271107b220c1b647bb8f7620f23d3c3730f4e0db24d4cb4f1686177422a85e3188a36c24ccc5dd252611524bdc32b095e0dfc317863907ae095c967485790ae16e44b4c51316e5215e2898b7c8d5f472403c8133066511ce2f1887a83ef129c1d58ed281a3351c25484ab075604ac23980d0824307dc09093f68a6f1abc87b905b0c0e43b2149c537052614dc79685f510ae2d1419f82f91e2a25ec9b0914502f625a24bdc1a5082e25a684a83d9097a421242bcb39150a18545604293867e19741498f2d0bea0cfc796896926c245141ec86570c620cb419793ff094e215a4b4cf2d067e105c1ec86570c620cb41978233094e215c8a0922885270aac796833f12d24d841b6914501fa0bc41ec81eb050e06d4149496985563cb419f91b305f2105c1ec82928ab318ec2ab8559119330341974293852604f477b8f0b07922322149ca6915520a4c4e448c9a3da280243cca810b5629fa42bc5e31aed207609e8a9c8bf311fc5b142c38a260b0a20bc0d9176106960e28bcb0349008e20b85f9067a008c40e84cd17162abc17c813d10ad2076011881d067a21e242bc9ab15de25a45bd81671d8a397c72a81df06dd207619e802313562abc17c813d09b62e2c0e8850d10ad008e011833f10e2137c40e82f90bea3c3c84985e5154d22b6187918a8bf3105c2fc8e21098e33ea2fcc4170bf20cf45a68b9f115a2e4c55782f91af922b66c48cad0cca175c60b8b6090f32abc17c93668bf30cfc29b85f9171226a40e882f9155a143409e88579d9a05ec788481d867e0be49b38aac8bf30cfc2fc88710bea2d1417c8c1d150517e619f86570c620cb443885f89003382442b45f9867e0be429b85f906e60dbc13184271002035c40e83d91c1117e60e4817b228a17e465483d917f612f464e481d90f2121440e837305b2328c8cf481d8392207243ccb7f13322a6456f8643111636e45b4481d890a328c46445f98f8e44344648fb3170914de19f881c882f2c9420b8537099a2c4a29bc537082e131c9ad8a75022a0d042fa8b1f1e2914de9be84178a6e105c4bd81ed09be0d047d244178a6e13849ad8b23115a2bb49ac86db18ca202c2fc8341082d14de29b84dd14ea045443c45378a6e200458b453795fa2c8c58984850c862c4c4bd85369bf30ecc6fc4ed5908a104467491829d77125c75d83850a053ad68a48eb52285060e48581830d2d395661a8e54906b4ed43dc83bd1069265e2498996845333cc628822906b13b4e239832e9d77125c9d48d489cef0eb44324e53825e04a44614e0b823a382a70dc2770bce4c7a675cce903d122ce36d87fa847b3d0c5ea86bb1e4206d475d8dad02a63f1211dd30d116507fe11d81ff047907c66e081f0847f08d411f4cd782862f54089817096230ee49f145559c0a1fac2aa940a920b24140e78e1b16210e361eb838d095111ce31e8472932b1ea473b448d81e212324bcc0ef13290bbe0778978847f0bbc3d4823e99831ea47294a55837a46fa164c2c919d51cde0188a548e3b126438e449589461cda083c10709290d8e32283628053013c0144009835600224cbc64523292656230899692f306ac91e490592f207644ca4857a0f2420c1ef908c8b5304c42d487a9067a24146608cd685f31aec0a18317065d0bbe3d488568137176c04d82f8856b0e5431785a485670ad415982ef05153a7e31e83271d3d1cce67c843101ae063c3994ec7a03a169a6f8c3af1122136c22984971be12416482871d02593b0662888908b2745140f580f90b2609c275fc8c704293af69d9826a9d6b0ebc2714eb1844a08cc1958d609d5318f474fc71d08e520be606882f066511ce18a8c0d08e62192748c2df06bd386609e90169a8f0cf431e849b1a4f12640684ccf89b60ebc460841108322d7c5f9845498a30ed41d38c0d0fda1a02357cd47199d127669386af1cde0c541da8c50874b155c1e683a5093a43aa6e9c0c31ba508fe09886af095e08fc70c4e8d838a109a66bc33d03ca469466b812d05ee0c0401880210bba029c332919b033d0ea631d8315062e0ea498745998766)) (q (ReplayFast.packedGroup 6 0x18f43cf826b10d60c2461a80d9071e148c56f40a58666016c253832d062a029405f80c5181a104c13783cd04a5029619984a700b6136c0868353065a0c5473780a5082609bc13982f304a60f342d2882e814b04341378273058e0c2202dc2a7014a016c116854284a304f4558422d814a1abc063810d26ee48d412a80c501f608b4279822f0c7a18c43d2422d814a1abc15384dd018e04349bb923504aa031405f80fb00b60944196832f044a08d460684a31b8e08b430d92a50b2221b2128c0a50d5e0a9c26e80c7021a4ddc91a825501f6016c31e831704a246c4601853f1b8e4d5c9378e4d10d9094605286af021a4ddc05f807310ca0a9c26e825106660dfc9da82590f3e001c8364251814a1abc0869377246a02fc0398865054e137402d84a7065208b49608caf18720342116c0c3018e08b49bb8255255d08b61728dca814b029408680c9017e07a441f855881a30c3c83740a5821a0294279822f0fd218f409980d1149212a437a86590f0a371a068c0a50fd2047427983170c6e18f408682a709ba129c0688c65068e14e427f91150b8a32bc17f843b0d862622068c10d0cda1fa2052c0a5117e0294086812b01a212a4116865d06a6371c2689068845b206c64f40d18c7a349a052c10d06a60294197831702861ce2052c2a709ba04341a9812b0946129c35d883f18ca1b6c1a38539175e095427f8287014a211c11a92c1225e0cb42d48268814b32bc6e38251140a08b422a80d1014920fe086866d86a61aec11042a7821a0a9c05f866d0d5e169690b89a88ab3485c7b442a7854e13cc31b822f0c7a18c446c84f3021a0c5c55342a7821a0a9c32e8353107d0a9e153890f065d0a9e4cc822504662324018810d054e2fcc5eb814111f50a9e4cc8329044a08cc4648031021a0d4c1538aa90d5e098c12c80c70c3609548da855914d21692554c031021a2a9e0a188fa93330cb4487c6310cae138a361cacd15162d4c3618b028cb7177466e42a7821a266410b8225046a08cc3f688c9121e01ac32d865d054d196e1a9865a921f243c35780c31caa26641128233119230e412c92350fda08d4086835315520cbc63b86ab071e2a9a153ccaf1b8e001c84690fb054d2aa60618c39018e0ca45548a690d560e3c56fc353154d2aa6018835304aa0e4c6ff8cf90a462a9e836816720d529a632384e2921f26640868225046623ec48788c88cb7196c41f4a498c7a206c2544999865a26643578c39018630d4086835301f618f4355838f14032fc4161906a935307b411049998666265608686bb11f707b41a9822091b31abc91a80fb018a1e92441c643241d2086410814290db41b483183e920cd21ae06a80c3061120fe325906890473e547d886071f51204e7ca86091f51202640984cd17191f2e8af87d911521ede8bb87a78a1a2e2a19ec5e317290a9e5cf9315172d01ee172807b0069059e15382c2821b04340b3822510d6008c6288d471121059e086802316b218f418a88091d81034609e80d0821b0cf40b3810d045e008c197834f0c7a1a6672884ae8c9b32bc5b6441586220ea613b85e70b950e3e97884fe82cf008c4ca833d0f4e059c4ca802282cf04344358167044a0cf411988c8854f143416885ab1bad059e08682a704c621ac19480231a8e0e9c0b3861f016f02dc20a4167821a008c26f886b1a8e0e9c1948263054e104c05bc3cd189a0e3c32480b70c7d043619e832d062a043418193ef02ce09aa086c023132a0cf408687a685f3003c2c9864d0f6e443458e850d258e27a2178c5f505e1043619e886b00460cb4728863d021a12a2178d0f7190e0c3a086c023067a0cb4318865710d60bc417c83331ca218dc31d8315021a1a6403b83a90c7a00941ca841b0bea32bc18787cb0a162e0c8db8b90902726b45588af1171a364c5be4699879a2e12178c33d04e60cf41788699065a0c5418b886b004620bc7288e2c8f97307455747a591f60ab239cc86d1e0d1bc64fe85b9141119de6a28ae484ab197c331816924562aa205bc1690f9619dc12a80b68ddb021404584548dcf268c5b98ae5179e2a920fbc1f7155d1a66196826f0b530c54129440389ce368a1fecfbf07d63ef21fccc0707cb054c734433f954e1a6420183f907fa3632128c33f04a20f941fb90a0867f426c6bc83eb21310a4e1498d2280b74ffc59c4023804616a419f805b1ab916a62d486e68d473cec3518d1e8dcf36cc01146ad81b20a1c10a4699963e1a641fa83f71b591a666d283fb21d917fe5a78b2b09062cea2d4c0230b52138a011c33d00450d6e41f8d22855704f437542939e7a0fdc79542519af60f7c6bf402380461abc18080f906e5016e32b865d0c62129c19740238556016c1968333069e18dc18a81330cca232401183ab1036204c2ee422d88aa0a4a0fbcb9513562bbc5e58b7a8047008c02d832d0c7a12a426e86370cca0ccc099863b055609cc181857711ae003202dc05b060609c49f7822502cf38cc44140d18de2262456689e716a609dc0b38ec2814b10ec5b0405b8556094402d834f045a0aac1a7802304a2016c0fb82250d32034446480a50bba0e1433286ed02d2122c33b83690e7107de253832f069e18dc43281f711b21992128c2ab04a212a41a78d4684a30aac0118d590bfe04cc26e8235044a09440038a010dce1994356899884a3) (ReplayFast.packedGroup 6 0x34666180d082373a2c3f783ab017a05c45ea811b093e088c0688c2d0b4d088e0e3857d0b2220ac502851f22e609a41118b9285e3071c1988ea9255d0b560988162853f07c40b142238cee1bc442b82772069058e086805b068232bc1fc80a5044608bc0b1829f06b20cc4318863b099648049778c391bc50a7e117810d0266129c3c28383077e026c05b4163844608bc3dc805b064e1aec6578341021a0cfc3dd84c709460f04502835319f205a42c8859504da0b640b1869f05aa171c0fb416385b21eec50283c1067e131c14f845902c60b565c9885705aa16e49348b2685ab2dcc5da8b5a82c70cfc263829304a204f453b837d12da073c0b14223814a32bc02d8341021a0fe411183d506a6071c17884f304c2095c74584cb05aa169c19e93d7187203040f4851e89e7088c02d80a5021a0d0465783f907aa0d4c0e382f109960b545c986770de209dc27982cd206610046ad44f384da169c61c8de32445132e4158c6d188d0f5602d8341021a0cac19381330256129c252878507060d4c06581c7118e30342ca86ad07a5088e086805b068232bc1fc80a50f760f541bf822307a50f56086805b068232bc1fc87bb140a0d4c0b4897b067e0c9c09984a307a90fe65a7898316022d342f1885487ab165413688d70cc90d56127826c84f31bac0a48278867b308c378835307aa2e5c3738b1b05be322a068c2d510ae0342178c4ab0f0a18bc31e83550dc9088e23c8c6c82f30cf45cb40a580b60d0405284e3000e192c17840a580b60294132825f02f232c40f887a90f3e013c37a4179821a016c1a080a504ca05e419884e3044505e60f68dc706a6012c03c80c302f21b5c271864b0d5635241fc8f9304a50fe61a984cb216905e608580c302f2337427186ab109231242258cc2814b016c1a084f3014909a62e3826886b70fe41ad8d06899716f42dd84cb1701147e1f28b930cee1bc413b8e991f22051c77c43e59b0a0f947d740a580b60d04271810d00b607b41a080a5021a0d4c02d8341038e445428f80cb1d6102960528bc50e6a39e46e3864b0f0a0e0c0a18c0d1a09029619f8caf1686190c6578983160202948b0451f86a607b40658e9f0662192c35d8d9e89e7138c6d944d788da2c9a1f0d25b206d0cbe0da891e84e717d4657835304e503361de8e76819732bc06580cd065d09a6134851e87ab190c2dd8d450b722ac45e78b7c86fb259454583d514dd04b6572827713f9034685790a507d242da02dc10d01a20d4c096805b1806071c13186e880b7016c660805b025a08d41178821021a0d4c0988d5d06fa284439c412da716016a068c0d107c216fa068c12d0bea0434657835301a10aae53b82ab13b504b602d812d265d0fb656592ae866730e4179412d9062016c0868333025a0e5606680cb195e17ec1a3433387c20dfc1f083330f3e09641ca43e18262016a197c5fb065d0e56086831702860d4c39c437581b245921a3c02d011602241a985c712910cbe0448353129220b444f88f512990cb68f484248653160c2c0900a85f716ac26b42f99c8242c4220909e856b155c15a42f385960c22172c2f307da0b9486683e721850bce69b881f21920fa485f42e587e60f8486d42d59b0a42c41f590a6858f50141574273800e2f22137c2730d6209ba153ccaf061e19a20f7d0fb0bfd03260f787fc816f33ac2a1407b83da01ea052c1d1039e2c5203dc643120a30da02dc05b014a0894119807b045a492c06680c909b622fc117810d016e01dc0f493c4845b1fb476040b7a2620ca426d80b7017e0324016921703d224ea03dc05b014a01ec0868225046608b419782c7005a0a9a163c7ed05a90a9e1a9906c84d340dc82a82911c8108b631e8329095502de60687ed00d60e9c88480b680f7016c086807b065e08b42078d58845b18f4116869880f70294086805b09be131c03d823509462654131861b0bbe04ac1a9826924de106c65782c684d30d4c28d8caf16da41aa03dc10d014a08cc112835300f609a43f6407b821a0d4c02d80a5046a07b403d82a7065e089413482d5981a0e9c25442a7842e0ca41a98b89072e3944016913d0fe901ee0528233046a08bc112805b021a131c26f82a7065e129c16a8bf304c60cbc095835305ca01ec22a851b195e07dc20d859316da1e744299053052238fa172c65b0a360d4c65785dd16da32ec33242d5854e265419742a780b604341538e51081e08b2153c0a5065235c2052c05b065a0294086835326f23944134c02d20d9094e28d8b6d103a3c72116c3530b490296196863b0666016c26d84df094e1aec98780a5045a0bec45582cd04d508b608681ed098e0d4c31b9115044241b461d840d045a0b3412e82ac845b32bc3cf85f504d10296086833300b6136c26f84a7098e0d4c19683150c7618f40528bf3081a08b49a082a704ba186c2ef82d504a617c4657906d005a30341ca841b05fe0b1e16386430a161f1c5778dbb155d0b1e0f68905170630dc73642a7865a18dc086879f04d6184c1a98caf20da09a65bf82690a1a2e1a134cb87134e1f9c590422d80b60294206807717e60ccc08684db094e137c263832d062a18ec31e8e6f045a1f0c12e8269186a0e3c15385df06ea0e5417c802d105d0a9e28d8353140109a618a863b0c62035406b92ef04a508b6196805b09b60434052840d00ee))) (q (q (ReplayFast.packedGroup 6 0x46665789db16422c9453b84151571021611a823b261a39ec04283e1105903460ec81cf133901ee0868353004e016c03d85d5024d01ee02d8341195e046c0868353004e04640c081270ba601ec545887d14d6220455289cb155e190c8b081cb03ae09dc321912b0cc2250c8fd885305b61c642f48313083e1d149dd407b804e016c1a08caf02361804095807b0c8645840e581d70c860c44895915f0cc2462c8bb82bd0e0e1c6423893eb12fe4404040823901a2468203dcb9513fa0704389870900f504ae013805b021a0d4c09385d3068232bc572880315b2190c991918b22ee1c1c2ef938d0a0e04f419d8e30824f19940e382670c39046608d805b068232bc08c8aa5109a25b208cc11b00b60d04657810d024e1f344d589570232268a093cae50c8605c208dc02719fe043402d8341195e29dc55c8cc5024d04663218dde81a3151c321915f0cc2462c383871f0e324fac65c85831105033623e853a816f136c05b40cb8ba63a02047c50d04f5009e02d8341021a009c11a8caf011e2e7c5938ab115e2032c18786690fb21f8438887250382224c50440cb95e22ac46fa8a09013733140e0408f821a32bc013805b06820d4c047809b0bea0c3c2cc90ba819308d438d85d903fe23849f2822b076e18e431682b314ea0b1a052d2671f65026e01382350fe6023e013823f004e04341a9823500b60d0465780c90bea0c3c047809b1f661f8439280a50b6642ea047ccaf16022c842d9808e8193009c11a805b068204342a892c11bea032c06683ad1c2620d204dccaf054e499404d40a59c4e260a04dce27134d023e43d84810aaa2c0a013c10d00b60d040138067995e17d41878353011d009e086805b0682026c0338395004e08bc24e407b95ca24d45524067821a016c65783530136019c1a0810d0c7a0c9c34080c90d31019e02d8341195e009c117809b066201ec052811901a2046c1d380670e6604ac0fb4067845e019c894412b84ea0b347da89428237136c20840d1995e2b945528db901a1046604d8027045e0cc403d80a50232016c1a08e6f021a32bc1a983c1079a0f3c5a4873303ee034432181710236129420585910b2a0d1c1368035118e0b6410a8275128604ac2f1901b156104ae4be888b161d046e05284db045e12a408d80670831046e31c862f059a2102068ccaf02f2046a052c5db1be101ee086805b068232bc1a98027045e026c03d80d1025602943998033074e04cc033841282670b3476340a5995e0292095cba1222a146c5b68cba81a332bc1a9807b07820f345a491150e660292033c2671855009e086809b00b6019c1328353038e034401381f0824f32bc5928a7713b6070455c40d1821a016c1a08caf00ce095c130832b04e6190c04d80d102c623fa068c10d00b60d0404d8caf04e6019c112823301960cac3219149045a02963e5880880cf043402d83410136032c05280d1049e097c03382690661019e1a981c70196019c1e683ec81a3043402d83410266131c0528caf019609cc04d80d1066204ac08e812704da01bc207840d0b4e177c1008669042a088c033841b0569088e3ec87db0f1e1ad49b7937302b904ce6d980a482570cc409393b30666085472585a6814b043402d8341195e032c1a982730c86026c05284c70256093c12d825f0f86136c0f6813304a23ad48a180c11cb20f941558223118a4582128cb6d0b26146c81a9053051e3f920b1c4db0812450c5b6851b23160b9c4044133981a129c716412b814a043402d8341013604ac099810d04da0ccc2d384091f76058a095c0a5021a016c1a0809b025604ce20685a70bbe3764139412b821a016c1a080cb01a209b49d983330b4e0f3409581331d7e3032052c10d00b60d04065809b014a18f41938e51095903460868c770f3e30e41e682f310ca01d413640a5821a016c1a080cb01360cc4068824f04be02946348c0c81a30cc40868caf00b60d04065835304e6190c04d829f00ea099c09588c70d760944068822d199e00cc10a8733050e035406c86db2789034647f86bb06a6102c42480d084a342d478d90511b52094214fc331021a016c1a080cb013609b49d9812b0266231c10a8035014a38b2139ccaf02f22e5c4fe8b1b267619a2129c25302b2053c68a42539a72054476742239026094c11142699ca207c2129c8130c1233f2111ce651afd05c64b9846d1571058e2d085a70c5e1024257409d9b0a02747d7411ba316190c3108b7311962a92068c1ed04a6146c29540a5874e303204ec14d1e3d026e02d8341021a09cc052805b013a48d4132825f013604c40d1833103c618c431d807900424b3a04dc10d00b60d0404e826504be32bc04d835307f248d4198831718ee4f5c61c8c3503d2050473a8c231d5e3c7c0a38fae8137043402d8341014a0274133826504be32bc1fc9235009648641938079018a031c9bb8c3904aa034404d8543094e046c6118163172e2c6c0e7882282c7190c2dc84d682370be485890552176181c5b140d18b4e32bc2be82870dca0f4c502862f006249bc19e8268813b016c1a0810d02c60a7c08d822f05aa1fbc19883531b8e18c431d8315062e32bc5e1809d0dea22bc90092ef08fa034204ec021013a1a9c967411b853e058c02d8341021a0b543f78dc11b6632bc1a98dc7038e0bc4112823304c2095c192811b255d) (ReplayFast.packedGroup 6 0x35347c781531136486c749461381763fea117c3f320020374243843d1c1e03dc3098ff680bf4004802846307e608bc70780f301ee03d47fb86131a9a017c800846301ba1d4c3eb889b197e3d7a311c3f30c264002117d001200a118c1f980dd018e01f41178ee900c206c43a08753090e11047fd84b50a1f311c801422fa002401423183f301ba031c06280bf045e3e3c07c850f1a9a3fdc01c80710d361d6c309c90d200d0a566a680392002118c1f993f4845f01f4800900508c60fcc06286130012017c0008d4d01f63fdc3118fff045e0a3414a82911f9631cc7f7462380be353403b8a048c270fcc80080dd018e1d4c2438441087a3fec7ff8c47140a400c20581591a990fce80080c707ba184c80183f307ce3fec5e68ffc8c433a4c3018ffe8c2740040638613200e0fd46238ffa8c2740047fe83e9200d181e7af8cbf1dd1180e0c081851ebe042c6cb45ff98ea3fba2fcc89b02a6489474945e98d0a3a4a2e3cf8f1a9a170644d85bf82a61b5c74945bb8142176c74045b18142501a2d4c5f5212d088e796859b27da17d411141a1834209d463e43d18fb2072417942b187a2251415841638a9a058a2d2c3b925211656638918680172bac0058b21004e29642ca864505871f1c8b08661173207241614595934e009c52c858d861a4a822bac0a10aea1c7c37d87110d2e33d4485457586c20d7c0e482d91b7a0f440b0924e85871c0c161445988b21982005c02714b215d400585948aeb19142ba400b8aea002c49f858d0bb216941bfc37f0609169632288ac8b33124c527400b9722002c32188ac8017163417e85d50ce616645e8866502d2105c9d5800a8b33248c2c64595934e2aac37e91591bdd164e38487b086770cec2bb458d94062e6c57585750c8a377c55545838a121ecc489876d0392470a2bac02714b1156691b8c408667133419945578bc64b1a1dbc3b71141155626891708a8314347cf4531804e0172237c4f90cdd10be0c3803f020601fc032846f057a11ac90386bf242605ac04a84e5087210ba149c13d0525050e1ee839526e20f5c01881430d450a4e1ee8531072a4dc41eb803102860a4a298cf33028a1aec7908fbd1d6e054c6ce452b8bce4b5a18bc317145e16ac51643178b7216cc5264279862e294a086c2790007000c086451f803e32da288c78b09e732bc2e043fd87fa13cc1f883e91a7d13ce7dc84011a7913ae301848881cf039c0758ed689af32bc55844d389ca146a265c0071d5913267ee904b052a38e20e0c1c119bd12ce107869683a7074c37044ad827a1ec47aa87090a0e1c846af853c83832a140e08b410c8638745988db91581127e2498513183107060e08a85004e28cc09e90ff0d1e1f845a3866883832a140138a330c8e154424f92c127c237ec12189e116960c2c09e83390e0e1c440e08ac0893f009c5198a85042e2efa24ec8cd0df1126e13b87470d2d125632186451459028e317914d03da126c24b80a288b31c94381871903050ff61fe8d42858302041608cec88a723cc25744199ada35cc2738d28868b009c1a24241840a009c1204315862a30821fcd2790c664f9217dc5e105f50f5610e83d487db0d4c0b443e5843a30121f0ca1b07a50826322820887ab009c50943cf89b607d21e6c3df0f350efe07891a113b20a3421c804884a7094c6cf43b7896622921c7c38f0dc90eae5f5854107b10ea67448d3f02923b5a1cac3d907ae031c4a8433186620f5a1c9ce8b1d7900663f68019081e12aa1c7c4790a7d0e0e5fe8fbf1f92181c7cc437f876608ac2b9437d972a062c7314359989a4dc4229434789924ef21a0d17913590cf628685310ea2308219dcddb04550cce8fa91fc8007000c2ba82951d290cc61e5837e8657048c4ab432793f207444ab4325825e0ed42574119825e04620e1ccbf03860c4a18cc64325650c5e52f85ab14b10c56908856683df07bc5c685f9169d0c4e24b838e8113022461942f98e1a312c0fa42f38df61c4416142f18142176c88a81e517ce116a16ad19906dd0b3622a8199095d0b2e2148454858f18ac33242c38d2e4bfc4854111a43604440ce42b5a14e162c80942b389261632155c3af108a136c4488cf30a860e445d78454854f1c9c5d6423589b608d202bc057178204d211dc51304750a7e5d18334852f20a46b4406b893201aa147cd4b22f909ce013831884db04a424a410780c2041a134c2cb1a25081e013820684af103c508425181de1442034c05100d100a61d38028847f079c33f423b892613aa054ce590d3a4fa405491431c1908e6419925e846b212476a42338c460e4a117c0e51a5508b60f28742845718e472984ae844b37ec96041c383863522111c2f7001507fe16885e5058507de26692b883e3134c87c41d781ae10c20c5cb5b16e6107c5ca41798c7623ba0b8c605052d058e2f0923882674dec493412d876637b2095c643174d049e0968b94823739947e34119876a450a01dccfd1cfa34d40a48eca806f00ec01b410d8aea3a3a064c7830f8d02162f2930680f72a8c2d88a9e80b7073c0c5402780b601ec11a80271f9e18cc3b580c91c3d016e086805b0682009c03d8235195e3f3c31d85450ba24a0c3b583530512021408c811b024e25b45578aab039e2fb2093c12706221f344d583a9134d049e4e587cd12ad046e4b9938d10a9)) (q (ReplayFast.packedGroup 6 0xf7c01380ef00be3d7c00b8e0f030a010200bc03f1dd2051c74980051a9a012c000814f200600e47fd9001004a3ff41bb83df004e03bc02f8f5f020a01fc23081a900c2005c04a803f1dd2051c74980051a9a012c000814f200600e47fd9001004a3ff41bb83df004e03bc02f8f5f020a01fc803806118ba098c7e580470da21ca433881fb03fa12ec3ea4017a00e000421c80a7002e401c7fb826b0c120efc1508cf6802f098c8ef8fcb1fde011c2b281f9002d025603f90071fee09ac30483bf05723fe47f7820505420a0a02fc10b026a06040cb8e0f008311043c8403f991e3fe201cc40f009e309c131936c80131a6c5ce400580de07240a98e930d76226a000c0c3000a000470780f30b8d000607d9005000a3e3c800852d08c60fcc06e807d00be121c3aa87530eb2484c366803f05de02540008041007200247e58d4d04c63fdc16d8098807f00fc74980051f1e03fc0618181030a03da01fd00101f640140028f8f0a5a118c1f980dd007e06240808ffb01be4cfc04a40df81fe40040638439087a464c7ff400581be3a4c07c8d4d000a05240898ee881bf03fc07d90050bde3d7c0d780050186031406387fb1c1e01f407c8d4d007203f47fb900101f6401423183f301be0ae47fc82cf1fdd03fe07d80050c7a139427f800501fe060408b80c302ed03fe00283f301fe383c09c8f8f01f235340ab81131dd206c43658f5f02fe3fe20d8c6370d7905fe07c8d4d000a33540c981491d25044e089813e82af03ec80281af036104e607f8e0f200203ec8028463000a0fcc06e852d1ff22f1c77481011ff603ec80280c7097a12d42878ffc8203110499f874a81f7055c08081391f1e001406180f31c1e03ec0c28c351ebd04060ab818101f704047fd83f3200203ec0798ff71c1e11043a586a50eb6059480487311ff104060bf9003000a3fe45e381011dd105fe09c8f8f000a18ec31880c318be053c2e78ee882af196c09cc0050c7618c406380c318be03e46a685cf084a1482080c08d01f204047c7408d9a9a05240464101828e02362538e9280bf017c800843904e100160468d4d000a400c29081571d26030c36b408d800a400c02f83f32002037406180f301f2383c7c7852f011a3fec2208101030206240c28e931ebe180c3148fff09ca117c15386e2820303cc7079001011a3fec2208005200603e47c7852f01f63fdc1f980dd0e961a943ad822f091d02360468d411ff902360798e0f00fa03e47c780fb1fee0014801805f200203740468ffb027210e421e8fff070a4c2c23784e51ebe06140d3817f02d60404082921f1dd105fe23080650a5e1b0435f817f0eb611ac364885f05ba076a09cd00101f23e3c0798e0f000a400c06189790eaa484c3428e93096e1b5c77440f78c523d7a046c0f91f1e03cc70783f32002110402189790eae1cb446a400580be400406e808d1ffa03fc70780f701f603e47fb8f8f000a3fec2208043200e18241e687550866484c3698138800b03dc07c8f8f01f63fdc07f8e0f200202347fe805f01ba031c0028439087a3ffc1c2846f1ebe129c0d38e93085e1234804400581ee03fc707808d1ffa017c07c8f8f200211841f980dd01861aac9ab852709ca121c3aa8c570866484c09c84670d0a00147ff8e9309f2180c9128f5f19c605aa07bc0ff1c1e40040468ffd08c2017c06380c5017e353407b8f8f10163fdc0dd843900be03fc707900104e310f47ff8441130a3fea07bc1c901ed04e606e80c30d0a0254233862081ff017c07980f501ef3e3c2fc8d4c811b023407b8e0e811b031c02f900710563fec1f9900101ba11040468ff701fa03ec6a680ff04a2402409c8c4d1ffe217430085fc84a3119427541399ff64004220805f07e6037462f859107223ffc22f84870a4e1aaa07fcf8f0eaa484c31685e8811b017c4158ffb200211040468c5f018e401c1f982d90c1209442068d4d01fe06ec29c9133027211947ff9009189a13d42c8425197d61b940e085970c3506ee1f9900101ba401c5ce860917f1017e02f9001200a14b47c780f901fa09c202fd00500be3ff407b8e0f03763e3c07c8251052a3ffa128c0f91a9a00e4800846307e6209480080c70872110496e8ffa837701f4032900107e606ec128838b1a9a03ec1178ff683770a0480084630716353407d8ff705723fbc31187550866484c2df8fff06f610f42348423097a3d7c27281bb1dd116fe800848d0fee25147e5448d887211047fd838519b50e2e03781c901861702140d00905023fdc07e8f8f01f6353406184bd0b7e3ba2140c07d00ca400423183f301ba0af424687530e821f5c0d8c1b10c0d08be304900681ef03dc0798270806f353401b8fca80bf4004802846300be08bc7ff838b0cb2383c07980f71a9a3fdc15e862320121d5c66d8281089a184a32cd0052002118c32c86a50eb6188c7fb80fd01f6196e7c7865b1a991966802805f045e3ffc1c580bf0cb2353407d80f91fee3e3c15e82b920123fbc66d843916be1fdc3428fcb1d2649c41028e248cb3400423186591fee03f47c7865b8c5a054c749465987e6188c3ab863785022e72316c06f018618da117d00108c608bc3ab8755050210cc909862c8c6f1b5c44d462d87e640047fc862d1c1e18dc7fd8b9d1a82353231bc6e30e961394273818114aa3d7a316c0f301ea) (q (ReplayFast.packedGroup 6 0xcd41219226845f277459f80370e55089653f8225045e36e455e422f8a262cba112c22515f2008c24a9176844b089459a8027092a2732112ccaf168629fc0e08027145a1b3c59e8fb307121f643ed86fb0e1237540a390fe841f009c5164205861619a43358bbf066a11c40d5928a838701740928a4b0386291c321935283fb24f47a940938c86024a092ccff0249070e1fc8124834b151c2f287d90fb61f743bd877d0d16159c86083df0c15057617d87ac82b7191c6fd8576824b017400089b50136283a089c5d106fd03ee3e392d30f1a141c6df85c8812704ec8c54025843a09dc10791dc800300040128adb195e0a3c5714025995e2b8c0e180248003024c07d80271432044c5708abb14ca4e0c09286471e5a37d49628ab7139e2b1c16f8481000204f40ad8f0304c2096c11241258226049407dc0fb022504960928ae082272b6c55d811315c6057401241139576133c56d402595ba009426f8abb0b5e2b7453281131575009653280271432187c01285ab15c21954315813d034a1f42012c353156e28649c18025216907ee2b38779221a3eca049ccaf15c50006000809283872d7455d815d82ba29942dc8ae1004e3cb450c813d2706056c53283530fa22ffc0d2c21d078e273a0adc15b14c905767968a6506a6009c09e8a191e3e4e0c0adc1c311962b3a092ca65051e2aec56e83c90b660a4a07dcabb09a217449e68a6510ee2b741e480271432049437c8e9b01f5049653287050eba3862049ca65027a024c72d8f0681271974532813d098e137c55d809312e237bc091815b0e0207f40e4868d0d76129c0ae8e0307ee419a049c093159e144c0578f108127070c7834001a706299409e888d191e1ec438386fb1bde25c40d28f11231e105c1a98513159e125c6a493a503f6239406d842705aa397477b82d31e0206540928001012637720feca65027a397472d8cbf1d5635242898ace83f705cc0c982d483d7125c281844b1d7507a60f48981133d07a62d785b3134106ee0ca88b2836b274437581b1827a29aa0d7c9bd13da27420d0ccaf001506462f185408313085c10e871b16e5061e8aa8a12830b32341b18c3e82ff0d8c0c84177948a264c6f78a9681bf037c4e54165a62245520afd1ff0ee5055e32287b28277178c02e41399a7a045e0a38d1882270f241494105995e01744f68aee8203009c51a40ff8ba2187407d826104c6170c42340fd8aa615e207dc5d1233903de37982e881d713444c140e5a5ca2a9206fc3d5154903766fe91768177176c2d840b98d764c4c25740af8d764c4c66b4099836e2a643df88a2812f13342868532812b4ab41dc87eb045502366ab868080bf01440858197026901362a88573188e24e2023c3c91305010e31c856f095d010605081a109dd00fe52b8278807304f45d190fe806f153420a40258c8a2cca00ec2770622172a00dc47b0821005e6e7851a802b139420e400986f249f434a400180024002002c135021e12a2000c017001200147c78c5f003600fc6a6801d0002005c0028f8f003607a401280af01720d7462f8009007e00547fe828d0cca1f3c1548ff7238200da00dc0151ffa001400d8f8e804b00e400b8009000a3e3c62f81df007e3534012801d975e4814749801d02920504774402598be002400b803f1a9a03ac1ae80151ffa118403287cf0cca3f2c15282a9004900fe61d911517e500e600a8ffd000a3e3c000801703d6006e0da8ee90372210a00bc009000a3e3c0cc8e930036005a012cff7245a3fba00dc009000a3e3c0cc8e93002a3ff401f8ee90296400c00d85391085006e00a8ffd001200147c78199003600fc774819525c6210a00dc009246a0f740028f8f002a006c1b48ff88037401c7c7835d1ffa11840328ff701e2182400d900916fe0bac28886f6803706547af836d101a40140d78094802b00240028f8f003648d42068027200601a4749814b0029006e00480051f1e006c74985c5175e176c62f8664803700147c780179a9a052400ac1451dd1002601f8ee900123fec0028f8f002e400c290814b1a9a3a4c00a9218802f00040048ffb007e3ba401c808c802b102c664400980120fd480340099c1e11040218015002e002400d808b1ffe0de41ce401b9a9a110407280051f1e011c05d86950d36484c3ad85a309120a3430082c91ff1002600a8d4d1c1e1cbc0044017802a35347fb8e0f0c6e110435087570b461fdc0b2828d05223f2c2ff9008802b383c2208043002e006c026804b1f963a4c8038565004a3fdc3fb813b0d4200541cf40258882010c0028f8f008e010422080e5000a3e3c35087570e96121c0c081870a4e0afc7af40179c1e110402180e5200e005c1318fcb0aca0094804825100821d5a012c0051f1e401c016800100f2005c0238e0f04c63f2c0128f5f0aca01bc220804318ba22ec80280410882039435087570e96121c0c3915f0a521acc0af404788ca118c80488bb2009009680385650882010c012874b0d42010639683a2804b00147c781b3004e0e5c0008024802f401c7078ff7002e09aa012c18118c607aa00bc609005a110407280051f1e000400b81650912402422e80b11ff1005e220804301ca1d5c3aa872d2426025c14682911fde09042ae83a2800b00040028d4d007e3ba40a7814720063a4c012803900963ff47fd900106ee) (ReplayFast.packedGroup 6 0x4ec4145816901b20bfa058c4f7190a020c0408bf718fe19ec21b8c828113020c03e808100ee13dc8d68bd318fe447c21b853e80ef009c044406980ee214403440ad9b5609a203dc4f109ed01a6034807f01063374480807b0eda324a03dc07b125e03fc4a58947010602043ca8ce080f7251c63587970e322274030c83700c101de03d8077015a240403f8083004e21646788cd0815b009c056808321fa1da43b08f2d031a4b5404184930a1205942aa8866815b20ec30f807f0102137c45a8889106e2ea43898715042e45643a687930d2e0474056940b11f231ac47840ad810601f4468847f088a02b41cb9124811302b4332407b80ee2474476886f0c3e131c03f84ec80ef3374034c02701590186013885880070c0c30d8003060617cc1b991e106d9000e73580030606333430d836d1aa601dc030400380d2068458992350b36012c034830306ba46c41358003011232bc03d8c25024e16bc5618277169902268248e37205a1fe407186ef24263f6c65789fd0fee09244de89e302460e6c75684a720f101a6438892906060b8c8e2837306da018620b80b080971f0c1c9403f89ba04540a18f2e805f174c30c402b97b2070a014ca7703b22a7200fc11b0751006e1a98f9c80332e0c7218b72801f0c740e140038c3e097c001800f04ba0dcc07c836d05a606dc00c825904ba186c127859b0be20a1402480db005a0a9200cc25d0dd2003e00d84b1001e013c00c80f900f2006c0fa401984ba097c1b9400f84b2000c00f8caf04ba006c12780190092000c127801b04be009c30f835d04ba09643e1802b001e00b4014402b97d2199200fc25904ba097c00d8003049e00641b980f90bba4b04027804a8033022401440038036097412f82590c3e0d744ff803f003e00bc126802b00060a3435482ad07320db41b98c3b01e6091c496813f052e1174030801900d1018674e8e971ce6397404082b9035a01848d180f11d4d01a6756909102963c4a015c25f0055000e657806913fe006c12e825f004e096430f835d0006452c0fa9235000e003c265400380d227fc00d825d04be009c12c82430c3e0d740248003001e0064015c02b2319003e0078e37209240b48e689bd0572048c3da402b807e0934015825f199a03e40db841701b5000e00182af054226f2034c03f003e097412f825906e603e4025c12d00f100fe12e825f107900ee19589bc805312c40278d608037097412f83730096047412e825f004e096430f86d901f2486403480290922043c25281351bda12648ae81dd05f600d4127824d0416036c156801b0c360cfc1568dfd0dd6003c01f803b036a002c2648697061a15fc5dc402984b2097412f80272432187c0968dfd00520db40db87bf266614ea014d21904ba097c07c84a904b20bec0ee8029049a036c20b836c867f187c0f88537060f32bc50442fb9212022448c42a5801e0a9217ac1451cb614f2177c4d1099a29f211cc23920990ba63c29371067d0b8e06280c7060e4a9216ec13d079213440a18f2f0d763aca16dc4cd13710b3e90c84ae859316ac2d781c084b7009c13041cd804e070a066c743108a1a0426d80cd092e13a2077c123134501ee4f185af13f9006608e8027007e32bc00c80ef00f5059e1a28f6880f701ec55840ef801616ac0138dfd02ce2e0c26680ee82cf009c00585ab1bfa001c1648681092e1eb43c9837c81df03bc75a932916ad03be5c18c5b16e501ee18591ff0e0e1ec201dc03b0b6e04f42d6403b827a01ea00cc027007e048c08e8155028e054c657800703920b3c00582dd05b6006465f819c8033072400580070032450c204840f1a3a495468c8f6901de11842c08585068a3494686835d04b627fc4ae803b1a1e342c304922d039a2e3200cc007001600b41718075081e103400c816704ba093412f85f71e023c346058609172d0b6e25584b12626347c787825f05b5059e28d81671e62161477842e38a36059c69042dda7e6268a167c2cf19e50b6e68f8eef0816161479742cf89b6045488c8d1e85930f3c00341499da234ec0a48e82857f190c330812b0e061892157ccaf13950aa60138a1e854f0a9c63d409783a2025a153c7df0eea07da152ccaf10590a8618587d31ba906ee0dd819518c9001600284b0852b088c33242919e5a0d4a141c6450fc637dc33082d9042e1c643c382ae82b715440ad42818bc6355213cd1591b3108168af87d90e3e1bf4384912b06c20b8c1024273a2f60f92138c1d9011d08a626d8228837706cc0dd42698cbe1652130ccaf14bd094643189ac8483167413940bf817e0bd2118c6270981058e0578f0681f7191496b4055841e01540e08c4302c5015610780fb00aa29e42d2816280ab083c07d86510c8a10e4541823114f61cdc02a8163937e2a0c3228a61061a47ea07dc65102c62a0c2f1824114f21804322823114f62a0c969850701f6330c2a2854d1c9a15dc5408c1f077a09a462c423198224b6c54086cf14f9058e32289630dfa456410b92ba80ab21a49f282311bea176447088c315022a0c02a922102c5090632286fd22b2353c47e8b10845f1374112c30b0959083e55e820f14fe0034112825115f2491437c91dd042e0904383871117b609d44bb822e8483491437c91dd042e094457c800d061a090411242518c8a198418687250e061a3c99c83608483))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc02c815d01f607320aec645039904fe53e81d914fa009c09f850d05de4d3207dd15f0cc21f64069408180b22cdc5408615157d016602c8cff01f6020454140fb80b233fc0e0803901f64f4410740fb8c860572040c02700ba00e400681c100420a5457e4059810203fc0e0805900fa020402c80ff038215740138201135d020610780fb010226fc109c64322be1f6438385470ae243fc080c4b90cd503ee1078081264608743ec8bbf0cd2179c541408180b2009c32189af26461e8c3ec808103820b240424081807219a42ef92590c2d0166040802300b2003430f84c709ba070c07d80ff03824afc19e87df02021dd40fb809512b103ee00680810c3e008c02c84dd0386083c09a831903810166040800d004604d402c408193a602041078643004e03ec50f4081855203fc02cc1c10bca3a1a02ac5e500b100e601c866300aa0f1c2ec81c1041e009c049405580aa083c3218039004e28544d78027007201746ef8a0a80ab198c42381c1010200e40138a1f142a26bc02e827705be406c5054039807201543318039041e49e4040821313a6191457e830b23f62aca109c6630072083c42381c10403008402a405980d23eca01ccdc900b219141008039137d080610e8645001a1bf41049159023a413409b8a7c81f71bf48ac87c080b3020433183c7038208041138663078e07042f1805901f629f4185866904261f6437d86dd26b9089e0068663078e070404080590bb62bdc5798aff044e0b2457d86470caa131c0c842278102176c5798663078e070402c8af715fe178c322924280b3198c1e381c10bb6020402c8a7916520a045794059801a137402c421391524e1c87f4059801a198c1e381c10aba084c2f185490bb60c6c11d822714f64524624884900b2141c1cb8387062a191c5404227861602042568af5010236e42568ab28427198c1e381c101020806541802115f9020610981c1001a0d0c7968081150617d45a282468103089c300800d01023cb45a34081801a0d0c3008023001a020409f88710bea091a040c237004615741008a0b010209344df8879087d0806100808181020032100c2370c861804126824905920802126cf2d0019092618891fb13bd08de00682371e5a084c12485d7041e0b2455f4249842607040068f2d06862d142fa8081004617742ae813f048f385c60e42438246082211bc201044f0704109c023026a0032100c601001a0d0c7968b470b51040605681c2801b32bc080800d04022c040e08a87004319149aa8020841738141dc8237044e1e646f94201804628d410089830c8a19843818d86840b0c3432287ad22c60a746fb8793023a058410b8693001649ac96085d725ed08065a68023146a00340e08201167647fc3ec92ca84032d340118a351586079400681c1035b0bcc6d8400d860a00320c6c75d0e0a0c2c4cb813d0672162426141778b66437a0b8c0ed01e5056e572821d1439050e131826506e505061b8836f064205b2096c12d11d504fe02a8a0a81a719a4335847106161c94381868f06be0d84821833501da06ac06941358686000a096c3290569049e12f815a81fb0eb407e4117803e0d6c1fe840107d2045c680411ba6ee0952087c5d7277100860108204820f008493f40118042004207ac021020d03ce010867c81c7008452e40d380424a2a059c0210cf102c601091a0805f14fc3f8802e815b28a451c40a793aa07644f440a5804e022632086610e0605da041c13d09ad0206362808101060bdc04491130559022630f80f909be4722041c6570c56318417b81b70f9e46e4135408190e20bdc733400f83864e0c007407f935a178c4d5407b82e2126a020c11d008101de08e820880d30f449ae40619476258404889bc804332bc010807b00ed0086010889d0042018438b876d192a24046dc8880804301a4044802080fb0b7c0524021804202b4041807d01020fb41a980a700fe20148188e3d196a02c444c82df209e0b1406940b181060204423888f109e225203fc02106a6020c65a807f010224ca053c07f110a229c4308c550e321f8463d402180fe008428380a7110a2f8443040a78042141c053800103b209ea053c07f01024e42010c0a7004202041a99034814f02b4053850d1029029e053850d0001029e058818d015a01fc03e8081069a1c5435c87930a1a029c4888c6b053640ec48340b181e615f4626802106a602048178581206d008601080ad00fa46b43e1820118a60a1c05880d502ea13ec1088647028231340c680b301c603d4708858b1c7503d672484bd1bd502ce05691ad01661992010c0ad0042080405680210f8601fc144821314b6063462680f5021e03ce28680f2821f46cc3e1807f021e162c7b0410fa36601fc7c040f59f1a3d942c58f86814f01fc03e8081014d008603f80811eea043c01040a7914e000440a8917069a32946554021810201fc7bb80211222179c7b582910319008603f8081171e02b47b984f70a5a3d3c07a8665089e029c01091e90861043e03f80811eea02b423b85df171e13dc03f80811ee603cc2968f4f01ea19942278eed014d03ce03f808301020004488834d247e1732078c19f1a9206e41894089811202b6056807681c73854727858b1c8d02c66388dab230902b6041807d0102197c27b80b117a602b45ee40b189ee4ebc32f80a10162) (ReplayFast.packedGroup 6 0x1e4538813d00fa0034268802714420c2c08a80850d9e00fc1e48b08810b003c03c8a711c562c1203cc08900fa045405280af00f2008c00680a7151a04f40428481026a2daa042c0850229029e052851b00f201f4006811508fe14341a1908a814b214408a4079822a187c26e807881272004006408586863c3203cc1150112021404a8f2d0686266c0538079222a02940498a9515ae2de45bb803713dd024e03e800d022a2cb432185f50046024c06780e3152227ac5ba8ad3061647ea071c1a51841033e04480af16160b442f093751e2a0874102407980fa022431a8cc70a3617d403c880f03fe27ea053d17f0c56300a052c0a516c9024e0498a0c814b2b4430a8a8e810b2a24562861516a101f608a828f022a02948988115014a138430f800f26b601f453882f5027a029c6748aed010a04ca053c00f16122c342f285ab0bea3d22052c11525aa146c007811501122c14538850d099a04f426f80af1e8101f6007811525aa2c1a007c027022a003c03e8a3f01fe290c05281c3014e003450684dd042502960078a0d0a4e0292053c00f00fa28fc1478114812726cc02e8ddf142d01f6013800f00fa024c52140a5801e28f471584cd04610216616881080fb4cac0078643004e04946e2867480ab191407d400f9c8a003a009c5b30019003e0098115001e01f45478a8d048e0a3c26e800d156a2a4402a85e50b661e84067910d03924f04610407d801e004c08a8085045e2d945b380ff00fa2daa042c013001e02145b280ff16d60b7c8b58b68810b1b3c08a4055848e2a442d98084801f003c08a8013043a137402a811509ba2ad432a8a910c5e151c49884a9023a0e5c98b832280ab0294826400f8026087418d8001001e0c3437c87050f622a32009c271014e131c02a801302ee04540448b6511d22a34185813d0f62137c3e88f550e0e1c2c3478709001a086410f85150a2e1bec39e87e10e423754334887506c20d7c08f80111766054c07180b30786101a053c01304e223a40448a8d061604f43d88f550e0e1a3c38480af0a2e1bec3f087211baa19a41af836101c6055479d408f89aa003202ac01306ba27a4053808e8027089c0bb8013022a33fc270815f26b6342402a415f844a2a5202ac15f011201540b7935c82bf0894531401381120c6c1ae82350bb644542ba82c70c660fb41a9815f08362d7c0e38c9b1fa6097c0094235846a0d7411b83c7182a0fb211bc00d046e2a545448a930b7212042394237845e045211acb6f151e08d42ea828116e108d61418ad082ef0fe40bb822793860c2c4e1811509ba12b20bbc1771c8a27a20bbc55d01121694113830b1c5605da113c645048e2a349968a88841f0d7c2c98720840b04f44e1417793d20fe45b2415f81122b542ba805c822b32bc102811519fe2df208ac20f02be2dcc0138a4502ee158454b830b16f6178c08a800d004e29140af8b730c86458c3ea92d3023a12443408b6c82ef083c0138a4502be2dcc3218177072e158c56c830d0dfa09e43ea417782be05dc5b94115844e057c5b98b7d0b7204545a9839b02ed089e67f8204841f2a5c0138bbf148908160138a4502be4a745b94201843a0afa0c4c397073608d4006415f87f202240138a4513e22b640af8b7d040a2dea0afc9030226022208ac9030112057c5be811502262dca08acad901120804587818913e215d408a420195b22a5c0af8b7d01122dec2a4820113e2388c00e420185fa0ac4640418984022b620afc15f16e60ee4044815f16e6240c115815f25562dca0afc15f0b72009c0068a45041e27c40c48ad916f61dbc6da420f82be16e400685bb0111057e044815f01762dea08ac027148902de240800c814b1be437d910d0e3e19ac6078360811332bc0448115001a083c05284e10a764d5c05b4177a2762dea08ac115195e05dc113812319422b62113c027022a291426c8227220905de08a8993004e13643f2895a822b045411e898f011208dc1ee820f09a20eac1e48249131a03fc0bb89908493045411e898f079216bc1498966847b08dc55a4115847a083c11b811507ba009c3678331253e2a4426883c921be16cc2d78247952a03fc547423d841e0454091823701121b3c58482dd14e108de26e820e822b009c268820f141a04f426e8115046e03fc55a8a3f148216bc7a14237804e290c0138a0d042704f426883dd0caa08f432385b3148103ee10980fa844f19043e4420f8112089c10782a712e9089e1078027044e0a9c4ad4227841e089c4b78cb312cd089e32281d522c108060138cd31489057e0138a450e4627c2044ccaf004e022430f84dd0a36009c107850d02be0804506415f841e143428d815f0246259c100c13d0686385c788415f8a1a4b54006861f098e057c4b3813d1baa1be43ae84c5079208020afc15f03ed083e01381c313161ef454642019e5a263a0e0c6f90df6443438f87490cd1057607681ab016104fe2d985bd001503a61ee84f2810303a42ac82ea80b32bc42f18aee80730d4c1a28c9b078d00360138081001a214401c800d0c8e02048a6800c8073016457d8039001a020402c84dd044a2a0201cca0b0072285418888cb19ba28aa040c00d01023cb409f8af702ba083c28686430402070496985e315f9080632180391ed9057609f8027143e1914536808100723b94935413f84e2)) (q (ReplayFast.packedGroup 6 0x44ac013808100b9019e657806680b332bc02c4079995e01e20adccaf02b50186657806083ff32bc9d1403b995e00ea03fccaf00fd037e65780de836332bc0d840eb995e03aa023ccaf008d07e6657939c83ef32bc9b141ef995e07ba068ccaf01a107d6657825083d732bc6a241e9995e0d420edccaf061d07466578380838f32bc68d41b5995e216a0d7ccaf104d06b665788b0834b32bc55c4199995e2c520c6ccaf164d062e6578a8a830f32bc4f34181995e28ea0bfccaf160505de6578b6282df32bc5aa416d995e26220b5ccaf1339059665789ac82bf32bc4ab414d995e26aa0a1ccaf144d05066578a1c827732bc5094133995e2c92098ccaf173d04966578948823732bc53b4119995e27e208bccaf13b504566578a06821f32bc5c64105995e2a72081ccaf15dd03ee6578acc81ef32bc4e840f1995e2bc2077ccaf14d5039e657889e81cb32bc4be40e3995e25ca070ccaf1379033e6578960819732bc4b640c1995e2bbc6578db9155d02e66578aef004e017405c80c103ca0bcc3ec935f0cd50306657802700ba19143db40b9995e26ac57780270b1a0172059c5af001902be6578aaf0bc62ac2053ccaf1412178c50340a58276098204fd37f001d025e24b800e812b031c08d4085a286003a03ec4530c7d01ee27e800e80eb3524007406780fa021403d8b1b03ca2b9403382f30fb219ac03d8085163601d44b4407b80f6019a044c1cf024605fa03dc07b0a0a003a042c9a3004e294c09180e481070d1c006407b80f6268c0e7806701061a24552408381de01ee03e8ae5004e294c8a3802714a60c346fe818109ca24ac283851700f61bec388831f063a0d241a58103008a07e40b0816b09fe1af424880b30f5e153c5ca407b8a0e01d458d802714a61c7c1b081c9010622dc08e807b2286330c51281a28107141c3064075804e01f41ae80851742020c5c18673099a01d203ecae500fa2e0a042cb1b03ca197c3328a53010a174c5ca8b97035a2b92042ca53154a0c2c0f28dd3010a0c7c08e9143278614640a0918f2415021624e8aa480f7136c03d408395ca020c1ae8aa5004e294c18582f1051a07942938181172e0f1c2ea82fd0ce62f440c582f3192230f438380ed066e0cd40d482bb01ee076a041cb9503ca009c0d68a52810340846fb407d8c2a2a9203dd1490c9e0474529807b0df21a5c572407b8c9e294c4248b990cbe2b94485816103d6199203acb9716b6120c0c88b9480e31c3c4854067804e294a02fd07720e6139c7bc4051822e0032025cd2d09ce362a020c1e9001900f63dd800c8037087413940199742003a00bd1dd0d2e085c0204005934a0012005c8b7000100261a983b6800b32bc01380190036002c2eb8009075e12a40fa80050c723f5a005c0190036319c0058017001e002401e8051098e012c4ce8a9d1bde124c0c686f88097006400d8017001e0024025841b0761006601e8009002e003c9a5841b0031012e0b2836503a225b200cc01906ca012c02f401b802e003c004803d00a237f41d7801b0bb6116c5b68067013e131c17c4051838625843b38a1c8037006c028803b02464a6c4b64051814e082201ec03d0bb60aaa01ec3cf1d02014426d8009004e0be2004cbab012a0ebc00484af092212c42638017001e1934657801909822a943218582803300046db8a9c8013025465783af001204c400b864d1bfa146c08e80b9001e01d4604866480130ebc09880170c9a37f428d811d0172003c1ee8caf003201d47888f290012099477385651e8900260c084391a423ca401e8eb91bce066422780e71e72002403840758362207437e8ca10ec2061a033c6fd22be1d843b987d9010a019c8bc915312d9019e49b8b8a8037294c5528b8311ba268a00bc9250036005c63383af2286230426d84c7092e2e8467c841b195e019c3218075004e4d2403e40798fb21dcc8d381f700fd01d61938e6d13f1019e5cb8b951706025c4d1405f99ce0002025c1d10c2a25b200dc65f222a32bc03d81611182136c49283af228604c400b8c67023a006c3d393a300ce01d42f188bc8037006c1ae83af228604c446084db00f605cc02f82cb0a46064c0b089252496046400b83a5025200d44798c67023a0304025842723a20b5c62782d30b4218c410a814300f2020c0d882e7117a01d203ccd211e8e3d1479480811e09012e00d807b02e60ebc8a1813100be0b2c0c9814080533c747d6814d1b05006e1d791430262230426d807b0326017c0b08925002e319c2be811d01820f741a2807906a6006c025906d044241847838e2f204e15942af8029081a06c40d4906301c20b04082801d035d01ee46084db092e140c04480f080eb272c5578aa500f6284a033c4d70c2a2e3200bc3af2286125c01380a5002e025432488c1004e0ebc8a1811d09b6030424b924b0cbe032c5d088cf0422019c078845502e610a40b68caf001606d46dc80ae802f230426d83af0c92009c8a180170cbe033c2ad80750825033e1d788c109b6192408780272286197c028805f0ab60c4c4708bd6815f037c5588aa511b6284a053d2e501bd029602f85030113113c66e408586822e3203ec05d14a64e744294017892e31346618479002d01ee2a486970dfe1ae4186821d00f6184203cca5313fa2e5c5c18b1b05be07645f78ae4807f49d4103400f801e) (q (ReplayFast.packedGroup 6 0x2a605f80a880e701cc41c40db90a2009c067800301b502fe0138851047a000c0648851004e1ffc11e407390a2009c039823d10a201cc0ce859b017d01ce0df8851000601cc07f806701520204088821d250204fc0c4818a827f000c97280a882232144054800325ca0aba054c851004e04ec04080e101360502039c851004e079c09d81bf00e602a40f291e502220294688822d005e3cfa054c851004e079c0da81df037e05b40548df9005e04fa0b6c02710a2079c283816c83cf141c8a341df90a20376013850701b906fe8a58851037e009c09d8003008d06fe01388510552067600192e482db029496940dba5ca032a064c205063d02fe32285070f8e4434057866680e7009c428830305ee000c11a8047840a458a01bcead006e3a8c9b88ea505363a9a01bc2891d4d00be13080b70301009623a82628007000c0f2853f008e047400181e5033a237c9e1859b054612bc18191e5017e00bc9054003808e000c0238303006e009430d4047819214fc42880c9004e047406d804700e607a40df84af012e077c0b680b70a26422a0efc11d037e12bc31a86df10a2047406d804700e6009c0df84af0c6a445401d81e90c7208dc0338723055106fe0f380c901b6212c0ef8851023a011c039802704ee07a40df82290a2601d403d8cbf05da02dc0b69135089a112c033808104d6501a0b6c16d030108a65ea8872837f025c2508513211d032608e80db008e01cc13b80c903ce077c33f84b10956329c425862f0c72173c15b40c9823a036c428804700e6009c0f481bf0a0e08a411d823d019205b6091816c847707a411d8645024601fc969423b8302018405b8e3484530474428804701b601cc0df8543045212bc1cb802703d244d4154806704d64ad4362803a84530a64250854b0722115421d816c837f047406d804700e648d472d8f69047e0ada039d3c303ca48d49e4819c808f011c039853e82af36bc2018d3280e7396c039414982923ee47df828b1a7d05260a482950536350a0a4cd3d051e3ef2039c11d01b601cc257862f0c6a18f41c78157003e06fc0a48291053a34f20dfc153028e345c14e8d1882af036c08e8073095e18d431e862f071e18e4428802704ca48d49e181e90aee055c033814704d63cac79e829d1e65055e2bb806704d63efc7db829d1f7901ce08e885101b6009c5f28157223648d40398c01278607a40df8c39070506fe0a3848b1bca378414d8de882af047406d8be5003e0d6c09cc28f053604e206dc4db0a86011c08e8681012e18e431a862f10a21a1c0338cf309b645741cb80270e86077c2e781e9056e102c29d850704d20c5423e80cd8b3e0682023c11d008e008c19080050d0e1a041148635255d011e0f2885103d2047402386870d0237f404b851325a602362f18080808f011c42881e503d2023404040c990a2020496480b7048e025c93c84af00ce0e5c13588f6811b048c32285e3023a055c969874f0a0e144c1238097095e01ec1cb841b23ae05b405b8442808f214415440258be617c401281e703be0c8406d40258be217cc08e802511be067429f81bf017e036a012c11d008e02340918024811b214404085df01fe019c2cd80e10282152400e813a804b04740238851004a033a023c0230e860334046836b0c350096428859b02be03fc0338081004a038a01bc8510102009c08e81a10a9a179c01b86450246032c18580c9008e03fc2cd80670562184401d404790a2068408e80810a9a179c064804703d10326002868102da08ec04b404790a202040d0854d0192011a01bc02710a208f401d88510102068409d8037028104ae2a4812b227609ac0fb42e59e1a051c7d142e3a116139c7be42dd9b060a2c85242d780ce020432192d085a7081418e42d183b64b5a165c08f0a810b262669180858b0474160c09709550aee0138a22856b058437c869100e90ac60d080b300cd0ab614a908c855706e461442a9847a08d611a80e0854f025c03d400d880a0032152c3c300190a861e2800c853b0f7c006429b87d2003214bc3e700190a561f5800c85270fbc006429187ee0032147c40100190a2e1f8800c85130fd4006428587c60032140c3fb001909f6242800c84f30ffc006427789a20032139c3c9001909ae2dc800c84d31394292426389ca0bfa12ec4e5086909662729184801f13fc00742518a02003a127c503001d05ce0b9800e849b10b400742498856003a123c65f001d04d601381348007009c001423d847a09842ea824719ba003a123c3f91bfa387211ec601014a0fe46fe918a846f001400685b9255a019a11ac0a50102050428e813a8463120c0c0422fa58a068209fc64500c22f7a023c1a1001a011c09f90c0800f076c2fa800721c9089e14180e2844b0e6c006421388220b94006420f85d20032103d3df095d0816186830b01dd002e00581c282eb1d947a9414d830208740c3413388fe0032098c7c5001904960ba800e802f1bec3888016822b030402a8dc9020903064e681c2817327340cc40818182003c28980b901fe04c404081a1004e308413e805c810302046fa80b980ce009c02e80b9026601549ee40818a62045405c8133010204c416f93dd0616083a040c081029a02e409980ff022721340334081822a049408980670c860202081c21d06464cc415f4081820602e409987c71732) (ReplayFast.packedGroup 6 0x5a00cc3c70f56332c0f98be6802f00140038003034a00d400b875f04ee006201ac003034a0c340338117043a0c7437c870501bd006625f8018800f001c001808f00ce190c4e680a8800f011406d8035011e001c0018353068a19ac83587d90df60bcc34b8539269d001e071804500ca023c0338643092218d404b83c7010205bc0bb8549000d038e06d803500ca023c00180e2808b036c0328003006a023c02280e3802e15d438380df926a046a022c06501be141c06d8003011e019c2898247054e0f1c20d804502fe0634112826b1ce2020206fc0df0a26025a06fc0db011e15ec34040db806a000c1a98003068a06c40b140cd81de06c43e8406580ce023c032821d01b603343c48285057d033610e83c10c860374000934925ae1e2431786390bbe160406640dd89b63224381810281b701940ce808e81ab19ac283851300e90196001808f00ce190c08b80f71b92046402284db1c3a0b1434b82b5116d0116038806505420a94022866b0cd2141c2898517057a01d40b089ed1db622dc10c821f01da03ca038d26900e2141c289816100e901163ec87e10df61c4439291dd0d2e2f6c48583610432011408f82b9034e05c2047c027011d032e0018e6106a605b409d408f80ce000c0a1864302d100d60138035000608f404780e5019316340d2408f806a08f404785d5044e00d411e858d006a08f40648066811f00d403386430f8e44340478027047a03042c680c980aa03ba060c26302c9023e00180e5034a163405f4089804e000c044816503ca033a044c0670c86011e0e786610e4a1b1c6b1808904c100d601a80470006019c32187ad0f8e1d34886808f01ca05fc70e8c7b012245dc0cc850703120a9c20d8448811f019c32181131c3a009c04b9349019d011e00180670c86045c236815e806b019c3218005006a011c04780810dfa030411d825b1c3a006a060c26b1c51023e0338643014e462a023c03500ce491c6e885df0836142c0404035806a0014033826b008e000c033864327fa063412d845902c9011e00293fd03d500d60028065004e08f401a80e305420a3403386431c3a000c0d280670c860374153808108364c5442991772256458410c851703a500d60018027047a00d42c680e4806b009c11b823c803b138c16040078aae4b2408887da8007000c00380350a26007401380470386077c047926c808f141401a4007800a00d400e8007004e0204023823d1cae019c2a482050c8a020406d8104808f020428982350c8a1f1c0ba8104806b00740138097018200d40408235040a011c08e84af072e0ecc033889701be087407b8615023101e604b819303c201d4064824e806b030404b80cb023a12bc1d3839700f2009c11e82c5081e1fbc00280071cae019c10283250102003c0928035112e085c17b83548197009c023823c80f3009c03c823d0196048c0234079803a009c11a864500f1030600e802702d6030404080d5072e0ee4095806681ab025c95340c981aa0d9a060c01d004e07bc0c88097004e198406087031c1603220c8c64505b6070a0b5c0070462009c11e8645003a006408281ef044a05ac135913b01010296052826080d701ac0b585e303ce4b4c283851305060a9c048844682d704c408740a58302070c04080a503224b240b584c7012e325a0b7d123010105ae16581c2820b27340b7401d804e4f4c03380810a9237f400e80c1043a0b4c10286ff0df21dfc34180770ad501ae098816e803b009c2cd80e10c8a04648e392d68037025c9a34007804e06840408003000e166c00e8dfd003614ac08c401b803600769e980068037009c00181a1010237f43e3878d00ce179c9698e1b03fd001e003800300d6076c0d080810a9a0464082801d0001001e01381a10006001c035801b098e05ac32282d082d709840e1813f0679006e2fa81db0546068415481f1003613340e1401b834205ac00d42a9a1de04fc0e8801b0a26134c87a401b812e0b1425483970766006c03342a383de138c32590ee800f0014271800680d702040d0806b0a26141c153841b1fa501ae013823d0c8a076c96940078342001403583a107ae09cc0034299860e05dc048816482d7144c2698ce525a5032e065816a80f3020403c9353021d01e68af807882fb025c0be42838a1a046206ac0d522dd098e45480808483000424180fa8197032c30a80e2847f09840fb8df68477009c0fb42378bb60a0a118cdf500cd05a68b089cd22ee07249a881c2804b00940b481c506ad05f60be800e81e7047c079407d895e01f40949201048231da116c1610a0e01d2114c4a3032602bc03d405f80be0a4420c4221815e106414a90811ef6139c83e41e983d20a2c14d8d6e83d30ab46ba400f849e4c0400741e782d609f4165418582ca06340c2810e83cb032c01080e483bf070c13e826083af3e746b3822102a61b5c750418f9f1643c427390e682fb042c0be81d7031d071e786908902a2053c6b792191f4506fe6d084e71b4d06d63228ca10cc203dc00081a50ee203c2073c99b27bd00b6033802d01ce071c2b681b4833b334c033416d868a201a09fc1c304620982045c08b049d04462cc818a81b7107c24f40bf804e08f2057c2e3210d02a60cc8055020901ce989800e800702a4322885100e6036c05f8003022237bc19180df01fe02bc8c541118ffe)))) (q (q (ReplayFast.packedGroup 6 0x187c26f88711336212c9b88019002f07a400b9082803307a46b54017851e41fa003c65d0007001c1fc8027000e000c00b81ad0286191400d817f000a0ee4012818d0032007411581a5061a020496281a1041609cc2f0854d056600ca00ec003002e039406481428037009404080170006045c0c681430c8a4bf4964850700ea38040d24017800e005c04b80350072007407f8c99005a00bc3228021016e006c1834021806a001c00e80ff002e025c64c802d004200ba016c035000e03fc0168181004305dc010818a805b010c01a800701fe00e401d8299012200b40304043800e03fc01c815f02ca033c322808d0c1d00ee00380ff007603840168306807700d400380ff002e025c01c80ab17be011a00ec017006a00e401d8043012e02ac00e8181038601840998bdf0105007600b8035007200ec021801d006a00e432286610e06005c01d80070ba20474191821701fa05f2021c00724e63a142a9817d008500ee01c8035002e000c003803b027e07440f78645076619840428725023a03446b181848077001c01a80a5006a020401d81a10072005c00386450f5a19843a6870300d60ecc3f988fd010900ee01c80170afa00ec04081db0a9a31e4886878d0b92106c7a882a6807709840e180cf0a1a075429a92be8073005c0298173006a001c07f8235000600e4024803b023a06d201dc08503464ba401d4049802e001c01c805303260b0404283b309c500ee00392df0a460a9a01cc01700a600e41608c310a8500e60298017197e00d40018161000e03fc11a8039007607240f18539032606541538085276a10c412b80d9050e0c240868edb01ed00ee02980490346129c0038039002e025c01d8053024a0cea024ccbf006a000c024819702cd014e00b8035012e000c03a824f001e39341268985095210940cf8ec900921aac3a18345012500e60038039276a047407f8217041208d201cc017012e00d4001803905820154092809f049e11d4212819b0092014c0619377068a075a02ac007002e025c01d8df28073005c04b80390077021c0454039825237cc0034033800e1fac1dc822b012e44d49ec85d7000a00cc12492c506b209b201ac017048e1b7c003402581fe001a00dc04702c900660028007002608ba00bc0191c3a191400b40198a0a038200bc0070a2603fc93482df04c1001e003880300cd001e0038247078e005a003c097000e0094033801b039207643a180270031006e012867500cd005e012801b002e00d4183802701c200b601082ae802f006c0128017005a09c408c402d802e00b401280670daa3a42016c0670c86273408740178036025c0038017064a019c26d8891004e0e5c1d3802d10fe08fc00380970d020474012800301960d4c1a28697038241b200bc00700ce03dc0788017004e03740a04017802e019c321800104820b2200dc0390036019c32187c7221a00ec131810e8077009403386430076009c161823c8077001c04b8891074e1a0400b817c8073009403380ef004e015411e401b804a4cac033400780ce001c0128643004e045200cc0190385001e013803b000e08f40708081013604ea006ca05054d001e01d800d004e001c13b80390036144c3b184be8037005c033824700360f1c0a6403980760034012807104ee180400380670c86387402c801b043a06bc02d816112161c4401c405b80ea035428387d90fb61f8437d87610e4a1a5c45c84c4807700340138025002e001c033864301f6050413b80591c3a03dc04b821d268e1c843ed83611b8619aa01ac08900490036013800d006a009400b806701c200bc130826b220500d60068025002e00d401d818702ee0b7c038403b80ce190c01d81f71c3a006e4f6801b02c21f6c06a403b80ce0894135805a806b009400b806701ee03ec0f580f1044a02dc95e400d802e00940038067047a00d401d80fb03d603c413b8225016e092c006873b0e7e443406980ee807708f403386430586009201cc71f0fb20d84334866b01da072c15e8515016100d6033864318f2198437e910d0e4a1c0c3bb80c1004a005c63c8b9900ce060c07d81eb044a3bf40404025800600d400b803b007201941e388450baa009412340658006069401d80170072009c0a1830d09b605fc0c6808125920b148b14039800600d4033801702fe001c1128277007201640c6805b816e23dc0404059878e091c5dd80808073019c001803504d600e40c6403b8006019c32180b8806b019c0018117034a32240138703102e050a00cd3490231005e00c80170075006605f8018802f00d400b82d70636016a01dc019004e08f401d8035002e019c15380810836142c02c858d00fd016e00181f4807700ec00382471692000c1ba8045838a09a201dd115003100d69fe8019804e005c0018005000e019c321801902be038408b803b22be323413b91630ebe016c94a84bf04590066001801700ce00640728143043a090a00cc0670102152400b8005000e190c99186fd0ebe006406780eb043a12fc00d40198f8e1e3422b8046802f006400b80be8033020400b8067004e07e411a8e231285005e01a8019002e067403882d901021ba418380a700d222a201ac019063603dc0ad80cc8033001400380670bb60284518803504ee019400c80050089019600280a100ce4d04022c0f103d602ec04040358aea) (ReplayFast.packedGroup 6 0x5741af4019a01e42b485a8fe320a2428c2c293f90c120062002c005003b12ac009c62f00c9003e00284ab0c5e01aa002c3a7000600141ed8bf500f201ba002c3a70db2129408e83b5005e00d401b804101f201b4007801d0252002400280030392141c0dc84d3008a09a4033806b08fa44fc318861b042a09d401d812d096609ec009403b825a2b9c57481fd1591003e002800e800f00ec003404184be001a01fc061000d00de1338006806b0994003402fa0f600960019219041d0076029802f00f1006e209803c8007000c029805f00e5000e02f80730005005e00b8289050a428200bd09b0536426200ac015002e0a241488d84802f35fc14090b0802b426c6bc828f213d000e0208069002a01bc001803505c2005c0f992dd1cf2311c250807b0a26006c0d982588037009400e90f10516436200bc04100de009c02f801704aa0f8401e921901f2020c103401580d2010403780150ba60b8400d801708b5006e0378015006a48ac601401580d20104037808700be00d42fd82e100361bb400b8255002a025c03e4017809a48d400b803c802b009c12a84550466005200dc04100de0b8404385fb006a01a40a2800300be072425381f32456311c25083bb0102445422892ef007e084400d807f02f2027c0b08513066609fc08682e713ed000e020805b00be01cc00380270aa203fc020805f00de000c33183e125dd008e0e189ed000100760128295051e434c87084e71f11005e5028c47003a0942003c017028a323c35d8e7f000e005c02d8f20802f001c02d8023012a00dc037803507b2005c25392190125005e00b800700b601bc1ec873903e6024483040378046001c02d8099072a005c01b90830512026a01bc00700b60a6c14e8f131f4e41e40a384a7006d026e0038f0b20e23e8425381471d490266003805b1ed2129c4438017051224ea04ac043000d024614e82892105011620b8044806b463c01a408f8122023c13c82971af502466bf90a1052642b2047cd81052a428a046c47901170f6c5de84990951004e00982ba8113004c04a400980260022043c013176d021600983ec809b004c0dd4003809a000a041c0030026028a040c013270101fe009912e80db004c0364079a546000a039d14d000501be00991e880d71084001406996ba000a033d14f0005019632a800280c3194c001405f8c8e000a02dc4df000501660098b1680af004c1a9405580262c62029c01303d9012e0098b228093004c4eb4047802629ca021c4dd0005010655a80028077000c13281268073004c1964035802630ba018ccbf1cb601ca00bc0311ade00e401a8a05002d00d60018039006a00c417681c709ba004c01d8fa3007200d401882ed038e07b48f484a30452064c155824e806b00d401dc039006235bc0ac81531b9a422475384a70212024c90f8a05197e02bc03a4039800600c46b78039028a3c340a884df211100e60188d6f00723e8a01ac1451f4500c6001803509be000c01a84dd006a00ec02082e51d4e129c83a93df018e030c8468523050a41fc1e98a0500620a9c12c80ae8083000c01a84df1e4100d601d8fa32112053c0aa80351e1900ee00180f9007644c40a293df1e1a3a9c0a584dd211100ee0098f57036e419a01cc06f02a6373401ac6bb1d4d00365f2800c80674dc41c6402f802631940dc8268805b04dc001402582ae009414d802e804b366c6ca84e71a5d006647180e88027000c1a180030c3e137c012802326e2129c00c8851002600b488a92791cf21b14630914503e605ec0db80b5054e4924110402d8446000a011c8710005004e009802d0006006430f84df0046214409a89c913ee26ec46e8954805b000c009861f09be00947969371094e006401188510c0200cc1dc802d20fe00dc0f481f31e420b92019c0030c3e009400c84df0046214401989f3136e271446e895280670e5c135803503f627d2009c0031e5a187c01284a70032137c011885106ba04d401983b9006e00e401d81c3015a42346518013010628da01dc6450246163c13e8130807300e432281230b1e020c4c34039838602b465181308067000c09a861f09be008c7968025094e0e5c00c8851098e0d7401b80330072048c0e18317006900e6020858f006b09f48464033806601044d0896b0472257a019c12303862944286891a805b00b409980b713ed00b64e089b113ca23744a7402580060d0c0168373000645fc317861f09be0c04103800322fe18bc2578003006645fc012834f0c560d0c79680190c3e137c01183cb0a3e09bc02b8df30dbe042c0be825d1d1a0072019c00311a600b6001917f0c5e0d0c79680190c3e137c428914507b20b3c049402580063cb41a1801910a20bdc362809918c100867f48fed053a3faa00cc0030686006200ec01d004200940168281005f06fc698402da18a139c7c14025851e0a24025402180420a3c1448d908043369c14090ca803b055c1018291031d006600180190c3e137c32b88710c5e12bc00e80e700420b541668c4d0125008600180190cae18bc257861f09be039c43880d707b2024a00ec0030032195c31784af025e0b1c00e81dd06de0dcc0de8921033d007616a80030032195c31784af0c3e137c428921900f2134c00184df012628140c9805f0451006600183430031006e38e80bd118e083496740198006)) (q (ReplayFast.packedGroup 5 0x402b8f92800f0004293800709a61aac04b80091096081a004c009007e001c000852709a6091c0068e5b0d5600f4253800a801b009c4738be28017025c257800d10960142003c009007e015c00386350c7218f425080970932005402092cf0b6a005c28990b6800f003c008857d004e002401f800100ae004c01b9235006a0104003800b0b4e005c91a804f109603140638089070e1ba42fd4011801200fc013800100ae281404283e1018e035c5ea8011094e212c00f809d00520a3c2968d388023081c00a400f801200fc013800f189a0f5c04288e6801f00240008057001e12bc00880138292004c296801b85ba42da009d0a121620a2c6bf40118002015c01b884b246a00d402080c5018e4a942fd812d00161434857829b2149002e82a800b1fcd003e02b84a7003600dc1038035246a010406280c7254a17ec096801720aa0084005d0131c8232f409040098002149c032862f00be12ac01986bb041e4f7c3558008800b016c00280130951000600580010086000c29d808d005a084c00780248003002c02b8011004e00e400081c28023000c1978011000a00cc1db808f0d56212a008c0030952025c03784d301160eda005c045039a011402b831b0076000400580110a2603548598fad0fb21bec0aa802a802301140b0802f023a0072005c04500ea0b040b0811d005d00069c186450002015c263805b008e01c400584930a26485485b90af0cd60a6c6a887da80170b6418d800100ae01d401881610046002c76d890b0e261c6438487e10cd219ac2ef8471002206ac30d810727d62a6c0a386051e3d011e02388cb0f6201d448a8706808b010c2a1403b8a0e4e0c01d8047027a3d5201dc4d3012e1aac283831b00ae19ac3ec87e10df61c940158361023a051c16084af00b6396c415884b1e3e04e478c401984a6133401a80370082102c00c402f9f26002a008c0270bce017400885df0bce00bc02280491826271c10e8201072e016c01d404981fe2a82022c0110bce1794556403b80ee12c2017c0110bca00bc2f38aac805f009c2f3805d0bbe304c07f80110bce2a8488b89c7016608742b487810e06299a008c0110bce14c2008c30b23fe1c1c3ec8337020200442a385708023179c0088059002217942f3803a80230c2c32280450b0e012487f8cef0d6e004425c9268802300bc2f5804519de4564821821b00c6161c122804921fe0c2c32286b722c206a407a8010809319145d140458616191414f402f8bce17942ef802f007601546098048807703fc025402f8616179c2f585e50bda177c01d80ff18262064017403b928200be3d8868f0e121f84390866b06c2) (q (ReplayFast.packedGroup 1 0x1434004400b8006149c03783d9076d002600d90a5216e07cc142909c800f001c02d80010a4e002426982c10d76015c02d8097003212a2004c00700b6) (ReplayFast.packedGroup 0 0x2b80010a4e001c001806f028a0b8400283d90016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33161 : (runProg 6 (evenMask 217) (s33161,get4 s33161 0) p33161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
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
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h43 h46 h54 h61 h63 h64 h76 h84 h91 h93 h94 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s33161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4192,(R (R Z7592 u28 28) u104 104),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),Z5304,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1837,Z6204,Z1837,Z1837⟩,⟨Z2878,(R Z6937 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4363 u91 91),(R Z7751 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,(R Z5449 u91 91),Z1049,Z1049⟩,⟨Z2042,(R Z6476 u104 104),Z2042,Z2042⟩,⟨Z3326,(R Z7073 u31 31),Z3326,Z3326⟩⟩,⟨⟨Z387,Z4643,Z387,Z387⟩,⟨(R u84 Z1225 84),Z5596,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2345 u110 110),Z6741,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3569,(R Z7238 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z652,Z4997,Z652,Z652⟩,⟨(R u1 Z1678 1),Z5840,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2619,(R Z6852 u31 31),Z2619,Z2619⟩,⟨Z3783,(R Z7363 u31 31),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4239 u117 117),(R Z7633 u28 28),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),Z5344,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1883,Z6272,Z1883,Z1883⟩,⟨(R u57 Z2937 57),(R Z6977 u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z293,Z4422,(R (R Z7777 u31 31) u104 104),Z293⟩,⟨Z1108,(R (R Z5495 u91 91) u117 117),Z1108,Z1108⟩,⟨(R u106 Z2164 106),(R Z6548 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3375,(R (R Z7128 u28 28) u31 31),Z3375,Z3375⟩⟩,⟨⟨Z446,Z4675,Z446,Z446⟩,⟨(R Z1312 u28 28),Z5645,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2451 u127 127),Z6761,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3616,Z7265,Z3616,Z3616⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5044,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1736 u42 42),Z5886,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2661 u116 116),(R Z6869 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3826,(R Z7446 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4287,Z7675,(R u1 Z41 1)⟩,⟨Z915,Z5392,Z915,Z915⟩,⟨Z1937,Z6340,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7007 u31 31) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4495,Z7800,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5529 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u43 Z2212 43) u59 59),(R Z6597 u31 31),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3449,Z7175,Z3449,Z3449⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4709 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1435 84),Z5695,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6789,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3661,Z7287,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z748 71),(R Z5211 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨(R Z2691 u20 20),(R Z6891 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3864,(R Z7482 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4319 u91 91),(R (R Z7733 u28 28) u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5419 u91 91) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1984 7),(R Z6416 u31 31),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7046,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4543,(R Z7830 u116 116),(R u7 Z336 7)⟩,⟨Z1198,(R Z5569 u93 93),Z1198,Z1198⟩,⟨Z2285,(R Z6688 u104 104),Z2285,Z2285⟩,⟨Z3524,Z7204,Z3524,Z3524⟩⟩,⟨⟨Z599,Z4950,Z599,Z599⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5748 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2564,(R Z6830 u31 31),Z2564,Z2564⟩,⟨Z3719,(R Z7323 u31 31),Z3719,Z3719⟩⟩,⟨⟨Z798,Z5255,Z798,Z798⟩,⟨Z1820,(R Z6096 u116 116),Z1820,Z1820⟩,⟨Z2826,Z6910,Z2826,Z2826⟩,⟨Z3886,(R Z7533 u31 31),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4204,(R Z7596 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z5310,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,Z6224,Z1846,Z1846⟩,⟨Z2897,(R Z6950 u31 31),Z2897,Z2897⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4391 u93 93),(R (R Z7759 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5456 u91 91),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2053,(R Z6496 u28 28),Z2053,Z2053⟩,⟨Z3333,(R Z7077 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),Z4652,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,Z5627,Z1232,Z1232⟩,⟨(R u43 Z2402 43),Z6748,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3575,(R Z7249 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z663,Z5010,Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z5847 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z6856,Z2629,Z2629⟩,⟨Z3799,(R Z7381 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4246,(R Z7645 u28 28),(R u65 Z28 65)⟩,⟨Z895,Z5352,Z895,Z895⟩,⟨Z1899,(R Z6288 u116 116),Z1899,Z1899⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z6983 u31 31),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z297,Z4451,(R Z7781 u31 31),Z297⟩,⟨Z1118,(R Z5500 u91 91),Z1118,Z1118⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6557 u28 28),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3384,(R Z7133 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u106 Z473 106),Z4684,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1322,(R Z5659 u117 117),Z1322,Z1322⟩,⟨Z2459,(R Z6769 u28 28),Z2459,Z2459⟩,⟨Z3632,Z7269,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z710 7),(R Z5051 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,Z5964,Z1741,Z1741⟩,⟨Z2665,(R (R Z6876 u104 104) u116 116),Z2665,Z2665⟩,⟨Z3830,(R (R Z7456 u31 31) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4295,(R (R Z7695 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),(R Z5399 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6356,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7021,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4503,(R Z7808 u104 104),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z5537 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2247 43),(R Z6636 u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3469,Z7190,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z548 12),(R Z4716 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5700,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2512 57),(R Z6804 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3671,(R Z7292 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z758,(R Z5219 u91 91),Z758,Z758⟩,⟨(R u43 Z1773 43),Z6032,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6895,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3874,(R Z7488 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4324 u91 91),(R (R Z7737 u28 28) u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5428 u91 91) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),(R Z6432 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R Z7051 u116 116),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4621,Z7841,(R u7 Z340 7)⟩,⟨Z1206,(R Z5578 u93 93),Z1206,Z1206⟩,⟨Z2313,Z6713,Z2313,Z2313⟩,⟨Z3533,(R Z7217 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z615,(R Z4959 u91 91),Z615,Z615⟩,⟨Z1640,(R Z5819 u117 117),Z1640,Z1640⟩,⟨(R Z2582 u54 54),(R Z6840 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3737,(R Z7333 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z805 u76 76),Z5285,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1824,(R Z6132 u28 28),Z1824,Z1824⟩,⟨(R u63 Z2839 63),(R Z6915 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4064 u91 91),(R Z7544 u116 116),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4223,(R Z7602 u31 31),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z5323 u91 91) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6240,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6962 u31 31),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z267,(R Z4400 u93 93),(R (R Z7764 u28 28) u116 116),Z267⟩,⟨Z1079,(R Z5483 u91 91),Z1079,Z1079⟩,⟨Z2083,Z6512,Z2083,Z2083⟩,⟨Z3341,Z7084,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R Z4659 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5632,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2411 63),Z6753,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3591,(R Z7254 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5033,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5855,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6860,Z2651,Z2651⟩,⟨Z3805,(R Z7425 u31 31),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4256 u91 91),(R Z7654 u31 31),(R u65 Z32 65)⟩,⟨(R u84 Z903 84),(R Z5359 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1920 u117 117),Z6304,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2957 121),(R Z6993 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4464,(R (R (R Z7789 u31 31) u104 104) u116 116),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),(R Z5506 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6572 u31 31),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3390,(R Z7153 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u106 Z485 106),Z4688,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5684,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6774 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z723 7),Z5197,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,Z5980,Z1750,Z1750⟩,⟨Z2671,Z6882,Z2671,Z2671⟩,⟨Z3837,(R Z7460 u31 31),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4300 u117 117),(R Z7701 u31 31),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z5405,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1969,Z6380,Z1969,Z1969⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z7037,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4523,(R Z7815 u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z5560 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6652,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3491,Z7194,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z555 12),Z4930,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1600 u91 91) u93 93),Z5725,(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R u121 Z2535 121),Z6811,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3679,Z7296,Z3679,Z3679⟩⟩,⟨⟨(R u12 Z771 12),(R Z5233 u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1803,Z6052,Z1803,Z1803⟩,⟨(R u126 Z2809 126),(R Z6899 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3878,(R Z7503 u31 31),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4344 u91 91),(R Z7741 u28 28),(R Z164 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5435 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6448,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,Z7057,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z344 7),Z4627,(R (R Z7846 u104 104) u116 116),(R u7 Z344 7)⟩,⟨(R u84 Z1213 84),(R Z5584 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6722 u31 31),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,Z7224,Z3547,Z3547⟩⟩,⟨⟨Z626,(R Z4972 u93 93),Z626,Z626⟩,⟨(R (R Z1656 u94 94) u128 128),Z5825,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2605,(R Z6844 u28 28),Z2605,Z2605⟩,⟨Z3758,Z7337,Z3758,Z3758⟩⟩,⟨⟨(R Z809 u76 76),Z5290,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1828,Z6176,Z1828,Z1828⟩,⟨Z2857,Z6920,Z2857,Z2857⟩,⟨Z4094,(R Z7569 u31 31),Z4094,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4229,Z7617,(R u65 Z19 65)⟩,⟨Z873,(R Z5333 u93 93),Z873,Z873⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6256 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6973 u31 31),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z271,(R Z4411 u93 93),(R Z7769 u31 31),Z271⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5490 u91 91) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6532,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3357,(R Z7109 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),Z4664,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1282 u91 91) u93 93),Z5640,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2429,Z6757,Z2429,Z2429⟩,⟨Z3596,(R (R Z7260 u31 31) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z689,(R Z5038 u117 117),Z689,Z689⟩,⟨Z1718,(R Z5863 u117 117),Z1718,Z1718⟩,⟨Z2657,Z6865,Z2657,Z2657⟩,⟨Z3821,(R Z7442 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4271,(R Z7659 u31 31),(R u1 Z36 1)⟩,⟨Z907,Z5370,Z907,Z907⟩,⟨Z1924,(R Z6316 u31 31),Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R Z7000 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4486,(R Z7795 u31 31),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5519 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2202 43),(R (R Z6584 u31 31) u104 104),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3441,(R (R Z7165 u104 104) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z499 12),Z4700,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1365 u28 28) u59 59),Z5690,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨Z2487,(R Z6784 u31 31),Z2487,Z2487⟩,⟨Z3651,Z7280,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z740 71),(R Z5204 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 Z1755 106),(R Z5996 u31 31),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2678,Z6887,Z2678,Z2678⟩,⟨Z3859,(R Z7469 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4307,(R Z7724 u104 104),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),Z5410,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1975 u110 110),Z6404,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7041,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4535,(R Z7824 u104 104),(R u71 Z332 71)⟩,⟨Z1182,(R Z5564 u93 93),Z1182,Z1182⟩,⟨(R u12 Z2262 12),(R Z6668 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3505,Z7198,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z564 12),Z4940,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5740,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2548 121),Z6818,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3692,Z7301,Z3692,Z3692⟩⟩,⟨⟨(R u12 Z777 12),(R Z5243 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1816 u107 107),(R Z6068 u31 31),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2816 126),Z6905,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3882,(R Z7520 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4359 u91 91),(R (R Z7746 u28 28) u116 116),(R Z189 u76 76)⟩,⟨Z1038,(R Z5443 u91 91),Z1038,Z1038⟩,⟨(R u71 Z2021 71),(R Z6460 u31 31),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,(R Z7063 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z365 71),(R Z4635 u117 117),(R Z7852 u116 116),(R u71 Z365 71)⟩,⟨(R u84 Z1220 84),Z5592,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2336,Z6731,Z2336,Z2336⟩,⟨Z3563,(R Z7229 u31 31),Z3563,Z3563⟩⟩,⟨⟨Z647,Z4985,Z647,Z647⟩,⟨(R u1 Z1666 1),(R Z5832 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u122 122),(R Z6848 u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3775,(R Z7354 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u1 Z817 1),Z5296,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1832,Z6192,Z1832,Z1832⟩,⟨(R Z2874 u117 117),Z6925,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4108 u117 117),(R (R Z7588 u28 28) u31 31),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4196 u91 91),(R Z7593 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5305,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1838,Z6208,Z1838,Z1838⟩,⟨Z2884,Z6939,Z2884,Z2884⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4364 u91 91),(R (R Z7752 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z5450 u91 91) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2044,Z6484,Z2044,Z2044⟩,⟨Z3327,Z7074,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z392 1),Z4644,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1226 84),Z5606,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2346 u110 110),(R Z6743 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3570,(R Z7243 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z653,Z5000,Z653,Z653⟩,⟨(R u65 Z1689 65),Z5841,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,(R Z6853 u31 31),Z2620,Z2620⟩,⟨Z3784,(R Z7372 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4240 u117 117),(R Z7634 u31 31),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z5347,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z6276 u104 104),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6979,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z294,Z4440,(R Z7778 u31 31),Z294⟩,⟨Z1109,(R Z5496 u91 91),Z1109,Z1109⟩,⟨(R u106 Z2166 106),(R (R Z6549 u28 28) u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3378,(R Z7129 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z452 12),(R Z4679 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5647 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6762 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3617,Z7266,Z3617,Z3617⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5045,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1738 u42 42),(R Z5918 u31 31),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2662 u116 116),(R Z6872 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3827,(R (R Z7448 u28 28) u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4288,(R Z7676 u116 116),(R u1 Z42 1)⟩,⟨Z917,Z5394,Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6344 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7010,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4498 u117 117),(R Z7801 u116 116),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5530 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u43 Z2213 43) u59 59),(R Z6600 u31 31),(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3451,Z7176,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4711 u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u84 Z1438 84),Z5696,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6791 u116 116),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3663,(R Z7288 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),(R Z5214 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u43 Z1767 43),(R Z6024 u116 116),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2731,(R Z6892 u31 31),Z2731,Z2731⟩,⟨Z3866,Z7483,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4320 u91 91),(R (R Z7734 u28 28) u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5423 u91 91) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1986 7),Z6420,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3197 126),Z7047,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4544,Z7831,(R u7 Z337 7)⟩,⟨Z1202,(R Z5570 u93 93),Z1202,Z1202⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6704 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3527,(R Z7205 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z605,(R Z4954 u91 91),Z605,Z605⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5750,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z6832,Z2570,Z2570⟩,⟨Z3722,Z7325,Z3722,Z3722⟩⟩,⟨⟨Z799,Z5256,Z799,Z799⟩,⟨Z1821,Z6100,Z1821,Z1821⟩,⟨(R u63 Z2827 63),Z6911,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3966,(R Z7535 u31 31),Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4206,(R Z7598 u31 31),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R Z5315 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z6228 u116 116),Z1848,Z1848⟩,⟨(R (R Z2899 u54 54) u64 64),Z6953,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4392 u93 93),(R (R Z7760 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5462 u91 91),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2054,(R Z6497 u31 31),Z2054,Z2054⟩,⟨Z3335,Z7078,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z418 65),Z4654,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5628 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z2404 63),Z6750,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3577,(R Z7250 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5029,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5848 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6857,Z2632,Z2632⟩,⟨Z3800,(R (R Z7390 u104 104) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4247,(R Z7646 u28 28),(R u65 Z29 65)⟩,⟨Z897,Z5355,Z897,Z897⟩,⟨Z1902,Z6292,Z1902,Z1902⟩,⟨(R u121 Z2954 121),Z6986,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z298,Z4452,(R (R Z7785 u31 31) u116 116),Z298⟩,⟨Z1121,(R Z5501 u91 91),Z1121,Z1121⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6560 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3385,(R Z7134 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u106 Z476 106),Z4685,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1328,Z5661,Z1328,Z1328⟩,⟨Z2461,(R Z6770 u31 31),Z2461,Z2461⟩,⟨Z3633,(R Z7270 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z714 7),(R Z5052 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1743 106),Z5968,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2667,Z6878,Z2667,Z2667⟩,⟨Z3832,(R Z7457 u31 31),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4296,(R Z7696 u28 28),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),Z5400,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1956,(R Z6364 u28 28),Z1956,Z1956⟩,⟨Z3071,(R Z7025 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),Z4504,(R Z7809 u104 104),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5538 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2248 43),Z6640,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3470,Z7191,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z550 12),Z4723,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5702 u117 117),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2515 57),Z6806,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3674,Z7293,Z3674,Z3674⟩⟩,⟨⟨(R u12 Z764 12),(R Z5220 u91 91),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1788,Z6036,Z1788,Z1788⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6896 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3875,(R Z7491 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4340 u91 91),(R (R Z7738 u28 28) u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5429 u91 91) u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6436,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z7053,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4622,(R Z7842 u116 116),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R Z5579 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6717,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3534,(R Z7218 u31 31),Z3534,Z3534⟩⟩,⟨⟨Z621,(R Z4963 u91 91),Z621,Z621⟩,⟨Z1649,Z5820,Z1649,Z1649⟩,⟨(R Z2585 u54 54),(R Z6841 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3738,(R Z7334 u31 31),Z3738,Z3738⟩⟩,⟨⟨(R Z806 u76 76),Z5287,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1825,(R Z6136 u31 31),Z1825,Z1825⟩,⟨(R u63 Z2842 63),Z6916,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4068 u93 93),(R Z7550 u116 116),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4224,(R (R Z7603 u31 31) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5325 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6244,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2908,Z6965,Z2908,Z2908⟩⟩,⟨⟨Z268,(R Z4404 u93 93),(R Z7765 u28 28),Z268⟩,⟨Z1082,(R (R Z5484 u91 91) u117 117),Z1082,Z1082⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6516 u104 104),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R Z4660 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),(R Z5634 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6754 u28 28),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3593,(R (R Z7255 u28 28) u116 116),Z3593,Z3593⟩⟩,⟨⟨Z679,Z5034,Z679,Z679⟩,⟨(R u65 Z1704 65),(R Z5857 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z6861 u116 116),Z2652,Z2652⟩,⟨Z3806,Z7428,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4260 u93 93),(R (R Z7655 u31 31) u104 104),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),Z5360,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1921 u117 117),Z6308,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2958 121),(R Z6995 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4470,(R Z7791 u31 31),(R u7 Z309 7)⟩,⟨(R Z1127 u94 94),(R Z5509 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u43 Z2194 43),(R Z6576 u31 31),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3433,Z7154,Z3433,Z3433⟩⟩,⟨⟨(R u106 Z486 106),(R Z4695 u117 117),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5685,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6777 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3644,(R Z7276 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z733 71),Z5200,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1752 106),Z5984,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2672,Z6884,Z2672,Z2672⟩,⟨Z3839,Z7461,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4303,(R Z7702 u31 31),(R u65 Z67 65)⟩,⟨(R Z969 u91 91),Z5406,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6392,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3107,Z7038,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z329 71),Z4528,(R Z7821 u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z5561 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6656 u104 104),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3498,Z7195,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z557 12),Z4931,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),Z5730,(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z6812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R Z7297 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z772,Z5235,Z772,Z772⟩,⟨(R Z1813 u107 107),Z6056,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2812 126),Z6900,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3879,Z7506,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4350 u91 91),(R Z7742 u28 28),(R u84 Z179 84)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5436 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2016 71),Z6452,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7058 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),Z4628,(R Z7849 u116 116),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),Z5587,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2321 u61 61),Z6724,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3548,Z7226,Z3548,Z3548⟩⟩,⟨⟨Z629,(R Z4977 u93 93),Z629,Z629⟩,⟨(R (R Z1658 u94 94) u128 128),Z5826,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6845 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3759,(R Z7338 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R Z810 u76 76),Z5292,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1829,Z6180,Z1829,Z1829⟩,⟨Z2858,Z6921,Z2858,Z2858⟩,⟨Z4096,Z7571,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4231,(R Z7621 u116 116),(R u65 Z20 65)⟩,⟨Z881,(R (R Z5336 u93 93) u117 117),Z881,Z881⟩,⟨Z1871,(R Z6260 u31 31),Z1871,Z1871⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6974,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z289,(R Z4412 u93 93),(R (R Z7771 u31 31) u104 104),Z289⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5491 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6536 u28 28) u31 31),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3359,Z7112,Z3359,Z3359⟩⟩,⟨⟨Z436,Z4666,Z436,Z436⟩,⟨Z1288,Z5641,Z1288,Z1288⟩,⟨(R (R Z2448 u107 107) u127 127),Z6758,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3613,(R Z7261 u31 31),Z3613,Z3613⟩⟩,⟨⟨(R Z700 u110 110),Z5039,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1724,(R Z5864 u117 117),Z1724,Z1724⟩,⟨Z2658,Z6866,Z2658,Z2658⟩,⟨Z3823,Z7443,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4283,Z7661,(R u1 Z38 1)⟩,⟨Z908,Z5371,Z908,Z908⟩,⟨Z1925,Z6324,Z1925,Z1925⟩,⟨(R u121 Z2962 121),(R Z7002 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4490,(R (R Z7796 u31 31) u116 116),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5525 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2204 43),(R Z6592 u31 31),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3443,(R Z7168 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z4702,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z5691,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6785,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3652,(R Z7283 u104 104),Z3652,Z3652⟩⟩,⟨⟨(R u71 Z742 71),Z5205,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1756 106),Z6004,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2680,Z6888,Z2680,Z2680⟩,⟨Z3860,Z7471,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4308,(R Z7728 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z5412 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6408,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7042,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4536,(R (R Z7825 u104 104) u116 116),(R u71 Z333 71)⟩,⟨Z1184,(R Z5566 u93 93),Z1184,Z1184⟩,⟨(R u106 Z2279 106),Z6672,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3506,Z7199,Z3506,Z3506⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4944,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z5741,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R Z2556 u117 117),(R Z6820 u31 31),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3696,Z7308,Z3696,Z3696⟩⟩,⟨⟨Z782,Z5245,Z782,Z782⟩,⟨(R Z1817 u107 107),Z6076,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2818 126),Z6906,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3883,(R (R Z7529 u28 28) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z194,(R Z4360 u91 91),(R Z7747 u28 28),Z194⟩,⟨Z1041,(R Z5446 u91 91),Z1041,Z1041⟩,⟨(R u71 Z2022 71),Z6464,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,Z7070,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),(R Z4636 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1221 84),Z5593,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2339,Z6732,Z2339,Z2339⟩,⟨Z3564,Z7232,Z3564,Z3564⟩⟩,⟨⟨(R Z649 u93 93),(R Z4987 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1672 1),(R Z5833 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6849 u31 31),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3776,(R Z7355 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z819 1),(R Z5299 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1834,(R Z6193 u28 28),Z1834,Z1834⟩,⟨(R (R Z2875 u117 117) u127 127),Z6926,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4114,(R Z7589 u28 28),Z4114,Z4114⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4199 u93 93),(R Z7594 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5307 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1839,Z6212,Z1839,Z1839⟩,⟨Z2885,Z6940,Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4371 u93 93),(R Z7753 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5451 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2047,(R Z6488 u116 116),Z2047,Z2047⟩,⟨Z3328,Z7075,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z398 1),Z4650,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),Z5625,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2347,Z6744,Z2347,Z2347⟩,⟨Z3572,Z7245,Z3572,Z3572⟩⟩,⟨⟨Z654,Z5005,Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5843 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R (R Z6854 u31 31) u116 116),Z2623,Z2623⟩,⟨Z3787,(R Z7375 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4243,(R Z7641 u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R Z5348 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1895,Z6281,Z1895,Z1895⟩,⟨(R u57 Z2946 57),(R Z6980 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z295,Z4442,(R Z7779 u31 31),Z295⟩,⟨Z1112,(R Z5497 u91 91),Z1112,Z1112⟩,⟨(R u106 Z2171 106),(R (R Z6552 u28 28) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3380,(R Z7130 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z454 12),(R Z4680 u117 117),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1316,(R Z5648 u117 117),Z1316,Z1316⟩,⟨(R (R Z2453 u107 107) u127 127),Z6763,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3619,(R Z7267 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z705,Z5048,Z705,Z705⟩,⟨Z1739,Z5956,Z1739,Z1739⟩,⟨(R Z2663 u116 116),(R Z6874 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3828,(R Z7449 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4291,(R (R Z7688 u28 28) u31 31),(R u1 Z43 1)⟩,⟨Z932,Z5395,Z932,Z932⟩,⟨(R Z1946 u46 46),Z6348,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7016,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4499 u117 117),(R Z7803 u104 104),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5534 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u43 Z2214 43) u59 59),Z6608,(R (R u43 Z2214 43) u59 59),(R (R u43 Z2214 43) u59 59)⟩,⟨Z3456,(R Z7178 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4712 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5698 u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2507,Z6794,Z2507,Z2507⟩,⟨Z3666,(R Z7290 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z751 71),(R Z5216 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u43 Z1770 43),Z6028,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2732,Z6893,Z2732,Z2732⟩,⟨Z3868,(R Z7484 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4322 u91 91),(R (R Z7735 u28 28) u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5424 u91 91) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1987 7),Z6424,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R Z7048 u104 104),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4546,(R Z7832 u116 116),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),(R Z5575 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2295,Z6705,Z2295,Z2295⟩,⟨Z3530,Z7211,Z3530,Z3530⟩⟩,⟨⟨Z606,(R Z4955 u91 91),Z606,Z606⟩,⟨Z1637,Z5817,Z1637,Z1637⟩,⟨Z2576,(R Z6837 u116 116),Z2576,Z2576⟩,⟨Z3733,Z7329,Z3733,Z3733⟩⟩,⟨⟨Z800,Z5261,Z800,Z800⟩,⟨Z1822,Z6120,Z1822,Z1822⟩,⟨(R u63 Z2830 63),(R Z6912 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4056,(R Z7536 u31 31),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4207,(R Z7599 u31 31),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z5319 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,Z6232,Z1853,Z1853⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6957 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z247,(R Z4396 u93 93),(R (R (R Z7761 u28 28) u104 104) u116 116),Z247⟩,⟨Z1076,(R Z5481 u91 91),Z1076,Z1076⟩,⟨Z2055,(R Z6500 u31 31),Z2055,Z2055⟩,⟨Z3337,(R Z7080 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),Z4655,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5629,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6751,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3579,(R (R Z7252 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5030,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5850,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u59 59),(R Z6858 u104 104),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3801,Z7396,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4248,(R (R Z7650 u28 28) u116 116),(R u65 Z30 65)⟩,⟨Z899,Z5357,Z899,Z899⟩,⟨Z1908,Z6296,Z1908,Z1908⟩,⟨(R u121 Z2955 121),(R Z6990 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4456 u117 117),(R (R Z7787 u31 31) u104 104),(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),(R (R Z5503 u91 91) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z6564 u28 28) u116 116),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3386,(R (R Z7135 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z483,Z4686,Z483,Z483⟩,⟨(R (R Z1336 u94 94) u122 122),Z5680,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2463,Z6771,Z2463,Z2463⟩,⟨Z3635,(R Z7273 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z716 7),Z5054,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1746 106),Z5972,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2668,(R Z6879 u116 116),Z2668,Z2668⟩,⟨Z3833,(R Z7458 u31 31),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4298 u117 117),(R Z7698 u31 31),(R u65 Z64 65)⟩,⟨(R u84 Z944 84),Z5403,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1957,(R Z6368 u31 31),Z1957,Z1957⟩,⟨(R (R Z3092 u59 59) u64 64),Z7026,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4506,(R (R Z7810 u104 104) u116 116),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5540 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6644,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3472,(R Z7192 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z551 12),Z4724,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5703 u117 117),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6808 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,Z7294,Z3675,Z3675⟩⟩,⟨⟨(R u12 Z765 12),(R Z5227 u93 93),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1794,Z6044,Z1794,Z1794⟩,⟨(R (R Z2743 u54 54) u61 61),Z6897,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3876,(R Z7492 u31 31),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4342 u91 91),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5431 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1995 7),Z6440,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7054,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4623,(R (R Z7844 u104 104) u116 116),(R u7 Z342 7)⟩,⟨(R Z1208 u20 20),(R (R Z5581 u93 93) u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6719,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z7220,Z3545,Z3545⟩⟩,⟨⟨Z623,(R Z4964 u91 91),Z623,Z623⟩,⟨(R (R Z1654 u94 94) u128 128),Z5821,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2586 u54 54),(R Z6842 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3739,Z7335,Z3739,Z3739⟩⟩,⟨⟨(R Z807 u76 76),(R Z5288 u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1826,Z6168,Z1826,Z1826⟩,⟨(R u63 Z2843 63),Z6917,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4074,(R (R Z7559 u104 104) u116 116),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4227,(R Z7604 u31 31),(R u1 Z17 1)⟩,⟨Z859,(R Z5328 u93 93),Z859,Z859⟩,⟨(R Z1868 u116 116),Z6248,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6968,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z269,(R (R Z4407 u93 93) u117 117),(R Z7767 u28 28),Z269⟩,⟨Z1088,(R Z5485 u91 91),Z1088,Z1088⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6524,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3352,Z7107,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),Z4662,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5636,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z6755 u31 31),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3594,(R Z7256 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z680,Z5036,Z680,Z680⟩,⟨Z1706,(R Z5858 u117 117),Z1706,Z1706⟩,⟨Z2655,Z6863,Z2655,Z2655⟩,⟨Z3808,(R Z7435 u31 31),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4266,(R Z7657 u31 31),(R u65 Z34 65)⟩,⟨(R u84 Z905 84),Z5361,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1922 u117 117),(R Z6312 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2959 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4483,(R (R Z7792 u31 31) u116 116),(R u7 Z310 7)⟩,⟨(R Z1128 u94 94),(R Z5513 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u43 Z2196 43),(R Z6577 u31 31),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3434,Z7155,Z3434,Z3434⟩⟩,⟨⟨(R Z487 u76 76),(R Z4696 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z5687,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6782,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3645,Z7277,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z736 71),Z5201,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1753 106),Z5988,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2674,Z6885,Z2674,Z2674⟩,⟨Z3854,(R Z7463 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4304,(R (R Z7703 u31 31) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R Z5408 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6396 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7039,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4531,Z7822,(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z5562 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2260 12),Z6661,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3500,Z7196,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z559 12),Z4934,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),Z5736,(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6816 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R Z7298 u31 31),Z3690,Z3690⟩⟩,⟨⟨Z774,Z5239,Z774,Z774⟩,⟨Z1814,Z6060,Z1814,Z1814⟩,⟨(R u126 Z2813 126),Z6901,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3880,(R Z7510 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4351 u91 91),(R (R Z7743 u28 28) u104 104),(R u84 Z183 84)⟩,⟨Z1023,(R (R Z5439 u91 91) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z6456 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z7059 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z362 71),Z4631,Z7850,(R u71 Z362 71)⟩,⟨Z1217,Z5590,Z1217,Z1217⟩,⟨Z2332,Z6725,Z2332,Z2332⟩,⟨Z3550,Z7227,Z3550,Z3550⟩⟩,⟨⟨Z632,Z4983,Z632,Z632⟩,⟨Z1659,(R Z5828 u117 117),Z1659,Z1659⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z6846 u28 28) u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3762,Z7340,Z3762,Z3762⟩⟩,⟨⟨Z811,Z5293,Z811,Z811⟩,⟨Z1830,Z6184,Z1830,Z1830⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6922 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4100,Z7577,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4235,Z7622,(R u65 Z21 65)⟩,⟨Z882,(R Z5338 u93 93),Z882,Z882⟩,⟨Z1876,Z6264,Z1876,Z1876⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6975,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z290,(R Z4415 u93 93),(R Z7773 u31 31),Z290⟩,⟨Z1103,(R Z5492 u91 91),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6541 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z7118 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z440,Z4667,Z440,Z440⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5643 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2449 u107 107),(R Z6759 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3614,(R Z7262 u31 31),Z3614,Z3614⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5040,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1734 u42 42),Z5866,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,(R Z6867 u116 116),Z2659,Z2659⟩,⟨Z3824,(R (R Z7444 u28 28) u31 31),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4284,Z7672,(R u1 Z39 1)⟩,⟨Z909,Z5390,Z909,Z909⟩,⟨Z1928,Z6328,Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R Z7003 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4491,(R Z7798 u104 104),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5526 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2207 43),(R (R Z6593 u31 31) u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3445,Z7171,Z3445,Z3445⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4703,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u84 Z1431 84),Z5693,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6786,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3656,(R (R Z7285 u104 104) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z745 71),Z5206,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1758 106),Z6008,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2683,Z6889,Z2683,Z2683⟩,⟨Z3861,(R Z7472 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4316 u91 91) u93 93),Z7729,Z88⟩,⟨(R u84 Z1002 84),(R Z5413 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1977,(R Z6409 u28 28),Z1977,Z1977⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7043 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z334,(R Z4539 u117 117),Z7827,Z334⟩,⟨Z1191,(R Z5567 u93 93),Z1191,Z1191⟩,⟨(R u106 Z2280 106),(R Z6680 u104 104),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3517,(R Z7200 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4945,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1606,Z5744,Z1606,Z1606⟩,⟨Z2560,Z6822,Z2560,Z2560⟩,⟨Z3716,Z7309,Z3716,Z3716⟩⟩,⟨⟨Z787,Z5252,Z787,Z787⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨(R Z2821 u117 117),(R Z6907 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3884,(R Z7530 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4361 u91 91),(R Z7748 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5447 u91 91),Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z6468,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3324,Z7071,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z368 71),Z4639,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1223,(R Z5594 u117 117),Z1223,Z1223⟩,⟨(R Z2342 u110 110),Z6737,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3566,Z7234,Z3566,Z3566⟩⟩,⟨⟨(R Z650 u93 93),Z4989,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1674 1),Z5835,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,(R Z6850 u31 31),Z2613,Z2613⟩,⟨Z3778,(R (R Z7357 u28 28) u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z821 1),Z5301,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1835,(R Z6196 u28 28),Z1835,Z1835⟩,⟨(R Z2876 u127 127),Z6934,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4116,(R Z7590 u28 28),Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4200 u93 93),(R (R Z7595 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z5308 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1840,(R Z6216 u104 104),Z1840,Z1840⟩,⟨Z2888,Z6947,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4372 u93 93),(R (R Z7754 u28 28) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5452 u91 91),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2052,Z6492,Z2052,Z2052⟩,⟨Z3331,Z7076,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z402 1),Z4651,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1228,Z5626,Z1228,Z1228⟩,⟨Z2401,(R Z6746 u116 116),Z2401,Z2401⟩,⟨Z3574,(R (R Z7248 u28 28) u31 31),Z3574,Z3574⟩⟩,⟨⟨Z657,Z5009,Z657,Z657⟩,⟨(R u65 Z1694 65),Z5845,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,(R Z6855 u31 31),Z2626,Z2626⟩,⟨Z3789,Z7380,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4245,(R (R Z7643 u28 28) u31 31),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),Z5350,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1897,Z6284,Z1897,Z1897⟩,⟨(R u57 Z2947 57),Z6981,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z296,Z4443,(R (R Z7780 u31 31) u116 116),Z296⟩,⟨Z1114,(R (R Z5499 u91 91) u117 117),Z1114,Z1114⟩,⟨(R u106 Z2177 106),(R Z6556 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3382,(R (R Z7132 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z472,Z4683,Z472,Z472⟩,⟨Z1317,Z5650,Z1317,Z1317⟩,⟨Z2454,Z6767,Z2454,Z2454⟩,⟨Z3620,Z7268,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z707 7),Z5049,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1740 106),Z5960,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2664 u116 116),(R Z6875 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3829,(R (R Z7451 u28 28) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4292,(R Z7693 u28 28),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z5397,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6352,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z7019,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4502,(R Z7806 u116 116),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5535 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z6632,Z2242,Z2242⟩,⟨Z3458,Z7189,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z547 12),(R Z4715 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1464,Z5699,Z1464,Z1464⟩,⟨(R u57 Z2509 57),Z6795,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,Z7291,Z3670,Z3670⟩⟩,⟨⟨Z754,(R (R Z5218 u91 91) u117 117),Z754,Z754⟩,⟨Z1771,Z6029,Z1771,Z1771⟩,⟨Z2735,Z6894,Z2735,Z2735⟩,⟨Z3873,(R Z7486 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4323 u91 91),(R (R (R Z7736 u28 28) u31 31) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1990 7),Z6428,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7049,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4548,(R (R Z7835 u104 104) u116 116),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),(R (R Z5577 u93 93) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2310,Z6708,Z2310,Z2310⟩,⟨Z3531,Z7212,Z3531,Z3531⟩⟩,⟨⟨Z609,(R Z4958 u91 91),Z609,Z609⟩,⟨Z1638,Z5818,Z1638,Z1638⟩,⟨(R Z2581 u54 54),(R (R Z6839 u28 28) u31 31),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3735,Z7332,Z3735,Z3735⟩⟩,⟨⟨Z804,Z5266,Z804,Z804⟩,⟨Z1823,Z6124,Z1823,Z1823⟩,⟨(R u63 Z2836 63),Z6914,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4060,(R (R Z7537 u31 31) u116 116),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4221,(R Z7601 u31 31),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z5320 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z6236,Z1859,Z1859⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6961 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z265,(R Z4399 u93 93),(R Z7763 u28 28),Z265⟩,⟨Z1077,(R Z5482 u91 91),Z1077,Z1077⟩,⟨Z2056,Z6508,Z2056,Z2056⟩,⟨Z3339,Z7083,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),Z4656,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),Z5630,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2408 43),Z6752,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3589,(R Z7253 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5031,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5854,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u59 59),Z6859,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3803,(R Z7413 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4254 u91 91),(R Z7653 u31 31),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z5358,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1919,Z6300,Z1919,Z1919⟩,⟨(R u121 Z2956 121),(R (R Z6992 u28 28) u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4462,(R (R Z7788 u31 31) u104 104),(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R (R Z5504 u91 91) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6568 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3388,(R (R Z7143 u31 31) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u106 Z484 106),Z4687,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5681,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2472,Z6772,Z2472,Z2472⟩,⟨Z3641,Z7274,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z720 7),Z5196,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1749 106),Z5976,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2669,(R Z6881 u116 116),Z2669,Z2669⟩,⟨Z3835,(R (R Z7459 u31 31) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4299 u117 117),(R Z7699 u31 31),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R Z5404 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1960,Z6376,Z1960,Z1960⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z7035,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4508,(R Z7813 u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z5559 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2250 43),(R Z6648 u116 116),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3489,(R Z7193 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z553 12),Z4926,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5705,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),(R Z6809 u31 31),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3677,Z7295,Z3677,Z3677⟩⟩,⟨⟨(R u12 Z770 12),(R Z5228 u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1797,Z6048,Z1797,Z1797⟩,⟨(R (R Z2744 u54 54) u61 61),Z6898,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3877,(R Z7502 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z141,(R Z4343 u91 91),(R (R Z7740 u28 28) u31 31),Z141⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5432 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1996 7),(R Z6444 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z7056,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4624,(R Z7845 u104 104),(R u7 Z343 7)⟩,⟨(R u84 Z1209 84),(R (R Z5582 u93 93) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6720,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,Z7223,Z3546,Z3546⟩⟩,⟨⟨Z625,(R Z4971 u93 93),Z625,Z625⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5824 u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2596,(R (R Z6843 u28 28) u104 104),Z2596,Z2596⟩,⟨Z3756,Z7336,Z3756,Z3756⟩⟩,⟨⟨Z808,Z5289,Z808,Z808⟩,⟨Z1827,Z6172,Z1827,Z1827⟩,⟨Z2848,Z6918,Z2848,Z2848⟩,⟨Z4092,(R Z7568 u28 28),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4228,Z7612,(R u1 Z18 1)⟩,⟨Z864,(R Z5332 u93 93),Z864,Z864⟩,⟨(R (R Z1869 u104 104) u116 116),Z6252,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6972 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z270,(R (R Z4408 u93 93) u117 117),(R (R Z7768 u28 28) u116 116),Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5486 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6528 u116 116),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3353,(R Z7108 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),Z4663,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5639 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 (R u43 Z2420 43) 63),Z6756,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z3595,(R Z7258 u31 31),Z3595,Z3595⟩⟩,⟨⟨Z683,Z5037,Z683,Z683⟩,⟨Z1712,Z5860,Z1712,Z1712⟩,⟨Z2656,(R Z6864 u104 104),Z2656,Z2656⟩,⟨Z3809,(R Z7439 u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z35,Z4267,(R (R Z7658 u31 31) u116 116),Z35⟩,⟨(R u84 Z906 84),Z5368,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1923 u117 117),(R Z6313 u31 31),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2960 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z313 7),Z4484,(R (R Z7794 u31 31) u116 116),(R u7 Z313 7)⟩,⟨Z1129,(R Z5514 u93 93),Z1129,Z1129⟩,⟨(R u43 Z2198 43),(R Z6580 u31 31),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3437,(R Z7156 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z493,Z4699,Z493,Z493⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z5688,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z1364 u28 28) u31 31) u59 59)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6783 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3649,(R Z7278 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z739 71),Z5202,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1754,(R Z5992 u28 28),Z1754,Z1754⟩,⟨Z2677,Z6886,Z2677,Z2677⟩,⟨Z3858,(R Z7466 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4306,(R Z7723 u104 104),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),Z5409,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6400,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7040,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4532,(R Z7823 u104 104),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z5563 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2261 12),Z6664,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3501,(R Z7197 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z561 12),Z4935,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5738,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z6817,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,Z7300,Z3691,Z3691⟩⟩,⟨⟨(R u12 Z775 12),Z5241,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1815 u107 107),(R Z6064 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2815 126),Z6903,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3881,(R Z7513 u31 31),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4356 u91 91) u117 117),(R Z7745 u28 28),(R u84 Z186 84)⟩,⟨Z1032,(R Z5441 u91 91),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R Z6457 u31 31),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3320,Z7061,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z363 71),Z4632,(R Z7851 u116 116),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5591,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2334,(R Z6729 u116 116),Z2334,Z2334⟩,⟨Z3551,(R Z7228 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R Z646 u93 93),Z4984,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1663 1),Z5829,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6847 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3763,Z7342,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z814 1),Z5295,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6188,Z1831,Z1831⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6923 u31 31),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4103,(R Z7578 u28 28),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4236,(R Z7624 u104 104),(R u65 Z22 65)⟩,⟨Z884,Z5340,Z884,Z884⟩,⟨Z1879,Z6268,Z1879,Z1879⟩,⟨(R u57 Z2935 57),Z6976,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z292,(R Z4416 u93 93),(R (R Z7774 u31 31) u116 116),Z292⟩,⟨Z1105,(R Z5494 u91 91),Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z6544 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R Z7119 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z443 12),Z4668,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5644,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6760,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3615,(R (R Z7263 u31 31) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5042,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1735,(R Z5869 u117 117),Z1735,Z1735⟩,⟨(R Z2660 u116 116),Z6868,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3825,(R Z7445 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4286,(R Z7673 u104 104),(R u1 Z40 1)⟩,⟨Z910,Z5391,Z910,Z910⟩,⟨Z1931,(R Z6332 u104 104),Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7006 u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z4494,Z7799,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5527 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u43 Z2210 43) u59 59),(R (R Z6596 u31 31) u116 116),(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3446,Z7173,Z3446,Z3446⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4704,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1433,(R Z5694 u117 117),Z1433,Z1433⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6788 u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3660,(R Z7286 u104 104),Z3660,Z3660⟩⟩,⟨⟨(R u71 Z746 71),(R Z5210 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,(R Z6012 u104 104),Z1761,Z1761⟩,⟨(R Z2689 u20 20),Z6890,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3862,(R (R Z7481 u104 104) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4318 u91 91),(R Z7730 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),Z5415,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1981 7),(R Z6412 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7044 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4540 u117 117),(R Z7828 u116 116),(R u7 Z335 7)⟩,⟨Z1197,(R (R Z5568 u93 93) u117 117),Z1197,Z1197⟩,⟨(R u106 Z2282 106),(R (R Z6684 u104 104) u116 116),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3519,Z7203,Z3519,Z3519⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4949,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5745,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2563,Z6823,Z2563,Z2563⟩,⟨Z3718,(R Z7322 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z794,Z5253,Z794,Z794⟩,⟨Z1819,(R Z6081 u104 104),Z1819,Z1819⟩,⟨Z2825,Z6909,Z2825,Z2825⟩,⟨Z3885,(R Z7532 u31 31),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4362 u91 91),(R (R Z7749 u28 28) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5448 u91 91),Z1046,Z1046⟩,⟨Z2041,Z6472,Z2041,Z2041⟩,⟨Z3325,(R Z7072 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z386 u104 104),Z4640,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1224,Z5595,Z1224,Z1224⟩,⟨(R Z2344 u110 110),(R Z6738 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3568,Z7235,Z3568,Z3568⟩⟩,⟨⟨(R Z651 u93 93),Z4995,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1677 1),(R Z5839 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2614,(R (R Z6851 u31 31) u104 104),Z2614,Z2614⟩,⟨Z3780,(R Z7359 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),(R Z5303 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,(R Z6200 u31 31),Z1836,Z1836⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6936 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4191,(R Z7591 u28 28),Z4191,Z4191⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33161 ok33161)
