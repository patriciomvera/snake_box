import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36461 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105960) (lf 7674566193072293806102) (lf 90117)) (node (lf 12013887651) (lf 123159932829786) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323595) (lf 1008906378532274230) (lf 130306155323595) (lf 130306155323595)) (node (lf 1126035161941164210) (lf 1130534362850115672) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1155211) (lf 123154631229480) (lf 936849887898239002) (lf 1155211)) (node (lf 1062944631225090188) (lf 918820093004709916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641470535) (lf 136347495612488) (lf 52232641470535) (lf 52232641470535)) (node (lf 3318163) (lf 101166075904008) (lf 3318163) (lf 3318163))) (node (node (lf 3422773267) (lf 9328836680) (lf 1044942876695887908) (lf 3422773267)) (node (lf 12886417590) (lf 123151745466408) (lf 12886417590) (lf 12886417590)) (node (lf 140752589619408) (lf 138002265882632) (lf 140752589619408) (lf 140752589619408)) (node (lf 3211569) (lf 8781316788803793485836) (lf 3211569) (lf 3211569))) (node (node (lf 103914386186389) (lf 11543429164) (lf 972885284000301124) (lf 103914386186389)) (node (lf 55530505150531) (lf 1026915280154820652) (lf 55530505150531) (lf 55530505150531)) (node (lf 61030076604459) (lf 1130494776672829472) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 6124994653782087483412) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597573) (lf 589831) (lf 828755799991205910) (lf 1597573)) (node (lf 1026915284114751620) (lf 819740897712603164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 1116998268757737530) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 909804095508938760) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552966797) (lf 94567328989228) (lf 7969741125347505913888) (lf 112711552966797)) (node (lf 385065) (lf 864785690750451752) (lf 385065) (lf 385065)) (node (lf 52233044189259) (lf 8412697194487219961932) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260685) (lf 127554757672968) (lf 3260685) (lf 3260685))) (node (node (lf 85771907383428) (lf 7114244107) (lf 1071984265669754916) (lf 85771907383428)) (node (lf 105565801250972) (lf 981879282806980652) (lf 105565801250972) (lf 105565801250972)) (node (lf 1876069) (lf 138001058463756) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 7231817308207136849932) (lf 3473723) (lf 3473723))) (node (node (lf 2080595991) (lf 868404) (lf 118759604600920) (lf 2080595991)) (node (lf 56630687883331) (lf 112155286896692) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315497005) (lf 1130496976098770982) (lf 7315497005) (lf 7315497005)) (node (lf 3457383) (lf 720657310548230164) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 15435874315) (lf 936831191234428950) (lf 4630585349)) (node (lf 2751782949) (lf 918820090991247388) (lf 2751782949) (lf 2751782949)) (node (lf 5436448841) (lf 1035947767908483130) (lf 5436448841) (lf 5436448841)) (node (lf 1153058410315186392) (lf 693636807732150280) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 81605370723245044590002182) (lf 125351036878859) (lf 7969903254934091546656) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 123151745187880) (lf 12282388643) (lf 12282388643)) (node (lf 1126020317460381850) (lf 8412724223781565628506) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277079) (lf 972885277557686280) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 125351439925259) (lf 7969876236634862157862) (lf 50031738724379)) (node (lf 105565935550622) (lf 94565114003500) (lf 105565935550622) (lf 105565935550622)) (node (lf 1044961022799544484) (lf 1130517865612050452) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3342661) (lf 747674508655378444) (lf 3342661) (lf 3342661))) (node (node (lf 53330676293661) (lf 15301640250) (lf 972885277557702724) (lf 53330676293661)) (node (lf 12101460473106039095364) (lf 1117012562409111604) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7449960527) (lf 138000118562858) (lf 7449960527) (lf 7449960527)) (node (lf 3252619) (lf 855765297758978068) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 94560953106439) (lf 738675005982015514) (lf 188423)) (node (lf 3020251149) (lf 8412580074508629049372) (lf 3020251149) (lf 3020251149)) (node (lf 1794259) (lf 8412697187890150195264) (lf 1794259) (lf 1794259)) (node (lf 7986864191) (lf 855768595756695560) (lf 7986864191) (lf 7986864191))) (node (node (lf 2214731785) (lf 125351036928007) (lf 7453250307880231714852) (lf 2214731785)) (node (lf 105015777091751) (lf 918839882200645672) (lf 105015777091751) (lf 105015777091751)) (node (lf 105784551419033653416149022) (lf 16845283422) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326241) (lf 130857453862920) (lf 3326241) (lf 3326241))) (node (node (lf 1286173) (lf 11543085096) (lf 909828291207708714) (lf 1286173)) (node (lf 1153027620231119008) (lf 8265060173910305767468) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 135805726941351) (lf 1130534358420930582) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457357) (lf 127555697999884) (lf 3457357) (lf 3457357))) (node (node (lf 1008911880453062800) (lf 15301640264) (lf 118753564753990) (lf 1008911880453062800)) (node (lf 1679437) (lf 8486367065097252634678) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 138004280098878) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 127553281703956) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548871) (lf 11543085067) (lf 6125057705276382412822) (lf 548871)) (node (lf 55528894275619) (lf 136354072559706) (lf 55528894275619) (lf 55528894275619)) (node (lf 130306155323589) (lf 981884781439172662) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 138004683096174) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 94567328546860) (lf 1044942876024799258) (lf 1155085)) (node (lf 385067) (lf 85769021210652) (lf 385067) (lf 385067)) (node (lf 65426780905495) (lf 119853881704520) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 972867685371379720) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 1008918475777507404) (lf 90166262284324) (lf 12013707411)) (node (lf 136352328261814) (lf 119853881704488) (lf 136352328261814) (lf 136352328261814)) (node (lf 1153045214162190496) (lf 16845094920) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3375413) (lf 828744804203675660) (lf 3375413) (lf 3375413))) (node (node (lf 103914654638221) (lf 126455380754476) (lf 111063023042630) (lf 103914654638221)) (node (lf 125907840311491) (lf 100061329932340) (lf 125907840311491) (lf 125907840311491)) (node (lf 13355938164705535279146) (lf 1130514567882424352) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408225) (lf 7969669061156398088212) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597575) (lf 13691314252) (lf 936849887629803542) (lf 1597575)) (node (lf 56628540153895) (lf 1008892084880736284) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 7114129466) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161204) (lf 127552744161288) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7527046286980976582794) (lf 9328607284) (lf 101165807747104) (lf 7527046286980976582794)) (node (lf 368681) (lf 981879282806915112) (lf 368681) (lf 368681)) (node (lf 52232909905947) (lf 8412724216084984234060) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 111063023042568) (lf 3211535) (lf 3211535))) (node (node (lf 10256632915856606773254) (lf 1008926169741606923) (lf 101166210400294) (lf 10256632915856606773254)) (node (lf 4362592311) (lf 819749695013699628) (lf 4362592311) (lf 4362592311)) (node (lf 107598678076771388835266596) (lf 1130517865075179532) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244351) (lf 8781343810401557757964) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 12214403126) (lf 130857454469230) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 125351037042740) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307430383788) (lf 1130511269750145062) (lf 130307430383788) (lf 130307430383788)) (node (lf 3457387) (lf 1044925283435839508) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 16644104312) (lf 7674755344256643710998) (lf 2483200005)) (node (lf 1333088032240467976) (lf 7527091322972686172188) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436416017) (lf 123152416636986) (lf 5436416017) (lf 5436416017)) (node (lf 1153058409375531192) (lf 765694402843820040) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1695889) (lf 100064886964278) (lf 1044949473497317408) (lf 1695889)) (node (lf 1387172460461703204) (lf 100060390408232) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321741) (lf 9150612001129799385178) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 114354578571272) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 94568469331996) (lf 972868784883286054) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 8265006130714777223212) (lf 175926223028256) (lf 175926223028256)) (node (lf 56631493189671) (lf 1130491477466808342) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 828755799320117260) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207516225552) (lf 112163071557696) (lf 7969930296323065118788) (lf 10625756967207516225552)) (node (lf 58829979623499) (lf 125351439925300) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 16845832262) (lf 16040902862) (lf 16040902862)) (node (lf 3449251) (lf 909808493555925012) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 3489988619) (lf 747682205236772890) (lf 1368199)) (node (lf 59926403964941) (lf 85767678918684) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569875) (lf 1026926275271098432) (lf 14698569875) (lf 14698569875)) (node (lf 210014640652350) (lf 738678302235164680) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5436088337) (lf 918839886160166976) (lf 882806693040783396) (lf 5436088337)) (node (lf 135802102669479) (lf 1026926274868150312) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690018337) (lf 82471224000520) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 589864) (lf 1071957877793341482) (lf 15944730714125)) (node (lf 5033730115) (lf 1008900880974135340) (lf 5033730115) (lf 5033730115)) (node (lf 1108013067185963174) (lf 765696606900404250) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244369) (lf 909804095509413900) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 13690912844) (lf 1044949476315889738) (lf 2886000675)) (node (lf 51132458688581) (lf 100061330079798) (lf 51132458688581) (lf 51132458688581)) (node (lf 679987) (lf 138002265882694) (lf 679987) (lf 679987)) (node (lf 3441023) (lf 828747003898052630) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 12214919222) (lf 738672808569372694) (lf 286739)) (node (lf 55528894341157) (lf 136354475212896) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027697860) (lf 1026920777712959542) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147447) (lf 720652908340805640) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000833945388945089052676) (lf 918828891043889196) (lf 936833391197290522) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 981870487788011548) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1117018059967332424) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 882796790993436680) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 119855827861590) (lf 1044946175230820388) (lf 14161207443)) (node (lf 32439015923739) (lf 123152416636968) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778806339) (lf 666609718516678668) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 7674521151578461880332) (lf 3522869) (lf 3522869))) (node (node (lf 846764701413228684) (lf 12885426228) (lf 15570763846) (lf 846764701413228684)) (node (lf 125907840311429) (lf 4832313396) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742821) (lf 1130494776941264932) (lf 7315742821) (lf 7315742821)) (node (lf 3375461) (lf 828747003763834900) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335443) (lf 14630469639) (lf 1071957876451164182) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 774704901304713244) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040730831) (lf 1026932871938015290) (lf 16040730831) (lf 16040730831)) (node (lf 141303956299961) (lf 747678904554258440) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 385041) (lf 112155286732811) (lf 127555698163744) (lf 385041)) (node (lf 335889) (lf 94565113888808) (lf 335889) (lf 335889)) (node (lf 12765570287955625000986) (lf 1035940071595622476) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326223) (lf 15570763784) (lf 3326223) (lf 3326223))) (node (node (lf 100615985488019) (lf 1026940571136852058) (lf 101166210596902) (lf 100615985488019)) (node (lf 4228341815) (lf 8412535047308448284716) (lf 4228341815) (lf 4228341815)) (node (lf 130307497681093) (lf 1130488178797658132) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408193) (lf 720652910891106316) (lf 3408193) (lf 3408193))) (node (node (lf 12819112095) (lf 125356540198966) (lf 127556100079678) (lf 12819112095)) (node (lf 40136939708425) (lf 1008918473160097844) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960527) (lf 137999850127398) (lf 7449960527) (lf 7449960527)) (node (lf 3375473) (lf 7969741118750436147220) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074117765) (lf 85765799510027) (lf 972859989193064470) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 819740901202378780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329751244) (lf 105558888218688) (lf 123159329751244) (lf 123159329751244)) (node (lf 2105595) (lf 909809593067159560) (lf 2105595) (lf 2105595))) (node (node (lf 1695879) (lf 105557411708939) (lf 828753601907441700) (lf 1695879)) (node (lf 1499191) (lf 100062672109608) (lf 1499191) (lf 1499191)) (node (lf 6510338139) (lf 1026943867457142880) (lf 6510338139) (lf 6510338139)) (node (lf 3326235) (lf 127556905418760) (lf 3326235) (lf 3326235))) (node (node (lf 87421711769747) (lf 10469572636) (lf 7969930279830390702118) (lf 87421711769747)) (node (lf 141300197744825) (lf 9150449846254446313516) (lf 141300197744825) (lf 141300197744825)) (node (lf 13208400242012121219110) (lf 138001058545686) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 765688908775505932) (lf 3162443) (lf 3162443))) (node (node (lf 106113677893777) (lf 125357211287616) (lf 1044953873959813188) (lf 106113677893777)) (node (lf 99740291233317385855918090) (lf 981884780365168694) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449976913) (lf 138003206307928) (lf 7449976913) (lf 7449976913)) (node (lf 3187075) (lf 127553281507348) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205138888510980100) (lf 105562176487464) (lf 7231889373497756303386) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1035913683047874588) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564237461) (lf 1035940071326974024) (lf 14564237461) (lf 14564237461)) (node (lf 17248821441) (lf 87965628104712) (lf 17248821441) (lf 17248821441))) (node (node (lf 14027071633) (lf 981890277923356679) (lf 972878685588357156) (lf 14027071633)) (node (lf 105015642742935) (lf 112155286896680) (lf 105015642742935) (lf 105015642742935)) (node (lf 12986944728738600517664) (lf 137999715434504) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457321) (lf 7010429357724455305228) (lf 3457321) (lf 3457321))) (node (node (lf 51129505521685) (lf 15033172008) (lf 936853188446388286) (lf 51129505521685)) (node (lf 5570650179) (lf 1116987273641639980) (lf 5570650179) (lf 5570650179)) (node (lf 136355080093924) (lf 1130511268944838682) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227993) (lf 7969903243938975268876) (lf 3227993) (lf 3227993))) (node (node (lf 6644129827) (lf 13691076684) (lf 1044953874765119568) (lf 6644129827)) (node (lf 44535388872717) (lf 100062672257078) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 138004682096710) (lf 2023635) (lf 2023635)) (node (lf 1105931) (lf 7674539171474529533974) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 1106053) (lf 475147) (lf 747680006213517334) (lf 1106053)) (node (lf 94569074278532) (lf 136354877866086) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 981890277923356730) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 101164465094664) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552868493) (lf 981879286095626284) (lf 1044925284241145888) (lf 112711552868493)) (node (lf 7449468967) (lf 1035913683316555804) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956297302) (lf 1008918473160179788) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3326217) (lf 91265773649928) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 123154631229526) (lf 972867685774458916) (lf 1220629)) (node (lf 1414162721943142426) (lf 864785690750517292) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 1130491476795719692) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 6125012663782550487052) (lf 3522871) (lf 3522871))) (node (node (lf 2214846491) (lf 14630469684) (lf 127556906319946) (lf 2214846491)) (node (lf 56629748359235) (lf 981890277923356724) (lf 56629748359235) (lf 56629748359235)) (node (lf 893005) (lf 1130514568150859812) (lf 893005) (lf 893005)) (node (lf 3506533) (lf 6125039689778361270292) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1089541) (lf 15033491552) (lf 7969876227838769135638) (lf 1089541)) (node (lf 126455045701766) (lf 8412490002516081475612) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535523156041) (lf 123151745466426) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303956185305) (lf 936830091722391560) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 253959) (lf 119855827861556) (lf 1044942876427452448) (lf 253959)) (node (lf 3691421747) (lf 4832264232) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 1117012562409111638) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 127556100014088) (lf 3277077) (lf 3277077))) (node (node (lf 100066162565254) (lf 1117012563684425818) (lf 7969849215037097885734) (lf 100066162565254)) (node (lf 106115691372703) (lf 918828887084318764) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474179749) (lf 1130496974890811412) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 7453223273088327909388) (lf 3547567) (lf 3547567))) (node (node (lf 855771900802187414) (lf 13690830906) (lf 1044953873557159998) (lf 855771900802187414)) (node (lf 48933703852101) (lf 119852807929908) (lf 48933703852101) (lf 48933703852101)) (node (lf 909391) (lf 1130507971483648042) (lf 909391) (lf 909391)) (node (lf 3482023) (lf 882806691967041556) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 85769020735495) (lf 828750302701420570) (lf 13221798021)) (node (lf 94569476931722) (lf 1026906483658801180) (lf 94569476931722) (lf 94569476931722)) (node (lf 123159329751184) (lf 8043699256020504772672) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105533) (lf 127553415331848) (lf 2105533) (lf 2105533))) (node (node (lf 1140957193) (lf 119855827861562) (lf 1044926384021225508) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 119852807700520) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087639) (lf 137998776573974) (lf 6376087639) (lf 6376087639)) (node (lf 3178785) (lf 1071971067906097160) (lf 3178785) (lf 3178785))) (node (node (lf 8043492070650799079562) (lf 125354795368476) (lf 1044953871946547238) (lf 8043492070650799079562)) (node (lf 869299194305118368) (lf 1035922479140896812) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 135805726957799) (lf 1130514567211335702) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293515) (lf 101164465569804) (lf 3293515) (lf 3293515))) (node (node (lf 1008894837821505680) (lf 13690830920) (lf 127556905418822) (lf 1008894837821505680)) (node (lf 927853687049044106) (lf 1116992771199549494) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974965) (lf 1130514569895690302) (lf 974965) (lf 974965)) (node (lf 3416479) (lf 7969930269934786052116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 112155286634507) (lf 855785094605422618) (lf 106507)) (node (lf 103915460010125) (lf 8043699236229295472668) (lf 103915460010125) (lf 103915460010125)) (node (lf 14497120404) (lf 123151745466440) (lf 14497120404) (lf 14497120404)) (node (lf 3219847) (lf 87967238717448) (lf 3219847) (lf 3219847))) (node (node (lf 3422724115) (lf 105562445267008) (lf 855774093852000292) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 1008918473160097832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345441489) (lf 138001460477960) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260715) (lf 7674512144379207122956) (lf 3260715) (lf 3260715))) (node (node (lf 88521223397525) (lf 16643981352) (lf 1071961177267748926) (lf 88521223397525)) (node (lf 15235326147) (lf 9150566939844758159404) (lf 15235326147) (lf 15235326147)) (node (lf 16644907236) (lf 137999044821018) (lf 16644907236) (lf 16644907236)) (node (lf 3391835) (lf 972854491634925580) (lf 3391835) (lf 3391835))) (node (node (lf 15235063971) (lf 15301640278) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114947084) (lf 8265060179407863906358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056371) (lf 114357061795920) (lf 2056371) (lf 2056371)) (node (lf 123154362793995) (lf 6125039690877872898070) (lf 123154362793995) (lf 123154362793995)))))) (node (node (node (node (node (lf 155653) (lf 327691) (lf 7969714098252183502870) (lf 155653)) (node (lf 15235113123) (lf 125358956118106) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 100062672371766) (lf 114912724082829) (lf 114912724082829)) (node (lf 991349) (lf 16846225502) (lf 991349) (lf 991349))) (node (node (lf 1269899) (lf 126450682626059) (lf 101165405290522) (lf 1269899)) (node (lf 1062952877763674252) (lf 981870486714236956) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 47834326425623) (lf 1008926169741606984) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 882795691481792520) (lf 3350935) (lf 3350935))) (node (node (lf 5570256915) (lf 112159246434380) (lf 909817289648947236) (lf 5570256915)) (node (lf 136352328261814) (lf 126450683002920) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709555343520) (lf 138002668584968) (lf 123709555343520) (lf 123709555343520)) (node (lf 3244337) (lf 5903633720499123699724) (lf 3244337) (lf 3244337))) (node (node (lf 103914386186381) (lf 119858310889516) (lf 107764488323140) (lf 103914386186381)) (node (lf 55530505183301) (lf 1035922479409578028) (lf 55530505183301) (lf 55530505183301)) (node (lf 58830516477995) (lf 1130496975696117792) (lf 58830516477995) (lf 58830516477995)) (node (lf 3318163) (lf 828744804740546580) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138823) (lf 1105992) (lf 855785094336987158) (lf 1138823)) (node (lf 125355869642884) (lf 864776894657396764) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 112155286896698) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 936825693675814920) (lf 16577781943) (lf 16577781943))) (node (node (lf 6346382602072256233604) (lf 1116987274916986924) (lf 1044926383752790048) (lf 6346382602072256233604)) (node (lf 532527) (lf 94562832187432) (lf 532527) (lf 532527)) (node (lf 52233044189211) (lf 8486484170782192386124) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293453) (lf 104465953177608) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 9329000534) (lf 828755801064947750) (lf 1237015)) (node (lf 1564735) (lf 1008900880973856812) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426180) (lf 1130507969470382092) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506491) (lf 693631313126834188) (lf 3506491) (lf 3506491))) (node (node (lf 4228112411) (lf 16643981364) (lf 127557845844056) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 5771952180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676941) (lf 101166210785318) (lf 15906676941) (lf 15906676941)) (node (lf 3359083) (lf 6125057704176870785044) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 15436177510) (lf 972859988790263830) (lf 1409392645)) (node (lf 22542605918217) (lf 981870486713958428) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223437) (lf 119853881704506) (lf 6510223437) (lf 6510223437)) (node (lf 1153058410315186360) (lf 720658405899026440) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1187979) (lf 7113965579) (lf 909815091967901728) (lf 1187979)) (node (lf 12282388627) (lf 125351036878888) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 1008926170412744794) (lf 6510321755) (lf 6510321755)) (node (lf 3293463) (lf 107758448312328) (lf 3293463) (lf 3293463))) (node (node (lf 50029859659795) (lf 136347495776267) (lf 882796792738512934) (lf 50029859659795)) (node (lf 12819284126) (lf 7527136367765052981292) (lf 12819284126) (lf 12819284126)) (node (lf 1062975421309026468) (lf 137998642167828) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162439) (lf 7453232280287582666764) (lf 3162439) (lf 3162439))) (node (node (lf 10625612834976808796176) (lf 868410) (lf 107758448328772) (lf 10625612834976808796176)) (node (lf 12101460469257547055112) (lf 1026943867054456884) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449927759) (lf 138004279935018) (lf 7449927759) (lf 7449927759)) (node (lf 3375481) (lf 882786895523250196) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 94567060045864) (lf 7969732114849716273178) (lf 319495)) (node (lf 7315234859) (lf 8486367050803601473564) (lf 7315234859) (lf 7315234859)) (node (lf 1728707) (lf 981890278997311552) (lf 1728707) (lf 1728707)) (node (lf 7986733119) (lf 909811792090447880) (lf 7986733119) (lf 7986733119))) (node (node (lf 139273) (lf 7114014731) (lf 7969759141945038684196) (lf 139273)) (node (lf 105015777091735) (lf 105558888153128) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 76973665779720) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 5534689831825006821388) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236565) (lf 426024) (lf 936849888971980842) (lf 18143888236565)) (node (lf 1153027620096901280) (lf 8412634126500250615852) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1108016365787996386) (lf 1130491477735243802) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490125) (lf 1071957875780075532) (lf 3490125) (lf 3490125))) (node (node (lf 1335331) (lf 15435874376) (lf 127557845057606) (lf 1335331)) (node (lf 44535388921925) (lf 864791191127326774) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 1130534361105285182) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 5903651740395191353366) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 11543863340) (lf 738672806958759958) (lf 155659)) (node (lf 29140078370853) (lf 125359358771296) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 8412724203990356328502) (lf 114912724033677) (lf 114912724033677)) (node (lf 991351) (lf 666609712007053320) (lf 991351) (lf 991351))) (node (node (lf 24740957921293) (lf 94567328596012) (lf 909811792090808346) (lf 24740957921293)) (node (lf 385063) (lf 8265123215508996046876) (lf 385063) (lf 385063)) (node (lf 103367511432038939215151174) (lf 1117012562409111624) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 90166262005768) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 1008918476045942860) (lf 127554355249188) (lf 14161191059)) (node (lf 16644571321) (lf 1117012562409111592) (lf 16644571321) (lf 16644571321)) (node (lf 1859683) (lf 15570214920) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 7231799293808627335180) (lf 3391797) (lf 3391797))) (node (node (lf 103914386137229) (lf 11543593004) (lf 114361557975110) (lf 103914386137229)) (node (lf 15369543875) (lf 981884780365135924) (lf 15369543875) (lf 15369543875)) (node (lf 13355929156955920744490) (lf 1130517866417356832) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3440993) (lf 675621314274443284) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1204363) (lf 1106006) (lf 972878684648833046) (lf 1204363)) (node (lf 30239724199971) (lf 1026906483658653724) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731143) (lf 136347495497786) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 675621309442588680) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046286980775231620) (lf 105557411659787) (lf 936849888300892192) (lf 7527046286980775231620)) (node (lf 532525) (lf 1008900880973791272) (lf 532525) (lf 532525)) (node (lf 52232909840411) (lf 1008918473831350348) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 114361557975048) (lf 3244303) (lf 3244303))) (node (node (lf 10256777031044682629126) (lf 1008926172627337306) (lf 909828290939273254) (lf 10256777031044682629126)) (node (lf 4362592303) (lf 7527091331768779194412) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418382180388) (lf 137998105296908) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277119) (lf 6125039685380314759180) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 12214517814) (lf 7969876249829001691198) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 136347495497780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 137999849930790) (lf 1957999) (lf 1957999)) (node (lf 3506539) (lf 828753600833699860) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630683653) (lf 85771235426332) (lf 7969930271034297679894) (lf 4630683653)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 125351439925306) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056411) (lf 101165136265224) (lf 2056411) (lf 2056411))) (node (node (lf 1302667) (lf 981884783653765174) (lf 972865486751203360) (lf 1302667)) (node (lf 1387172460461703188) (lf 918834384642424872) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321693) (lf 1035947768177016922) (lf 6510321693) (lf 6510321693)) (node (lf 3244315) (lf 118753161953288) (lf 3244315) (lf 3244315))) (node (node (lf 85232590831888008332066826) (lf 100066027552796) (lf 91265773912102) (lf 85232590831888008332066826)) (node (lf 106115691421881) (lf 8412580083304722071596) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 1130493676490096662) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 7010528436916257636364) (lf 3342663) (lf 3342663))) (node (node (lf 106113677910173) (lf 12885606464) (lf 936856480941473860) (lf 106113677910173)) (node (lf 58829979607107) (lf 100060390441014) (lf 58829979607107) (lf 58829979607107)) (node (lf 1958094) (lf 138002266783818) (lf 1958094) (lf 1958094)) (node (lf 3473785) (lf 936830091722801172) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40134925950981) (lf 9328558120) (lf 7969741122048971030554) (lf 40134925950981)) (node (lf 3020201997) (lf 981870486714122268) (lf 3020201997) (lf 3020201997)) (node (lf 14564352197) (lf 112155958018120) (lf 14564352197) (lf 14564352197)) (node (lf 210014640521278) (lf 747685501624123400) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 663569) (lf 918839882200645643) (lf 101166076182564) (lf 663569)) (node (lf 105015642841255) (lf 1035933474257109032) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332689952801) (lf 137998775795720) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 6124985642184786214924) (lf 3227943) (lf 3227943))) (node (node (lf 51129237069845) (lf 13690830888) (lf 882798990151155754) (lf 51129237069845)) (node (lf 5033746499) (lf 1026915279752052780) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365787996326) (lf 1130496975293464602) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342673) (lf 936825693676290060) (lf 3342673) (lf 3342673))) (node (node (lf 3422871587) (lf 119860458373196) (lf 972888576495386698) (lf 3422871587)) (node (lf 42336231399437) (lf 981884780365283382) (lf 42336231399437) (lf 42336231399437)) (node (lf 13651122103079349665842) (lf 138002668585030) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3473791) (lf 7010456384819777716246) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548883) (lf 12214951990) (lf 1044925283570057238) (lf 548883)) (node (lf 88255274378863047984037892) (lf 126459138850916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062963875027697804) (lf 105557948629050) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974951) (lf 738667307118723080) (lf 974951) (lf 974951))) (node (node (lf 81000834017446539126980612) (lf 94567060389932) (lf 1044949473094664218) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 8412724189696705167388) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 126450951569480) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 91264163037192) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 119856096297046) (lf 7969930278730879074340) (lf 12013756563)) (node (lf 1414164371814629418) (lf 126450951569448) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 1130484879725854732) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 7969669056758351577100) (lf 3359031) (lf 3359031))) (node (node (lf 846763051944411276) (lf 589876) (lf 130854232637510) (lf 846763051944411276)) (node (lf 15369543813) (lf 119852807700532) (lf 15369543813) (lf 15369543813)) (node (lf 7315742797) (lf 1130496975964553252) (lf 7315742797) (lf 7315742797)) (node (lf 3391845) (lf 7231817312605183361044) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597587) (lf 14630838362) (lf 855766398881218582) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 7527046286976412385308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 1035940071326974010) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456473) (lf 101165002031112) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 253963) (lf 112159514787892) (lf 882793492593016864) (lf 253963)) (node (lf 532497) (lf 1116987273641295912) (lf 532497) (lf 532497)) (node (lf 12765570287955624935450) (lf 1026940568519524438) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178773) (lf 130854232637448) (lf 3178773) (lf 3178773))) (node (node (lf 819742003734659206) (lf 119853881704459) (lf 127555698212902) (lf 819742003734659206)) (node (lf 4228341807) (lf 819749697295401004) (lf 4228341807) (lf 4228341807)) (node (lf 125909316706469) (lf 1130491477332590612) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 7969714092754625363980) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 12214681654) (lf 7969930293024530235454) (lf 10671579287)) (node (lf 48933703852103) (lf 1026932871938015284) (lf 48933703852103) (lf 48933703852103)) (node (lf 909415) (lf 138004279902246) (lf 909415) (lf 909415)) (node (lf 3408241) (lf 747678908312502292) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221601413) (lf 864776894657298443) (lf 1044953870872805398) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 918820090991296540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1008921229322190992) (lf 1026926274868215872) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056429) (lf 936831191234035720) (lf 2056429) (lf 2056429))) (node (node (lf 1695903) (lf 4832313355) (lf 747687702794911780) (lf 1695903)) (node (lf 30239992635415) (lf 105557411708968) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690001999) (lf 1035951066711900256) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375389) (lf 972891874627551240) (lf 3375389) (lf 3375389))) (node (node (lf 120407194837147) (lf 10469687324) (lf 936839988267057190) (lf 120407194837147)) (node (lf 141300197744801) (lf 918828887084433452) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012120989734) (lf 1130507970141470742) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195211) (lf 1044928581433901068) (lf 3195211) (lf 3195211))) (node (node (lf 123705863938193) (lf 126456722931776) (lf 127556502929476) (lf 123705863938193)) (node (lf 99740291233317385788735498) (lf 1008906378532044854) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909393) (lf 16845832286) (lf 909393) (lf 909393)) (node (lf 3219847) (lf 7674755343157132083220) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 105557411561483) (lf 765696603746287642) (lf 79791760605864921497911300)) (node (lf 130303739125925) (lf 85769021095964) (lf 130303739125925) (lf 130303739125925)) (node (lf 14497235140) (lf 112157300195400) (lf 14497235140) (lf 14497235140)) (node (lf 3162371) (lf 909815090625380360) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 981890277923356683) (lf 101166076379172) (lf 1204243)) (node (lf 7010591510958326464662) (lf 5771952168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738600452128) (lf 137999849668616) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411))) (node (node (lf 51129505521677) (lf 15301640232) (lf 972881985465417790) (lf 51129505521677)) (node (lf 6644392003) (lf 8265123224305089069100) (lf 6644392003) (lf 6644392003)) (node (lf 15638249700) (lf 137999044624410) (lf 15638249700) (lf 15638249700)) (node (lf 3277145) (lf 909804096851623948) (lf 3277145) (lf 3277145))) (node (node (lf 11208532131) (lf 136353133035596) (lf 127557308235856) (lf 11208532131)) (node (lf 51132727140365) (lf 1116992771199664182) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023603) (lf 1130517869235929162) (lf 2023603) (lf 2023603)) (node (lf 9060024331) (lf 693636812295585814) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 1138821) (lf 1138746) (lf 7674593214670058078230) (lf 1138821)) (node (lf 125355869642914) (lf 16643981418) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465227) (lf 1026926274868150330) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 855760899175186440) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293049477) (lf 1008900883591462956) (lf 828753601639006240) (lf 95118293049477)) (node (lf 7449600047) (lf 94561490010152) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 1035940071327055948) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 127554489204744) (lf 3178765) (lf 3178765))) (node (node (lf 1243008891726479364) (lf 125353386082390) (lf 1044953871812329508) (lf 1243008891726479364)) (node (lf 12953559213) (lf 94562832252972) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 1130493675819008012) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 6272586616372495335436) (lf 3359035) (lf 3359035))) (node (node (lf 2214846487) (lf 15033172020) (lf 972891881070067792) (lf 2214846487)) (node (lf 47834058006599) (lf 1008911876090232884) (lf 47834058006599) (lf 47834058006599)) (node (lf 892973) (lf 1130517866685792292) (lf 892973) (lf 892973)) (node (lf 3539301) (lf 828750302298767380) (lf 3539301) (lf 3539301)))) (node (node (node (lf 872488965) (lf 15301927012) (lf 882787996645490710) (lf 872488965)) (node (lf 1035927981061849222) (lf 774704904928591900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750412361) (lf 125351037157434) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303956185273) (lf 972858889278226440) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 385055) (lf 123151745187847) (lf 936836688792567840) (lf 385055)) (node (lf 3959857203) (lf 112155286732840) (lf 3959857203) (lf 3959857203)) (node (lf 137453652033738) (lf 1026943867054456918) (lf 137453652033738) (lf 137453652033738)) (node (lf 3162391) (lf 107756837699592) (lf 3162391) (lf 3162391))) (node (node (lf 819742003734659206) (lf 123152416636939) (lf 1044939578295173158) (lf 819742003734659206)) (node (lf 105565935550622) (lf 981879282807029804) (lf 105565935550622) (lf 105565935550622)) (node (lf 130307497435301) (lf 1130507970007253012) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178821) (lf 7969732107153134878732) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 704570) (lf 127556100276286) (lf 1318945)) (node (lf 44535120437257) (lf 123151745466420) (lf 44535120437257) (lf 44535120437257)) (node (lf 909359) (lf 138000118366250) (lf 909359) (lf 909359)) (node (lf 3359091) (lf 101165002440724) (lf 3359091) (lf 3359091)))) (node (node (node (lf 882795696851353733) (lf 85769020735499) (lf 7231844337501482516506) (lf 882795696851353733)) (node (lf 11476942986) (lf 85769020981276) (lf 11476942986) (lf 11476942986)) (node (lf 123159329734800) (lf 8412634137495366893632) (lf 123159329734800) (lf 123159329734800)) (node (lf 1941693) (lf 720660604922314760) (lf 1941693) (lf 1941693))) (node (node (lf 2214731789) (lf 119852807700491) (lf 828755800930730020) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 123151745237032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087583) (lf 137999850315814) (lf 6376087583) (lf 6376087583)) (node (lf 3211553) (lf 118753564753928) (lf 3211553) (lf 3211553))) (node (node (lf 981871590655615114) (lf 126454307012636) (lf 127554489663526) (lf 981871590655615114)) (node (lf 1153027620231151800) (lf 94565114118188) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777063) (lf 1130517865746268182) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342667) (lf 909828289194442764) (lf 3342667) (lf 3342667))) (node (node (lf 1008911880453079196) (lf 704584) (lf 972891874627551302) (lf 1008911880453079196)) (node (lf 981897982156300426) (lf 864791188845625398) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958563) (lf 1130517868430622782) (lf 958563) (lf 958563)) (node (lf 3441021) (lf 936830092662407188) (lf 3441021) (lf 3441021)))) (node (node (node (lf 221195) (lf 9060401192) (lf 882806692369694746) (lf 221195)) (node (lf 130303739076749) (lf 8265060165114212745244) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775721031) (lf 125351037157448) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 127554086502408) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 5771952135) (lf 7969849213937586257956) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1026932871938015272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622460577) (lf 138001863180296) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309867) (lf 7969660049559096819724) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397517) (lf 11543150636) (lf 107764488126532) (lf 88521223397517)) (node (lf 15235375299) (lf 8412724198492798189612) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084363) (lf 138004279803930) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440987) (lf 5682272796012252938260) (lf 3440987) (lf 3440987))) (node (node (lf 11476983971) (lf 15435874390) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939107644646129676) (lf 8412634131997808754742) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859795) (lf 138002668699728) (lf 1859795) (lf 1859795)) (node (lf 10470088732) (lf 828750302432985110) (lf 10470088732) (lf 10470088732)))))) (node (node (node (node (node (lf 286725) (lf 1138728) (lf 720658410059857942) (lf 286725)) (node (lf 8338730055520019054755) (lf 126458467762266) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871749) (lf 8265123229802647207990) (lf 130305886871749) (lf 130305886871749)) (node (lf 958565) (lf 130849736343646) (lf 958565) (lf 958565))) (node (node (lf 1400971) (lf 136348502523944) (lf 855768597904474138) (lf 1400971)) (node (lf 8707709974640019669132) (lf 1008892084881113116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65427317907527) (lf 1026940568519524424) (lf 65427317907527) (lf 65427317907527)) (node (lf 3416479) (lf 90164651393032) (lf 3416479) (lf 3416479))) (node (node (lf 10134659219) (lf 981896874993221639) (lf 936838887815823396) (lf 10134659219)) (node (lf 136352328261814) (lf 1008926169741606952) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752589619360) (lf 118755108257800) (lf 140752589619360) (lf 140752589619360)) (node (lf 3260721) (lf 6124994649384040972300) (lf 3260721) (lf 3260721))) (node (node (lf 88521223348365) (lf 123156845821996) (lf 127556503666756) (lf 88521223348365)) (node (lf 11953832472922519257092) (lf 100060390408244) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13355938164705535475786) (lf 1130507970812559392) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3342687) (lf 675621312663830548) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1204359) (lf 589835) (lf 882806692101259286) (lf 1204359)) (node (lf 1368103) (lf 85766739132444) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 5771952186) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 972854491231649800) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 100064886702132) (lf 855785095008075808) (lf 7526974222789667537028)) (node (lf 4362444841) (lf 918828887084204072) (lf 4362444841) (lf 4362444841)) (node (lf 51133398212635) (lf 981896876067078220) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 107764488110088) (lf 3326221) (lf 3326221))) (node (node (lf 47832446984211) (lf 136348502523990) (lf 855785095410728998) (lf 47832446984211)) (node (lf 35738356244535) (lf 1035922479140732972) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604257418382426148) (lf 137998105100300) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522875) (lf 7453178237092054122508) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 12214288438) (lf 1071975470918910040) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 119852807815220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 138001058676774) (lf 15906676909) (lf 15906676909)) (node (lf 3391851) (lf 738671707447132180) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 1138794) (lf 82469680889878) (lf 2483134469)) (node (lf 2751782921) (lf 1008892084880834588) (lf 2751782921) (lf 2751782921)) (node (lf 6510223433) (lf 1117012562409111610) (lf 6510223433) (lf 6510223433)) (node (lf 1153058410315055288) (lf 738672804676943880) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1187975) (lf 136347495333899) (lf 7969930276531855818784) (lf 1187975)) (node (lf 100067571941522) (lf 100059450884136) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241869901) (lf 9150593986731289870426) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 127556502716424) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 136348770959466) (lf 909818389160575014) (lf 50031738740763)) (node (lf 1581121) (lf 864785692227010604) (lf 1581121) (lf 1581121)) (node (lf 1062977070777794724) (lf 1130534358286712852) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3227975) (lf 7969741114352389636108) (lf 3227975) (lf 3227975))) (node (node (lf 10625756950164884652048) (lf 16643981370) (lf 127556502732868) (lf 10625756950164884652048)) (node (lf 12101460473106039078920) (lf 1035951066443415604) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040902862) (lf 1130534359763107882) (lf 16040902862) (lf 16040902862)) (node (lf 3408249) (lf 7674728321559367811092) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 94560953106443) (lf 1044925283838492698) (lf 581639)) (node (lf 24741897609229) (lf 864776897476165660) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 9150566950839874437184) (lf 1728659) (lf 1728659)) (node (lf 7449862207) (lf 84668703784968) (lf 7449862207) (lf 7449862207))) (node (node (lf 5435957257) (lf 9329000506) (lf 1044928583044513828) (lf 5435957257)) (node (lf 135802505339063) (lf 981890277923356712) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690051153) (lf 137998104625160) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309861) (lf 5682263784414951669772) (lf 3309861) (lf 3309861))) (node (node (lf 18143888236557) (lf 475176) (lf 101166479032362) (lf 18143888236557)) (node (lf 1597507) (lf 8486421102795223040044) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 1130493676758532122) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 7453340366678639755276) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 868424) (lf 15570026566) (lf 2617548835)) (node (lf 51132727140427) (lf 9150449851752004452406) (lf 51132727140427) (lf 51132727140427)) (node (lf 811091) (lf 138001863393348) (lf 811091) (lf 811091)) (node (lf 3383707) (lf 6051225692985136201750) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 1105972) (lf 7674584207470803320854) (lf 286731)) (node (lf 55528357437477) (lf 126458870415456) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306155323533) (lf 8486511180285328752694) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 675616911396012040) (lf 8121147495) (lf 8121147495))) (node (node (lf 42334217805837) (lf 864785690750451723) (lf 936833390257684506) (lf 42334217805837)) (node (lf 516143) (lf 8412697168098940895260) (lf 516143) (lf 516143)) (node (lf 1777753) (lf 1026943867054456904) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 127554354970632) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 112157300195339) (lf 1071946878650204196) (lf 10403111059)) (node (lf 34638576115755) (lf 1026943867054456872) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913040483) (lf 16846225416) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 675616914617319436) (lf 3424565) (lf 3424565))) (node (node (lf 720662262378037388) (lf 136350985551916) (lf 118759604551750) (lf 720662262378037388)) (node (lf 15369609413) (lf 1008906378532012084) (lf 15369609413) (lf 15369609413)) (node (lf 1941613) (lf 137999447474208) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 1044917586854330388) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335435) (lf 704523) (lf 101165136855062) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1035913683047612444) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 981896874993221690) (lf 7449862223) (lf 7449862223)) (node (lf 206716307144792) (lf 693635708220506120) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 139275) (lf 105562444922932) (lf 972878685319921696) (lf 139275)) (node (lf 4362412049) (lf 1026915279751708712) (lf 4362412049) (lf 4362412049)) (node (lf 50033349713947) (lf 9150593979034708475980) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 118759604551688) (lf 3260687) (lf 3260687))) (node (node (lf 10256777044239291965446) (lf 1026940568519524359) (lf 936849888703545382) (lf 10256777044239291965446)) (node (lf 34638576148527) (lf 8043600165833586163756) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108474425541) (lf 1130534357749841932) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309887) (lf 828750301761896460) (lf 3309887) (lf 3309887))) (node (node (lf 10805829787) (lf 119858981978166) (lf 972881979022819390) (lf 10805829787)) (node (lf 44535120453701) (lf 112155958018100) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960551) (lf 1130514568285077542) (lf 7449960551) (lf 7449960551)) (node (lf 3539307) (lf 747678906701889556) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630814725) (lf 85765396856843) (lf 936831192174034966) (lf 4630814725)) (node (lf 58827831877675) (lf 8264961085922410414108) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573325) (lf 126450951569466) (lf 123709085573325) (lf 123709085573325)) (node (lf 893021) (lf 882787994900283400) (lf 893021) (lf 893021))) (node (node (lf 1695883) (lf 1008906381418037302) (lf 1044953871543894048) (lf 1695883)) (node (lf 11363716796102272647188) (lf 981884780365135912) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241755165) (lf 1117012562409242714) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 6308806664) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897477251082) (lf 10469457948) (lf 127554489466918) (lf 85232590957989897477251082)) (node (lf 106115691421857) (lf 8486367059599694495788) (lf 106115691421857) (lf 106115691421857)) (node (lf 65427854647335) (lf 1130494776001740822) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457353) (lf 765688907164893196) (lf 3457353) (lf 3457353))) (node (node (lf 123705863954589) (lf 119859653066816) (lf 1044949475913236548) (lf 123705863954589)) (node (lf 99739700883462732043010058) (lf 918834384642457654) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 114361558278224) (lf 16040902862) (lf 16040902862)) (node (lf 3506553) (lf 972858889278636052) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40134926016521) (lf 100059182333959) (lf 747682206847385626) (lf 40134926016521)) (node (lf 11068532857727317475340) (lf 1008892084880998428) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564352149) (lf 981896874993221704) (lf 14564352149) (lf 14564352149)) (node (lf 17249018081) (lf 101165807435784) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805715085) (lf 105562176667712) (lf 909828290805055524) (lf 10805715085)) (node (lf 105015642841239) (lf 105560230330408) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287299617) (lf 137999044263944) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 6272559594774731063308) (lf 3260711) (lf 3260711))) (node (node (lf 51129237069837) (lf 704552) (lf 104465953243198) (lf 51129237069837)) (node (lf 5570617411) (lf 1035922479141011500) (lf 5570617411) (lf 5570617411)) (node (lf 1108016365720846502) (lf 138001058578458) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359063) (lf 972854491232124940) (lf 3359063) (lf 3359063))) (node (node (lf 6644097059) (lf 123158993305676) (lf 1044953874362466378) (lf 6644097059)) (node (lf 51132727140421) (lf 1008906378532159542) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056439) (lf 16845094982) (lf 2056439) (lf 2056439)) (node (lf 3506559) (lf 7231817313704694988822) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548899) (lf 475143) (lf 828753600967917590) (lf 548899)) (node (lf 125905692565667) (lf 15301689444) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062962225558880396) (lf 918839882200645690) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974935) (lf 747674506507681800) (lf 974935) (lf 974935))) (node (node (lf 81000834017453136398098442) (lf 94567328825388) (lf 1044953871141240858) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 1008892085552283676) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769417) (lf 136347495776328) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 936839987327189000) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 123154362794070) (lf 936838888755429412) (lf 14161240211)) (node (lf 1414164371814629402) (lf 819749693805723692) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181459491) (lf 1130485979237498892) (lf 7181459491) (lf 7181459491)) (node (lf 3408183) (lf 675616916227932172) (lf 3408183) (lf 3408183))) (node (node (lf 846764701413179532) (lf 13690830900) (lf 936859785516154954) (lf 846764701413179532)) (node (lf 1026932878448541828) (lf 918839882200645684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742765) (lf 138001058660388) (lf 7315742765) (lf 7315742765)) (node (lf 3424613) (lf 693635711173345300) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597603) (lf 14630469643) (lf 882787995034877974) (lf 1597603)) (node (lf 127005875298467) (lf 8043555121041219354652) (lf 127005875298467) (lf 127005875298467)) (node (lf 130855844045002) (lf 112157300195386) (lf 130855844045002) (lf 130855844045002)) (node (lf 136905775456441) (lf 882786895388639240) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 385035) (lf 9060401204) (lf 7969876233336327274528) (lf 385035)) (node (lf 11215908652483279650832) (lf 100059182432296) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 12765561280206010400794) (lf 1035947767908483158) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195157) (lf 972881979022753800) (lf 3195157) (lf 3195157))) (node (node (lf 86871553228934) (lf 119856096428122) (lf 1071957877524906022) (lf 86871553228934)) (node (lf 4228341791) (lf 864785690750566444) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132933) (lf 1130493676355878932) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506497) (lf 828752500785184780) (lf 3506497) (lf 3506497))) (node (node (lf 12819095707) (lf 12885426234) (lf 1044949475510583358) (lf 12819095707)) (node (lf 44535120453641) (lf 1035940071326974004) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 1130534359494672422) (lf 7449927759) (lf 7449927759)) (node (lf 3441009) (lf 1044926382947483668) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074183301) (lf 981870490002604060) (lf 127553415921686) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 981870486714007580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912791199888) (lf 1116998268757803072) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056381) (lf 972859988789870600) (lf 2056381) (lf 2056381))) (node (node (lf 927828394321723526) (lf 112155286781963) (lf 7674593222366639472676) (lf 927828394321723526)) (node (lf 34638307581975) (lf 4832313384) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 1117018059967381604) (lf 6510338135) (lf 6510338135)) (node (lf 3473693) (lf 114355518177288) (lf 3473693) (lf 3473693))) (node (node (lf 120407060603027) (lf 119857237147676) (lf 1044949473899970598) (lf 120407060603027)) (node (lf 106115557171361) (lf 94563771940908) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777123) (lf 1130511268676403222) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 855785093665898508) (lf 3244363) (lf 3244363))) (node (node (lf 123708011454621) (lf 12885770304) (lf 936859778536783942) (lf 123708011454621)) (node (lf 120410282221763) (lf 1026920777309962294) (lf 120410282221763) (lf 120410282221763)) (node (lf 893009) (lf 138004682702958) (lf 893009) (lf 893009)) (node (lf 3375485) (lf 909808494898135060) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9740205152083120300038) (lf 112155286634503) (lf 7453250302382673575962) (lf 9740205152083120300038)) (node (lf 103915460059277) (lf 1116978477548503068) (lf 103915460059277) (lf 103915460059277)) (node (lf 14497235092) (lf 1117004865827602504) (lf 14497235092) (lf 14497235092)) (node (lf 3187075) (lf 936836688792256520) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 1008911876090232843) (lf 127555698196516) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 136347495497768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738332016672) (lf 138000118136840) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195179) (lf 666609715362562060) (lf 3195179) (lf 3195179))) (node (node (lf 10478164982626875817996) (lf 15435874344) (lf 104465953439806) (lf 10478164982626875817996)) (node (lf 13624713411) (lf 8412697176895033917484) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093924) (lf 1130514567479771162) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342681) (lf 8781559983183671934988) (lf 3342681) (lf 3342681))) (node (node (lf 11476967587) (lf 14630469718) (lf 127557845106776) (lf 11476967587)) (node (lf 100344827939109294114947140) (lf 918834385313693750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056419) (lf 138002266046538) (lf 2056419) (lf 2056419)) (node (lf 94567060045835) (lf 1044919786011836438) (lf 94567060045835) (lf 94567060045835))))) (node (node (node (node (lf 1204357) (lf 12886007872) (lf 7969741119849947774998) (lf 1204357)) (node (lf 1026915284114751620) (lf 774704900767809564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 1035933474257109050) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 882782497342062600) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479093893) (lf 1008900883859898412) (lf 7231871362397781671968) (lf 112710479093893)) (node (lf 3154485289) (lf 819749693805658152) (lf 3154485289) (lf 3154485289)) (node (lf 16644833497) (lf 112157300277324) (lf 16644833497) (lf 16644833497)) (node (lf 3195149) (lf 882798990016725000) (lf 3195149) (lf 3195149))) (node (node (lf 10537312403) (lf 125351037157387) (lf 8781623046772594769956) (lf 10537312403)) (node (lf 12953559197) (lf 918828887084269612) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 1130494775330652172) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 828747003226963980) (lf 3391803) (lf 3391803))) (node (node (lf 4228128799) (lf 15301640244) (lf 114361558089808) (lf 4228128799)) (node (lf 56630151028807) (lf 1026926274868150324) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315693645) (lf 137999715909668) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 7231844334202947633172) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409359877) (lf 15301959780) (lf 1044942875756363798) (lf 1409359877)) (node (lf 126456052375686) (lf 864776894657495068) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436465225) (lf 1008926169741606970) (lf 5436465225) (lf 5436465225)) (node (lf 141303956054201) (lf 81370168852488) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 647199) (lf 123151745187851) (lf 972865486348402720) (lf 647199)) (node (lf 3557187603) (lf 5771788328) (lf 3557187603) (lf 3557187603)) (node (lf 137453652033690) (lf 123152416637014) (lf 137453652033690) (lf 137453652033690)) (node (lf 3211543) (lf 909834881834975240) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 123154631311456) (lf 882796791127900198) (lf 1269787)) (node (lf 12886466742) (lf 1008900880973905964) (lf 12886466742) (lf 12886466742)) (node (lf 1062977070778040516) (lf 137998641971220) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195205) (lf 1044925282898968588) (lf 3195205) (lf 3195205))) (node (node (lf 53328528793629) (lf 14630469690) (lf 1071984267414585406) (lf 53328528793629)) (node (lf 48933166948361) (lf 1008926169741606964) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960551) (lf 1130514568553513002) (lf 7449960551) (lf 7449960551)) (node (lf 3391859) (lf 936849887495585812) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1105927) (lf 85771235967004) (lf 720660607472500762) (lf 1105927)) (node (lf 1417261) (lf 864776895194464284) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 8486421113790339317824) (lf 1728595) (lf 1728595)) (node (lf 140754267504828) (lf 747682203089190920) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 139277) (lf 119856096297018) (lf 7010528450110397169700) (lf 139277)) (node (lf 105015777091763) (lf 126450682773544) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376054863) (lf 138001460928574) (lf 6376054863) (lf 6376054863)) (node (lf 3244321) (lf 127557845057544) (lf 3244321) (lf 3244321))) (node (node (lf 981870491076804746) (lf 10469851164) (lf 1071984265803972646) (lf 981870491076804746)) (node (lf 9445602264933595545760) (lf 918828887755554860) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805324288167) (lf 137998776385558) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375437) (lf 936849886958714892) (lf 3375437) (lf 3375437))) (node (node (lf 8265006124671624773776) (lf 14630469704) (lf 114355518177350) (lf 8265006124671624773776)) (node (lf 981896882577490058) (lf 864791189785149494) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958547) (lf 104461457145918) (lf 958547) (lf 958547)) (node (lf 3473789) (lf 1044949472692011028) (lf 3473789) (lf 3473789)))) (node (node (node (lf 352267) (lf 119856096297000) (lf 101165405093914) (lf 352267)) (node (lf 846771849111306380) (lf 8412634117704157593628) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232775720983) (lf 126450683002952) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 747687700647411720) (lf 3252619) (lf 3252619))) (node (node (lf 3422740499) (lf 9060401224) (lf 882795691616272420) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 1035940071326973992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345441441) (lf 16844898312) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457325) (lf 666609716973174796) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638235) (lf 105564659515436) (lf 909834889216999492) (lf 103914654638235)) (node (lf 1613893) (lf 8486511174787770613804) (lf 1613893) (lf 1613893)) (node (lf 59930564976683) (lf 1130534358689366042) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473755) (lf 5903633724897170210836) (lf 3473755) (lf 3473755))) (node (node (lf 12013854883) (lf 868438) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114897932) (lf 918834386655871030) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859763) (lf 138004280246352) (lf 1859763) (lf 1859763)) (node (lf 10470121500) (lf 7231844335302459260950) (lf 10470121500) (lf 10470121500)))))) (node (node (node (node (node (lf 548869) (lf 11543830572) (lf 1044923084546768918) (lf 548869)) (node (lf 1351717) (lf 14630600794) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 8412697182392592056374) (lf 112713566560397) (lf 112713566560397)) (node (lf 958517) (lf 138004682096734) (lf 958517) (lf 958517))) (node (node (lf 1663115) (lf 94561490010123) (lf 882790194058133530) (lf 1663115)) (node (lf 1062952877763625100) (lf 1026906483659030556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232641372183) (lf 1035947767908483144) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 936838887815544840) (lf 3482023) (lf 3482023))) (node (node (lf 10403094675) (lf 981896878281670732) (lf 972867685371658276) (lf 10403094675)) (node (lf 16644513974) (lf 1026940568519524392) (lf 16644513974) (lf 16644513974)) (node (lf 140752589553824) (lf 138003205521416) (lf 140752589553824) (lf 140752589553824)) (node (lf 3309873) (lf 6272568601973985820684) (lf 3309873) (lf 3309873))) (node (node (lf 103914654638229) (lf 125355869110316) (lf 1071964475802632260) (lf 103914654638229)) (node (lf 13758931139) (lf 918834384642424884) (lf 13758931139) (lf 13758931139)) (node (lf 13355938164705535475754) (lf 137999447277600) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3375457) (lf 7674521155976508391444) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335431) (lf 1138760) (lf 101165136658454) (lf 1335431)) (node (lf 30239724216359) (lf 918820090991149084) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 125351037042746) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583256) (lf 76972122275848) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046280383705464964) (lf 3892740107) (lf 882806692772347936) (lf 7527046280383705464964)) (node (lf 3020234769) (lf 94563771711528) (lf 3020234769) (lf 3020234769)) (node (lf 52232909905995) (lf 9150566957436944203852) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 12348604424) (lf 3162383) (lf 3162383))) (node (node (lf 47832447049751) (lf 1008926169741606919) (lf 882806693175001126) (lf 47832447049751)) (node (lf 4362592315) (lf 94565113954348) (lf 4362592315) (lf 4362592315)) (node (lf 13134604253569890156580) (lf 1130514566540247052) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211583) (lf 693631314737446924) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 105565330604086) (lf 130854232637534) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 123151745351732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906480301) (lf 1130507971215212582) (lf 15906480301) (lf 15906480301)) (node (lf 3441003) (lf 7674584206371291693076) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 16643981319) (lf 127553415725078) (lf 4630618117)) (node (lf 2751766537) (lf 1026906483658752028) (lf 2751766537) (lf 2751766537)) (node (lf 53331750363153) (lf 1026943867054456890) (lf 53331750363153) (lf 53331750363153)) (node (lf 1121531562716496056) (lf 747680004065902600) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1302673) (lf 100064886734902) (lf 936836689732173856) (lf 1302673)) (node (lf 29140480991253) (lf 864791188308672552) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869853) (lf 1026940568922259546) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 111055641034760) (lf 3162395) (lf 3162395))) (node (node (lf 50031738707987) (lf 10469310492) (lf 936839987327451174) (lf 50031738707987)) (node (lf 4362592289) (lf 8043645201829859950636) (lf 4362592289) (lf 4362592289)) (node (lf 1892455) (lf 1130488178931875862) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 747674510265991180) (lf 3260743) (lf 3260743))) (node (node (lf 87046201075363972919820304) (lf 12885491776) (lf 1044946177378304068) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 1117015860944044084) (lf 1663051) (lf 1663051)) (node (lf 1958118) (lf 138001461477438) (lf 1958118) (lf 1958118)) (node (lf 3424633) (lf 882786897133862932) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 3489988615) (lf 828753601236353050) (lf 1237127)) (node (lf 59926403964965) (lf 918820090991411228) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698569923) (lf 8412724209487914467392) (lf 14698569923) (lf 14698569923)) (node (lf 210014640652382) (lf 127553683800072) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 270353) (lf 136347495383051) (lf 855785095276511268) (lf 270353)) (node (lf 101717107859607) (lf 1008911876090232872) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018385) (lf 137998641561608) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 5903624713299868942348) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521691) (lf 12885426216) (lf 127555698245674) (lf 51129505521691)) (node (lf 4765294659) (lf 918828889097732140) (lf 4765294659) (lf 4765294659)) (node (lf 1071984270166999206) (lf 1130494776270176282) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211601) (lf 882782497476739084) (lf 3211601) (lf 3211601))) (node (node (lf 2885984291) (lf 16643981384) (lf 936859779476357194) (lf 2885984291)) (node (lf 44535388921869) (lf 918834384642572342) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 1130534361507938372) (lf 811059) (lf 811059)) (node (lf 3408255) (lf 6125012669280108625942) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548875) (lf 1138740) (lf 7969732112650693017622) (lf 548875)) (node (lf 55528894308389) (lf 15033253984) (lf 55528894308389) (lf 55528894308389)) (node (lf 130305886822541) (lf 1008906379203444790) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 693631310173929480) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 864785695783780396) (lf 127553684160538) (lf 80999653353768227677749252)) (node (lf 909359) (lf 8486484144393913319452) (lf 909359) (lf 909359)) (node (lf 53332287348809) (lf 123152416637000) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 101166210138120) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 112159515033676) (lf 7969903257133114802212) (lf 12013723795)) (node (lf 34638576050203) (lf 1035951066443415592) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 138004682096648) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 7453160222693544607756) (lf 3473717) (lf 3473717))) (node (node (lf 846764701413228692) (lf 475188) (lf 12348801094) (lf 846764701413228692)) (node (lf 13758931077) (lf 1026920777309929524) (lf 13758931077) (lf 13758931077)) (node (lf 893035) (lf 1130534359092019232) (lf 893035) (lf 893035)) (node (lf 3514795) (lf 6125012668180596998164) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 1138774) (lf 127555698081814) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 85769020833820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 1008918473160097850) (lf 14027448523) (lf 14027448523)) (node (lf 141303956300009) (lf 720657306387382280) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 253969) (lf 4832264203) (lf 101165807943712) (lf 253969)) (node (lf 532521) (lf 1035922479140667432) (lf 532521) (lf 532521)) (node (lf 12765570287955625001034) (lf 1026932872340865100) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293455) (lf 12348801032) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 1026940568519524363) (lf 972878685722574886) (lf 84023517546408279781031942)) (node (lf 34638576148511) (lf 8264961094718503436332) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108474425509) (lf 1130485979774369812) (lf 128108474425509) (lf 128108474425509)) (node (lf 3350935) (lf 7231844329804901122060) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 123157516910646) (lf 104459913445438) (lf 10805829783)) (node (lf 48933166964805) (lf 981896874993221684) (lf 48933166964805) (lf 48933166964805)) (node (lf 909419) (lf 1130517866820010022) (lf 909419) (lf 909419)) (node (lf 3285391) (lf 7674593213570546450452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 819740903416971292) (lf 1044949472826228758) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 8412535038512355262492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556881) (lf 918839882200711232) (lf 123709085556881) (lf 123709085556881)) (node (lf 208914994790492) (lf 82468069883912) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1302663) (lf 100064887128118) (lf 127554087010336) (lf 1302663)) (node (lf 1387172460461588500) (lf 1008906378532012072) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690034775) (lf 8486529217773582450784) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 15569829896) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897410068490) (lf 105563585773596) (lf 909818390502785062) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 864785693569187884) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012121219142) (lf 1130496975025029142) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490121) (lf 7453250294686092181516) (lf 3490121) (lf 3490121))) (node (node (lf 123708011454623) (lf 123158187999296) (lf 972885277960503364) (lf 123708011454623)) (node (lf 99740291179273090748661770) (lf 100061329965110) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902862) (lf 138002669437008) (lf 16040902862) (lf 16040902862)) (node (lf 3539321) (lf 81370169262100) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740061023700435124228) (lf 100059182333963) (lf 828755800259641370) (lf 9740061023700435124228)) (node (lf 103915460059301) (lf 1026906483658915868) (lf 103915460059301) (lf 103915460059301)) (node (lf 14161584277) (lf 1008918473160097864) (lf 14161584277) (lf 14161584277)) (node (lf 17249018049) (lf 882793492458504200) (lf 17249018049) (lf 17249018049))) (node (node (lf 14026940557) (lf 105558888153099) (lf 936849888569327652) (lf 14026940557)) (node (lf 100617327796375) (lf 1116998268757737512) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944728738600517712) (lf 137999446966280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 828743704692031500) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 14630469672) (lf 909831590682116158) (lf 18143888187405)) (node (lf 6644359235) (lf 94565114232876) (lf 6644359235) (lf 6644359235)) (node (lf 136904835916005) (lf 1130507970409906202) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178841) (lf 76972122750988) (lf 3178841) (lf 3178841))) (node (node (lf 3422904355) (lf 125358016593996) (lf 972891875030270032) (lf 3422904355)) (node (lf 59928820162629) (lf 1026920777310076982) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023651) (lf 16846225478) (lf 2023651) (lf 2023651)) (node (lf 3539327) (lf 693636810684973078) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105978) (lf 7231871356900223533078) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 136354743648356) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062963875027648652) (lf 105558888153146) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974903) (lf 765688905285599240) (lf 974903) (lf 974903))) (node (node (lf 95118293082253) (lf 981879282806915079) (lf 7969732118148251156512) (lf 95118293082253)) (node (lf 4228243495) (lf 1026906484061798428) (lf 4228243495) (lf 4228243495)) (node (lf 1549291054346977352) (lf 981896874993303628) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293449) (lf 972868784883023880) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 123151745466379) (lf 1044949473765752868) (lf 7748434236364146507923)) (node (lf 1414164371814563866) (lf 94561892728876) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 1130488178260787212) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 6051225687487578062860) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 704564) (lf 972888582535184458) (lf 1302559)) (node (lf 47833655337027) (lf 105558888153140) (lf 47833655337027) (lf 47833655337027)) (node (lf 893029) (lf 1130507971080994852) (lf 893029) (lf 893029)) (node (lf 3457381) (lf 693635712783958036) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7158066364012550996100) (lf 14630871130) (lf 7674728322658879438870) (lf 7158066364012550996100)) (node (lf 100066766635142) (lf 8264916049926136627228) (lf 100066766635142) (lf 100066766635142)) (node (lf 1712209) (lf 119852807929914) (lf 1712209) (lf 1712209)) (node (lf 136905775325369) (lf 81368558239752) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647179) (lf 5771788299) (lf 882793494203629600) (lf 647179)) (node (lf 1466419) (lf 105557411659816) (lf 1466419) (lf 1466419)) (node (lf 12765570287405265141786) (lf 119853881704534) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227925) (lf 104459913379848) (lf 3227925) (lf 3227925))) (node (node (lf 100065692762246) (lf 1117012562409111563) (lf 855775193363628070) (lf 100065692762246)) (node (lf 96111964126363120197550110) (lf 94562832302124) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307766132901) (lf 1130494775867523092) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522881) (lf 7010501415318493364236) (lf 3522881) (lf 3522881))) (node (node (lf 12819095703) (lf 589882) (lf 972881979425620030) (lf 12819095703)) (node (lf 48933166964745) (lf 112157300195380) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927727) (lf 138001058709546) (lf 7449927727) (lf 7449927727)) (node (lf 3457393) (lf 855785094202769428) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221666949) (lf 1008892087498440732) (lf 6125039693076896153626) (lf 13221666949)) (node (lf 11544125578) (lf 1008892084880883740) (lf 11544125578) (lf 11544125578)) (node (lf 1008921229322190992) (lf 918839882871832640) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105581) (lf 82469680496648) (lf 2105581) (lf 2105581))) (node (node (lf 1187857) (lf 5771837451) (lf 7969741127546529169444) (lf 1187857)) (node (lf 65424633159703) (lf 112155286781992) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690001951) (lf 16845283336) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522845) (lf 127557308121096) (lf 3522845) (lf 3522845))) (node (node (lf 711654513434574986) (lf 123155772080156) (lf 972868785286086694) (lf 711654513434574986)) (node (lf 141300197695649) (lf 1026915279751938092) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608643239) (lf 137998776188950) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260747) (lf 882806691430170636) (lf 3260747) (lf 3260747))) (node (node (lf 864779649745649808) (lf 136352327729216) (lf 111056983244870) (lf 864779649745649808)) (node (lf 8043708269824413548682) (lf 1035927976698921014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317522370640) (lf 138001460543550) (lf 202317522370640) (lf 202317522370640)) (node (lf 3391869) (lf 1044946174157078548) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1138699) (lf 112159246352424) (lf 7674611231267590848538) (lf 1138699)) (node (lf 130303739125901) (lf 918820091662532636) (lf 130303739125901) (lf 130303739125901)) (node (lf 14094467220) (lf 119852807929928) (lf 14094467220) (lf 14094467220)) (node (lf 3195139) (lf 972865486348091400) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 105560230330379) (lf 1071957877390688292) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 981896874993221672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944727638820388896) (lf 16845832200) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244331) (lf 7453151215494289850380) (lf 3244331) (lf 3244331))) (node (node (lf 10478164980977407000588) (lf 868392) (lf 127556101013566) (lf 10478164980977407000588)) (node (lf 14161584323) (lf 981879283881033772) (lf 14161584323) (lf 14161584323)) (node (lf 16644907238) (lf 1130517866014703642) (lf 16644907238) (lf 16644907238)) (node (lf 3359067) (lf 7969930265536739541004) (lf 3359067) (lf 3359067))) (node (node (lf 12013838499) (lf 15033172054) (lf 12013838499) (lf 12013838499)) (node (lf 100344827885064449117683724) (lf 8043699250522946633782) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056403) (lf 1130534361910591562) (lf 2056403) (lf 2056403)) (node (lf 9060401163) (lf 6051252714582900473878) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1335429) (lf 12885426187) (lf 747680007824130070) (lf 1335429)) (node (lf 125355399856260) (lf 85765396955164) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 105560230330426) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 76970511663112) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552835717) (lf 1035922481624170540) (lf 747685503771656224) (lf 112711552835717)) (node (lf 4362461225) (lf 94561892663336) (lf 4362461225) (lf 4362461225)) (node (lf 1794139) (lf 8265123241897275113548) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 93463186325512) (lf 3244301) (lf 3244301))) (node (node (lf 10537312389) (lf 126450683002891) (lf 127554355445796) (lf 10537312389)) (node (lf 12684992669) (lf 94563771777068) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 1130496974353940492) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 7010456379322219577356) (lf 3440955) (lf 3440955))) (node (node (lf 6375612447) (lf 15435874356) (lf 127557308973136) (lf 6375612447)) (node (lf 56630687899719) (lf 1035933474257109044) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693613) (lf 1130534359360454692) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 720657308937617428) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483101701) (lf 15436144742) (lf 909809593067552790) (lf 2483101701)) (node (lf 1035927981061849222) (lf 85766739230748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750395977) (lf 1026940568519524410) (lf 53331750395977) (lf 53331750395977)) (node (lf 136904835801273) (lf 127553281097736) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 647215) (lf 123154631229492) (lf 127554086813728) (lf 647215)) (node (lf 3959873587) (lf 119852807651368) (lf 3959873587) (lf 3959873587)) (node (lf 137453651968154) (lf 1117018059967332438) (lf 137453651968154) (lf 137453651968154)) (node (lf 3227927) (lf 936856480001851400) (lf 3227927) (lf 3227927))) (node (node (lf 32437539397651) (lf 1117015861950873696) (lf 7674728331454972461094) (lf 32437539397651)) (node (lf 12886466718) (lf 1026915279751823404) (lf 12886466718) (lf 12886466718)) (node (lf 1062977070778040484) (lf 1130514567077117972) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227973) (lf 828753600296828940) (lf 3227973) (lf 3227973))) (node (node (lf 53328528777233) (lf 15033172026) (lf 936856480001867844) (lf 53328528777233)) (node (lf 48933703852041) (lf 1026940568519524404) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833839) (lf 1130517867088445482) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473779) (lf 127555698065428) (lf 3473779) (lf 3473779)))) (node (node (node (lf 73735) (lf 1116978478823964700) (lf 6272631660065350516762) (lf 73735)) (node (lf 3020251173) (lf 864776896133988380) (lf 3020251173) (lf 3020251173)) (node (lf 6107619411) (lf 918839884214009920) (lf 6107619411) (lf 6107619411)) (node (lf 7986864223) (lf 101165404733448) (lf 7986864223) (lf 7986864223))) (node (node (lf 5435957261) (lf 123154631229498) (lf 765702101304426532) (lf 5435957261)) (node (lf 101717107957927) (lf 7114014760) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054815) (lf 16845283398) (lf 6376054815) (lf 6376054815)) (node (lf 3277089) (lf 15570026504) (lf 3277089) (lf 3277089))) (node (node (lf 981871590588432522) (lf 136349911810076) (lf 855785095679164458) (lf 981871590588432522)) (node (lf 1153027620231151776) (lf 8043699245025388494892) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131407143526567) (lf 138004279771158) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391821) (lf 101164465766412) (lf 3391821) (lf 3391821))) (node (node (lf 1008911880453079184) (lf 15033172040) (lf 127557308121158) (lf 1008911880453079184)) (node (lf 981897982089117834) (lf 8043645207327418089526) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 138001460740158) (lf 974947) (lf 974947)) (node (lf 3506557) (lf 972858889681436692) (lf 3506557) (lf 3506557)))) (node (node (node (lf 614411) (lf 123154362794024) (lf 909828290133966874) (lf 614411)) (node (lf 1062952877763674276) (lf 8486421093999130017820) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106488855) (lf 7114244168) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 765702099425329160) (lf 3285391) (lf 3285391))) (node (node (lf 5570224147) (lf 5771952139) (lf 7969876235535350530084) (lf 5570224147)) (node (lf 136902151184567) (lf 112157300195368) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345375905) (lf 111058526748680) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178801) (lf 1044916486805815308) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 11543314476) (lf 936856486981271620) (lf 86322065875085)) (node (lf 55530236715075) (lf 1008900881645305900) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076801067) (lf 1130493677161185312) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490139) (lf 6051207677487115059220) (lf 3490139) (lf 3490139))) (node (node (lf 15235080355) (lf 16643981398) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 981884780365398070) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 1130534362313244752) (lf 1728691) (lf 1728691)) (node (lf 327687) (lf 720658408449245206) (lf 327687) (lf 327687)))))))
set_option maxRecDepth 524288 in
private def p36461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ad401a801f0caa194c040928d04fe08943258323067a49fc1a18345014e028c0698197036e06c41f0816107be1a146a78d491aba352c6a38d59051e01f4073842d0956097c44b92908d0b1954329827f00c2380438a85810d0a2b4238ac29500fa36646c48df504be039c21692908d0b192c2c08ab115be2c2415f861705b21c54342871d062a12ac12f8d9c9c03360c6b58dc11b7a039c147807b01f619fe21684ab0cfd04fe32a86531c024b34040813f1c1209fc946c1fb04b549a62a383aa9977083c65d526785c20cf2704c13f1b3e36d470482431a1d382609f8d9f1b6a07940318e0104ba382405780bb032e0d0c19f926585a20d14968523da47a0ad2704c13f1b3e36d40f292cd0102380412e86550ca609fc12d8031256a35f403d92d30de6039c6c792af1ba91bce145806301824a4435583450cfa0cf437582d1045904fe9668e0104ba09c46e2807d051204fc0cb81b70362381c6b08d8f250e018407380c10d5619f437592691b6a49949489295068a0b4419e413fa59a38041388dc5051201f412e92a502c24aec6be8e09027e0d0c19f82f1068a358403081a11a1e038c96a413fa54a05849638dd5027e363c1a781d6827f4b347008d0f01c609c46e28db503d2018c70492a502c24aec6be8051258e0204052828900fa097494c9267067a0d1415a928d0dfe37fc33a840b080619cc3798de71bee093c0208369027e005a954d2a90dcd4b5694892d3a50e381a704ce0924d301a40f99269046d4ade0d08128a54b0cfc95b92a4a56305ec95d5267a59a380412282711b8a07a414482d12562499a968c2b5247a08b2967c7d10dcd4ade0dd92cd1c0209c46e286550ca20cfc1b192b71a1d4b369648e00a5971f4c36452c98caa194c1418287010a4b22963ce010caa194c06192c705060a1c964c1f504b54b1e70080c7067e0d1493f80c90186097432a86510c96026407780ed07b637fc6c783631a1e37dc94c82e100be01fc6da828b048a4a32962c3e1080e100c6f88de71bfe0d9c1d692c11c0d4b0e3e88742a583107403281a501821a9c35586750cfa1d943a2844b099e0e8a3abc7d30d5119fe0a586c90d9a19e433f86a90eae030400483cc9c0338046ea52bf8d9a1ebc3ab52bd8db2071295dc64b02b7020c0ad528ba51605940408d2ca50b17e42f6806700d20be49424e019c024abe0d8834f067d38069518dc51c02097c6cf82611a5a014404082890c96363c94c8d0f256e058405180c724fe056c16882e305c235f46b08db501f607a495752b780be039c94c828900fa4adc0db81b51c0e35846be9287257303ec06086a70d521aac33a86790cfa1b6436486bf038a052c267812aa56f0a2403e8343067e0b841a28db503d24aca95ac1b524dd4ace12280e72532018c0e186d90dba19d433e86a70dce1a4c060822f00ea0e746f852b180c608b437386750d1e038c94c92af000601ba957c063048a04a411686c10f5e1bb2956c12900de4aae35d92a98fa21a3a953c7d30d694a966c7834f1ba94a8e0428256a543100c1ed529f8d021bba94ec7d90f494a6e37780c10d021aba949c64b2525086e10d801f04454a660cb864b0332066c6be8d61252f020c94940b9817602e494ac1e90459499e9338d60a52704340af5291856a030437f928f8fa21a9a946c0eb056a1bfc33a86a7018210746f8528b82c2058c0b28d451a5a4a2602780a2a50f10a46f85285819e0d0a941d27b1b3d4a0655484d9154d49fe0638342a4fb01a493dc1f3046d49e612289609c1349946da4e019c1249e4700863f1ba91ede03481f304711a1e34387b6a4f32634700848d064649d293bc363067d49d6305866924e348143134e0192fe38049388df0a4e7008401a8218a4e30edc6874b7189b22dc2346c7e30d1a1f563ea864ea4df192c936c08302bd49ae0a08d7ca40f182c903526985c23752933c2e31ba949961228d0e8e33125422292448d171a2c38c5253862a1c6c34687c30c5107fe929871a83fb07f40ff8600a4c7183431352618c1619aa928d2510e35497e3e2870b8fb21c2a30cc619073e122a92ec46108e9495e32784f324ae1f5a39ac6210cde0bfc32246898f1a1a2439a8348a4b707dc01b52598c2e19aa389c7e50e25495e3ec8788a4ab1f8c929c7e50e1148a6165870d8c9e48a438647778fca1dda928c7e50f85493e0ea85088edb1f943b6524d8f921c32925c5a3071a1042924c49b0cda1902923c6670bae1f8c3f287b0a48b189c22dc4ef0f8e1f243c5445188a2032422d52438cda1922920c1210062087a91fc66d0af148f637387d10dfd48ee18d865ca473032406981d8a46f0ecc76752358e8e48ce3d786c0a46303340688036a45f165c916c6050a5648ae327879524531f243ed41f783ee07e430041e18c3e191a0edc1e1018e076a913c4ff0cb9489668084ab1a11488e338865ca443021c1ba83ff085e0f5a90fc5a70bee487618f865ca43717dc90cc31d0cb9485e257864f0eee48563f287d4a427180c314852524231f143c9c7d90f25483e2fb920d8b4e1972905c4c309614826301860b0ada16ac903c6290cd248163e192038fca1f8a900c11502b147fe30184950c5918ae30186110c5547f62318465006d47ee0fd823ea3f3130c267845f095d47de8fb8be9092a30028fbc49109262fb2313c6030c4d) (ReplayFast.packedGroup 6 0x2e0c9378031003a08649a2923d01714b9e15d93328cfb1704325867d16ee2ac412284db1a112e0e9938d4703323522589c1971b0606640cd8d6b0e2a353a33ec5af027d170e97380630d5a1bb406085c3046519e612880c10eae1bd233ad343264a347a2e0cb13027e4a4c2e08675085633f233ac13f25262c4c2e080e700c60a3c33f867519ea01f40608d870d5219e437a867d055217d42f68cfd0a9615b45c1467d83d201f4147825d259209442c08d0125424baa33ac08504ae096c12e92c904e200c40f19345256a1bcc03d8cec8b83091440186750b8225da33ac24501ce018c14780c10d4e1aac33a867d0d1e1bac0378977000a16f41174d8780c60a3c06086ab0cfa1bac9ac4b13a52604fc33f85f50bda4abc67782450ada361c2a585af16254d6e042825704b609740f186f2a6b316cc97d53578c960f6c99683e1007602429aac1e90a9608ca9a9c063252a08c42a58dbaa6a303049a7d2f325294d363e086eaa69704a46a7534981c6037467253478b5e2ac29a2c241048a33c29a1c26b04c2364a9a0c6dd267f1f04349533d80ce04e2991c063048a4c8a949d293266306dc1718342a52719fc949933d1a9a4cc40d48db0a52701dc03d807d1ace36840da9292a67b038c67953318cfe3534030813f26720a3c06086a70d5619d433e86d90d7e4cc49578d80a6634cc4030812902560b4419e8345039213546d8533b8b0236b299cc42b1b554cde03080c125ea04ba998c0f301f64cc299ac4871b614cce16481ff06291c6e3f2871aa6634ad46b3532f81a60d0a996c64b010e0f6c69284031bd54cae07380e319dd4ca630382c924be18a2993c19b0342358a992c25f1a354c8e01e806ea64317e42f681b1255e0be41a1531f9b5a152c6f4531d8fa61a7298dc2d125294c666b3854b1ae548562f5864f242a1eea98bc68d0cd54c56077805101454c4e3e986f4a5e74bcc375531183aa0d8a987c06325f52e0e2d78b82a61b06640b2930b81820244984c6a70fa21a6a626c5af18994a8621792a0a58f109c2158de88d071d2c06086830d611a0637386ef0cea1a043478749258d4c1e33e93058d560302981c0c10d4e1aac33a867d0d1e1d14963d2c700e54c063e08744a5ff018c0328daaa5fb078c12d52fb83d208ba950c0810c964a82978c6550ca217e42f682f906c60cf2977c36b090e0eaa949d26f1a4300c412d471581064a4a33fc67f25924a8c09f87151a4236da96dc6bf02514b4e07980fb256a35aa690c13f0cfe1c5432a865100fa34841b1833d067e0b441788197036a4b6a952c0fb25d9348609f867f0e2a4b240d8833f06860b4417892a51a414b36037800302514a966a88261052a01f403492a5034203ec03080dd04c20a5403e92cd25a6035420c92eea5a703c42e98dcea59b021c45085811b954a961a28d6d24de4aec00e803102c208646ca80dd008a4a9493bc08f056a1a74380c7d30e0138060438897885e035238ad2c9254601a432582e1255e0cf41a18237068a032c0698197036a00d40f181f307be225c0308e010e2a4b3412f82611a351c560308d9925a61c52700c6550322192c68f8d931ad6360c6de8dc104d605942558a34912f06dc06592a31c02353a33fc0690cfe07cc44b813f0caa194493b8197036e06d40d88363067a0b4497852f9a5ea0302976d2ed01814bde3e086bea5e3020494692f095db16bc57652f58d7e4bce3e086aaa5e34ae496dcd5119ee018414780e31ada4b6c07d92ed8d5a4b9e9198128a4ef49dc040928d00d204fc32a8651067e0d0c06a836305a20bc495892b925ce35b414784191aa2018407d92ed01c64bbe0608dc90d5619f435f812f090e374a976c64b19fa33d4975842f244a34046848581090e32da975c5d31a054ba63408706a5cf35440d08d6ca5cb174c6bb52d9834206946ae52c7800e0e9295cc07b00fa35aa69ac0eb01c6340a33fc081251a01a409f86550ca219fc19f8343068a0b84178927706c6035495892c71a6a36dc6a88d6d052a068403d841900c24a440718cf69a6b34d46ca4d7f810206149444d3584be36da342c7d10d7519fe33f86550ca60204946827f027e031c0cb81b7036a06c4342807d052a4b646a58d651afe3674073842d257202040b081630146013c69a52b980c24ae2971c061007e0384970c06f25bf0304947d28f0d1d4b6609f8081251a19fc34281e7036206d40db819701a61954329827f00d2097c44b92d8a5bb121c09752db9aa2374c030842d01814b66040864b0ba635446e78061259a4a846e5529980d2225e17082368d0b01a411b82e11b6d19fe32a865301024a3413f813f0c96007c0188035256a1a1496380c701a6065c0d880a701460f7c1f081610cfe06dc44b467f80624ad40f186550ca64a3413f807d052a4a6403092d30cfd4b5e3d786cca5a7091c12f8d01259b0a5403e864b084e16045bb82510dea19e435480c101ce358c2558d8c8cff35946bf8d9d1b3203ec073867ea58f0d0c1708d95254b091c67b52998caa194c946827f1c020d0c17082f11aa1380601892b5006a192c06981b707be352c6a38d591aba097c2c084ab16ed225e7008d4e8d0b19543298081251a09fc09f868505c208d444b929915ba36da93bc6550ca2031c0769276a53316cc5894add849a16f456e4897956216f455746858062)) (q (ReplayFast.packedGroup 6 0x6d46f787430e8a1d1c3e887c10f5e1a6c35586c127aa36e49ab82951bc64f146f053d59bde1d143e086ab275a06b40cb805f27ae360c07093d51b8601fc9e280c127b30a6c6e253d79bde1d143e086ab027a4c940d6819701a6017c03e8293018203849ea92698b024e5a6c9d3ad24f6364a6f7cdef27a908fe06980cf0196192c6ec83df1bae00d41b2848724d208fa9ead3ad05a206b40da819701a6033c065805f0c9608dc018803502ba0f7c0b08d891bb236f4070807d0526030435387d10db20ca40e14defa75a0b446af813d264a033c02f8def0b0208f42a392ef1b7549ee067927a9bdf0b446f78d5ea5070b4406792829bdf033c02f823d0a8e4bbc6f893c51bdd4f4e1d883a4a79b151c11c4d5f8e2a35740da8d5325fa35346af86651ac24f1606993778ab6173a97ed377035a4cac12293c5032e4f3414b92aca59b032c94a822d25fa360a956c05f259a1e0c377822d0022001495652cd80be1a5c36192cca7a310b494352f3a5e608c29e6d3c5036a06b40cb80cb00be192c9698d851bbe0384037868f0d261f443e086bb0dba04a409680f309aa4f329e7c64b064e2f429e6c15d02c207129e5c6651b894f263d7872aa787065c065805f0c9604a40e180f327854f169bb824527894dde38a81b526ee354a9e3c4291aad4f160d681b500be0b549698d8501c201bc34786910fa21f4c35386bb0d3a0a2c9ab53c382c205729abc1b51bbe065c02f93571a7603d409584871bad4d5e0da81ad1b0a03846ef819701a6032c02f864b2512041c691815d00f205840608425083e10a49ab8dd88eaf005c06087570ced1bee3c186faa78319942e58d7ca77b4ef46be413780ce04da9dfc3df1b314ef61878dc4a76f019c08293b68e7f1f0439f53bb83ea0a0a9dcc067276f06bc09a474b8e5e1d2a99cc41926724ed62e58db4a6134c2406053b38d5203029d8c0e101b2360496e8d1ca75f03dc07a8d670e2a35329d6c08525194eae9a081c2a7530b841af53a780be03640478071274b4cfc34f53a381f604a29d0c30f049d4e7e261845f099e12c29cec1b5067d4e1603e824ea64b4da49929385035a4ac496453738c064dca9cdd26f020e0652992d39b273a4e149b481ad2666364c992898aa73b4da49b7939d04321c542fc85ed006207cc95a82fca73b020c32a864b003a0154028815d02be06b40ca539b848e25da9ccc5e30cd54e5e2e58d8ea72b102c6fd471d8fb21c729c9c6bb0fa21acc08d539180be03840cd81c302524e3e97b86dca70b4e144d089c312ee1954328835f048e0c8c33e538d8f5e1be29c2c977048e4e144d0538b8ed61cbc35253898df61a8e3c186a2a70f1f1c3995385938627549c1c3270cf94dde38a9376a70318a49bfc64f0f8a1f643eb537d871a150a378c7b90de14dee1da928f81824a3c038536f93864dbc19889b2a6f3019c0828136a6ef034c6ae866526eb172c6b053738c1618a29b8c1b1256a4ac4018801d259208629b7d36f06864dbc0da9369a6d235e29b7d3691bbd4db63f387798fb21de29b5c56f0a7d4da63258a0709b227f23e3c7c90f8d4d9e35780c0a6cb35bc38a8d529aa3354438a8d6ca6c7181c15d82caa6c3096c6dc4b4f96820c9c5a7535f983e0cc41938be2a6bb07541af5359a5f617162a385c4a68f185426a866aa6870aec16453338106095a992c24b256219d296ec1ad25611c560d98714a513020c3259288a5a7020c325803b007a348c69d9289820e05fc0ae5281857e0cc418a4d7f81da35fa430c4310b951f8e3f287e324c1088e430813f04464d1a929c6030576494a5b8cd6b0b0235d2111c8610cfe088c940486184462dc443092819b4a091467b5225a44a33b2430d2a3250217b42fc834304462dc417c87152572336c19f83450c962a7c55488610b961064219843109b64a440758dfb1be612ac6bb44db828a136c6bc4b71a5020d0c111832305e2171c2ad8d511ba617b432886430b56192c2e5843125122dc45bc52899ba619446f78dfd24ea121c24684e70a022da2940c223254619543258651032e06d40db81b125720d8c19e82d1251237246e9928108520a7c1568d511ada121c07d9336a513192c5a38b4509b2374a6d9c43101a9336e144828b1b411bce0308dc11b764b4c0d492dc85c70dac00b422385c64a4c2d5832325124c94379933305c2336c67982471b2236cc02a8222a6670b8c949932797060d0a4a4c4291b551bce9578655031e4c9c03482e124fe0d0c11b80cb003e028c3798948a64f19540c78d811ace34dc0b18948a64b06d495a8343006200741708cf304324b9e1238d90a5130b8c94992890c962aa4957865101a610c41a1850705c22aac2688db0a5130b8c91ec5cb2525345e08392b490cb031c06592888de71bcc4328d1302c6345a432c16f02ca34c2379cd331ac605a468c467d8c0e4b9a171c2e30cfa4abc95186552656219400e92b5257248f43798245268a33bc028805503223394673816f129121969518865256a4ae433e92af26560b8c2d58323247a1bcc122934519ae3434111c5f7240e263431f822324f314e4239523da4f233d2379c1e916261bca432c67d10ca2e0e06985ca90cb00c433e92af26560b8c1458063067e0d1410c934510ca4a44589c4190b950b8e957828b2546065c0578b1306860cfc16882e3068a) (q (ReplayFast.packedGroup 6 0x35e403d819701a6032c02f864b04b600d40f181f507be36746fa8243084e06e6361854b1bd9059e0718039036e059c0dc86ed048a10ea376c1b70cca49a221dc42d032e017c03d81b70d86152c3328dd682cf00e40db89490cca35ba091c6651b7100e601c8949032e032c02f8d471a9a357403d8123278e059c6a7825b03ea352c1218b831ac20a6421d80e30d874a6c11741678072034c9ba80391a9a0a446ae93c7024625246a3807b19b2065c02f864b0d86356425585811886197c33283111aa64c846a480e101821aa43e986c90dea1d4c12883d107a61684009837106e648540b3814a8d87034c065805f0c960f6c1ef8d5707c20d941ba854b1aaa01041d883a50e861f4439d83848877152c6ab41238196078c0f4825b1a9d00e621d86c300720b5409185f90bda0c8c17e824510ca017c0718b830dda381c03d8297179e37041878ac4979f065c06980cb0c96096c12b803504ba0f7c94884271be91bb602f829705aa09140718b8310ca01ec4a4819701961bb433292d5277a097412b48659292034c9e08d788ddb192c3768bd0807310ec1228865007210ec0918bcf17be2e0c6f14bdf929235bc03d9269032e10b414c805f01c6030435587c10dd616cc1174865824600e45e7843b264209144a48d6300f6065c06980e3272e10b49ad8d871b051b0e01c8123129221943618d6f2642358a361c43b048a048c01c8865179e0d1421d80d30d862f7c934805f1a6608bc37787830e92350c6ec84251a31350e06980cb0c960f7c6eb8365090e10a41d54d3381a6151c2e78de30a96375a698c63f0609346603d819700be1abc07180c08f7b1f643de85ea97bf0a6469946c3887600e409180d326420cf416886c305324e5a361c05f032e4b3437787830d864e8a5e7cddf26423632432c43b024617e42f6832305aa0bf412287068d47023c35186ee8e0f0c9c56247058f821afc9d1470389f61162376c4d9179d1aee1948bce8d270ca49e7443b81a610ec9da45b58c962f7c1988c18887700e46c08db102464c840dcc6651b4d00e60dc8d19007206ec09180d3247a4bc201cc0e100be10ec36e86df0f821ebc34986eb0d5a1c1401c824500dd00e6122803b000a000401c80e1032e034c02f828b0e06030411781610b6a172c959443b81c2065c02f81c302c210ec35d86c10fa21ebc34786ff0d5a1bb4122806f00720004002803b0e07065c06980c701960a2c15a80c1045e09742da80a30b9634b221dc245032e03840e181610392350c4a480c70196017c698807b01f60594432812b0e061c1c26a87c10f0634ac6ce86930d5e0a2c02880a500de01d4060804108764e546f24d319aca35e426a812b01e603d469892fd80aa04826a1c0e11292065c065805f04864be434786930fa21f0435d86dd0e0607240e1886505160ad412e825f04ae35aa432c161032e03ec0b18165025613546958d4305160ad412e8864a5f3017c121803f00dd37be18783369a330d146f78d18a5a74b7c03a52698196078c0f49360837306ec0918949037137be4a482d1067a06ec09181b89a3303844a4819700be34646f78d6700f64e8c35d86c10fa21ebc34786ad267203049348d91007e091c037526981c2031c065805f053e01bc01c803b1a3a028c1388cda9abf03846af4d199a3237be07081971abf091414592ac9a6f121c6bc4d198caa06ec4a4819102c203840cb80d30196017c3258d6700f603ec9d186bb0d7e1f443e0868f0d96052c68c8dad07b64a842038dab1b5e36a41da804100e134662558db09293065c06980cb0c9606d40d692fd1abe252468c8da71b6236049ea8da12666096c12e8031006a05741ef81611b5a01fc1a393d72762070c9c886df275e1ebc69b86a12512023c68e4d199abe06b406993ad1bde380c9ab8d189c07194403e807900fe360c68f8dbd1b764a8424385071b7e13ac48b4d19a75a06b40da819700be34646dc8d8301c249a470180c0a4d34eb4069829b0b963712701cd5f035a4eb46c180e1036a36e44a48e029a3349a44a48d5f036a065c02f8d1900064b4c094829325f134669348def1292357c0da819701a6033c065805f0c9634640ae8031006603cc1ef81290d821ebc356874701820a4c11c8dd90a8e4bbc6eb526981b249a268cc1ad26560a240b08def032e017c0608d1904c24f0a699c5cb1bc534664a48d5f035a065c02f86a70d561f443e086d90d7e04a409680f51a3213540e24d199a324a246995269827a4c940d680d301c203946c58d19254249a46c453c381b237bc4a48d5f036a065c02f808f0d3e1a743e087d30d7e1aa409680c1090e0a4c6eb4defa75a25246af81ad036a065c02f8ddf1b1a3704070807d052637bc0608e038d4e1aac3e887c10db21afc1a393c29bdf034c6f6842b0b96381a4a4c94905a24bf46d893ad1b8204f499280d3019e032c32582371c0600d49e283df1c0e16046fa4949a5fa06b40da819701a6032c02f864b1bde4ec46d38d8112924f546d0933304b6097401a81f507be36446d6807f068e0a341239290a7ab4bf44a481b51b4e4ec409e9325032e034c02f807d0526030435587c10e8a4f546d6858127694f5e01d803d1a3a4a2469b53d5a5fa25246af80d30196017c32583df1b560d941ba848707460ec46d44def81a637bc9abc42d0b964a1a6f7d3ad1abe) (ReplayFast.packedGroup 6 0x17c6b18df301f6039420f80c10d4e1aa435587d10fa61f043b286c90dea1d140a485cb1be6107c07280cd01a203246f483b51aca0b8c12741458956069403d864b028a051c043843300520f7a93dc86124f54a0e32a8653010a095c12d80d503ea4a2a93dc0670046051c14992a50b9601ec2558df301ca069402f841f01821aac3e087450d521f4c37a86c90d4e1f443b28067007203340648de9076a359412782e3029203cc09a4d6580be078c00a81e9074a4f346d642e382c2194c12e82e3014602a4029841085c737cc20f8d27011a134422541478956069403d8145250e36ec93d8d64828b37cc20f923d1bd1008e0a28141028e4acc0118d5d00720b8c6ef8343067e0b441a293911b1a4abc6e94dcba612023a6c4c02901a9008e952802287a3097c1114023804612ac9598147028200e46b18dd906860cfc1688345272236249578dca804712ac325830f2506009c011802901a2096c1e852b3828e051495982e31bbe4b369988dd2a58f37ec03d841b258e37041489350a58f37ec20d807b26b50b8e03d830f1b820214946928704b636c46fa81e303ea0a5c6ce803f05c64b064308dfa85c7017c072841b01821aa43e9867705c637b2959c067250612ac94d92a58866172a94dcdd92662372a941c4ab061e4a0c6dd92871bd14a2e0778286a50f021412d80350c9610cc1ef5283861e05146b2886124f710a4255807b0072192c329923d010e10cc1ed83df06ea105c934c0ed01a948f602f8dbd1be6021494680e5247935964308429095601ec325865324d2021c21983db07be0f8401a836506ea105c044828d24f6096c6b2527b80f603941da92c0a4d3017c6c48dbd1be60384042928d247b096c1da8dad03ea0a5c6cc8dc78182090c01f86ab267e01ca6c9ce07090e35826c2cd2b254237ea6c0cd2d254237fa66ccddf1bb6348c2558cd89acb370468f8dbf09564a846de4ce1890e30da01cc0e300711ac66b08de301f60c3c0a74661800e01c2256c3711b71094e35880c083e3131c1878581095612b411f825304aa0f3c670866103e1358e6ae84ab1ab1354e3328dec9a871bb46dc82951bc50dc61b88dc499bb0f841ed4bdf87c2112a5e7c05f02552dc62438d5892934c94395cb711af91c162c083d28ddb0a4c9ec465f85a208da1e8c3df1b79098e99f876883e307c40f785a1242908fe149830f002600540a783cb04a900e606985cb0071059e02f930280731c144a48039275a4ae40cb805f0cfe2b140b3823f00724eb433f8ac50cbe0f4401c867f275a2b1411f865f12924ae40cb805f01821a9c35687d10f5e1bfc39586651af23704187833705a249ec1318d9c8cbf252401c93ad2572065c02f8dc5277a381c94380c10d4e1ab43e887af0dfe1cac19b928304c7091c12f82b4847f00e49d6867f158a1c144a492b9032e034c065805f0c9608fc1318d7d1b1e4ef40d78d611c0e03ec94380c10d521aac3e987c10d921d140a784ab1bee0f7c6f8836506ea121c1d183b11bcd098e02f894900721c1433f93ad158a08fc95c819704c60dc42c083d101821aac3e0874507a219942de80d30196017c3258df507be37b41b283750dd90f46216886484c74ae49b4826306e319946e04263832e0c3c33282630dea1f4c35488650181098e12982a515bd08fe9d692b9032e059e6c28d6f19ba378c6dc8ddf035e059c6a980c101f61aa43e986c90dea1d4c11f858109560f4c1b8814b07a200540a78373099a197c128831104c6485211fc19702ce030435587c10e8a08fc1688dd715db121c99b470580724eb406980cb0caa192c32886530376172c33f835f158a2bb43828347055e378c6dc8dc7179e00d40f983df04fe37642c08ab0979f00e44a48d6f275a4ae40cb80cf00be08dc16882e71bae354c21592a48e0b00e406985cb0cfe194432a81bb06be2bb49d68ac51292194c5e78d431afa37145ef827f03e600e49d68949277a35f40cb80cf00be08dc6ea82d105ce0cdc6b087050e5135563e092da9a87252401c93ad2572065c06980cf0196017c32585b92522091c6a182371b264d7c01a81f30b024efa6a1c94900724eb495c819700be16e406086ad0f5e1cac35387d10db2192c16883370b5e4da4631814103852f3e4a48039275a4ae40cb805f1ade378c2dc80c1179e4a42576c0d30b960aac1548d4315da378a6a1c2a905562b4c15482ab01a6172c4a48039275a2bb49de4bcf848e1aac6cb8bcf0f8249ec6a986bf05a24e8a699d2c71be2108c6fb4d198d4e030266cd2a11bb12f7e1a3830f16692f3e6cb8dc705ce49ea562c289051a36e201cc0d30b9600e239dd2b91ad607a436141678852375a01cc039036e059c21dc43b05320a6c6d3443b9b6a0a5c6f1416781c600e40d781b71292065c065805f02ce36d46be8d8f1bc6381c943807b01821a9c3e8868f0876371412d81f525f2367a21dc9491afa01ec0cb805f250e030435487d30dea1b2406980c70196192c18781e9049e09749458149029a004c00184ab1bee0f6c1ef8df107c20dd49868de71a5a0ec495092c11bfd059e0718039036e25240b38db11bbe35e421d8dc1061e1cec432c42b1bd91cee21d8dc103d225246bc807b032e034c065805f0c96030435486ab0fa61f0437a874504aa16046fa83df1bda0d941ba854b0ddb4f4c6f2443b9292)))) (q (q (ReplayFast.packedGroup 6 0x974219805f01821aac3e087450b8e4a442a38245028636b29cacda105164e526e3c30f15b1365e21980cd076a01ec02f93af272e096c0fa93b11b4e365c1458dc6a76301ec02f82e3851a0b8a9d7c43300f6017c9d1c28905c70b8c060539780f636e46d0828d272b09146d492c69aa74e546a98dd6a72b37c49bac4311bd54d8606092d50d514d7e2188dfa83e3008c03d8e071b8207c46fa870586d61c129abc3a300260dac0978d58a6a3330c26a8cb6986f192c61e84d5186d4ce6243812aa6631aac3e0874524794c1e0d181a51bbd0b8e6d486ab0f821d1435487d30d92050c6b282e31bb14b3620e92cca5e74bcc0605303899a4852978cdfb0cca37fa96dc14d029e0f342be85830cc61334081810124294b563e9875287b7021c1ed528580be0ed494252cd883e37b2963c05f01821a9c3e8868f00e6001436152c587ca4852959cdb1253719946da52939b4e4a0c6f14d89810e3622942c3a307520d941b58d87263e37da941c54b0b5e332a91ecda90285198602f866107450b8e0d1802300f6004c1b5814f061e0b8a6f2c5cb1bc536de06092f50255367617883429b0f192c6c2c08707bd360694280d49ac70eec22541b9834601ec0dc47a58f4a1f64695c7e70ccd346e2e98dbe99b30b5495644db80be36ac6dd808504b609140f1822e85c7218491e41b981f6059e16a93368047008c17181b91bda059c26d81f11bbe4a0c7038cd9052a10ac03d805f03d2152c0a341f189b601ec0d181f089b703640728d8483e3381c14a864b1bda10ac043805f01821a9c3e8869b0ba637ec950842f19ba34aa0b3c02305c6381c0dc8ded0856021c03d8dc1251a36c414c854b01c607c46ef81a3010e4a346d884db1bda09140b344db8c9637b41d883b51bca48846fd41b981c6008c1718e071bea109c0dc8ddf03e237042c084db19b319fc6d844db80460b8c70381f11b8201ec09e82451b0e136c56f41f18072017c042928d254636c412d8343067e097414c81e303ea0b441a28d9d04864b420dcc02305c6381c213807b00be068c14d80c10d521f4c36486f50ea606e49d68dc10b020c3c0f88255002205220dcc02305c6381c213807b0346017c14d80c10d521f4c37a8db1037237042c0830f03d209520dcc2e31b62008c703842700f6068c14d8245010a017c12d81e303710b8e0118d631a360b8c6c08db701b2039433f8cd89b6f346c0118d6305c636046f18295010e4f440d2807b00be192c06086a70fa21a6c33f85d31bb64a4c66c4cdd84c233726ccc5ad17bf0ed4043805f0c962f7a6c0c1a500f636dc3328d8097bf35941d48365099e2f7c1ee4d81a7a20a4c02f80c10d561f043a286a70fa21d9434d8df11b32021c3258d811bfe4a4e130842f19bb33746924db781b203943328d8085c7038c68d80231b6e378c14a8d6327a2069403d805f01821a9c35587d10f821d94171929aa5174a4c6d242e38dd61d1414a80870c9636649459221085e0f7c1b285b305c54a6e6f1929b1b554a2e14a803900be36bc6ed81e90a960d0c16882329b6f008c6b18d1b034a01ec18786651b6e03640728d809b6f36d40f482930c96021c9e8805f01821a9c35487d10fa61a3c37a824f1bce09841ba8d2d080e0f726c4cd8907bd366602f83b5010e192c26c84d10746112c1b283e107b9346e0118d991a364eb433f8db89a3736dc0118d991bc6358c071828f0c96021c12d803507ba0f841ef842f03ea095c12e85ed0bea15b49e881a500f6017c06086a70fa21a6c6928d1b014216bc2d98c4d02822a626f1c13f1bc536de6cc802327a2069403d805f1b8a36846dc829901c64c1c35f803906860b443798d4f266236da6f3c05f1b6a37c46f3824500820ec40394d998046038c6cc93ad2795366601183230876358c9e881a500f6017c06086a70fa21a6c3328d989a4b00ec0494d1b9a5234746928d1b076a152c12181669b33021c03d864b1b8a095c12d825d006a07d41ee8d9f07c24b1401f80931a59358e01184ab1bee4f440d2807b0072017c6cc8dbd052a19946ec834305a2038c06086ab0f821afc3758d63251504e616881389b33008c2558df727a2069403d80e31b314a6e1228d86a5170a5401c8dad0cca37641a182d11be5366602f8085251a096c6d681e303ea0a646cc8243263e1b0a6f9c05f048a4a52011d2a510c2008c2e541438836017c1b581429acb017c0a1c3b50749008e0118df51bf603346f6836b076a35946ef81431b8237cc941d2cd25b149ee94a8da90d0137ce01c8343076a008c6fa836b0836017c6f982d11bea106c072807b00be1d143a387c10f5e1aac36080c1052236c46b1c2f12746358a0a1c03906860b446fd80e500f6017c946825b1b62078c0fa8d9d048600fc039868f0fa219cc00b8143258d35960118ded076a0dac066841b01ca01ec02f81a31aca370414980c10d561f043a28df3874a36a62a385c69acb017c946825b1b6207d414b8dc71b390b8e02f87450dd60e941d88da903d209141174147848a1b0a011c8610b96008c0a384ab034a01ec01c8419086637a46ec929b1be60d0c6b180e505a203ec2438289266d051e25581a50b9601ec0668419086637646f98dbd01ca4a3412d8dad03ea3664121935a804721840114145810a096c013928280474a940a2829324f612ac0d2802300f6) (ReplayFast.packedGroup 6 0x30435386ab0fa21f043b2874517bd1c160f886af804600e407080d901ca362c69492b11aed0f2e0118d6b0e2a353c32580830072057c0838d39007a4c9402f84330d06370435783cb076a121c03883a30dff4b0c34746b1804600e43258d6f1b7216d604185b48d5f008c01c864b1ae616d46dd4683804600e43258d751b7a16d6690815e85c7069c0d58d5d0e2a35e20f8cda90273017c03f86830285008e0718022820710c49578d8082031a4c2da4023804604049e888651c0d040658980238046040c080813f0cfe04e432585af1611053602f82451b2d0406081810100720d0c0a6828903e22184168807b1b5e0bc42e58d5b26ea4d7c07d81a115d907c60a682890072040c1a182d1020201ec02f8245252a1bbc3c186af01820694960414d8202040c430812380720d0c168833f068a017c6df8085251a4a8c12d8daf04ba078c122828b25a1040e080802300f6017c9838103275a2b1406086a90fa61b2437a82e30d6207c46eb8d53158a4c1c03d864b061e310c46e814f029a1bfc00880f702c2093c12e826104be4cb409185811bd107c635882e302024c1c03d805f02064eb456280c10d521f4c3a986a70fa21a6c011864b03e2376c6f187051bb2021c950842f19ba348a0f8c6b105c60404983807b00be040c9d68ac501821aa43e987530dea1b24011864b061e23740a7814d002203dc0b0824f04ba098412f86ff03e2048e6a28d2d1b3e015409146ff8c96310c2d78dfe8d63040c17193ad095907c633281f085c70404983807b00be040c9d68ac501821aa43e986f50d920b8c3588ddb0862173c2ad8de08d630404011807b0c960c3c46e814f029a004407b8161049e0974130825f10c235046948d9b0b96015406480a285c74eb46df84310b9e156c6e14103a60e01ec02f82e30876030435486ab0fa61f0436486f50dd6040c37f8dd7004604046a9843b260e01ec325830f1886053c008824f04c24cb4358933b1b691ac6983807b00460c3c0a780f30c96236401c805f048a4a5497d82d10b6604cc35846ff8206375c0818dab02064c1c03d805f05c610ec01182450dfe1bcc2d98df08dff040c6dd46f3810a030435387d10dfe4bcc36182d103c61a4c12c825d0569040e080930700f6017c171843b01821aac3e086eb0d521f4c37a86c90d4e1f4434780230de6040c5b8830f1b4e378c122854b25f52dc62f685f50ada008c03d864b188623740a7814d1882004407b81610b7a093c6a28de704ba098402b8d2d024703bc05141038bda0b8c2fa856d0046192c94982e32566008c08082e30de617b42fa856d260e01ec02f843b01821aac3e086eb0072091408181450c9637149a9854b06623102081c2e3260e01ec02f843b01821aa43e98753019a048c12d810304ad048e6e2812303e11bce2f685f50ada192c6d792831bfd0b8e98386f305c60a24011807b00be192c06086a90fa61b2437a8b711b4e0c3c46e814f029a00440b0824f04ba098412f8d1d262a36425b8c6ab0f821bac218805f048a4d62171c1010046192c6d782e31bb51bce43086f28e870f8422a46f3820236bc6df8ddb052e021412d82570346040e0f1825d02050406966810089b70c3c16a8bd085c709146e34139848a4a2a081c07b00be030435587c10dd6008c1229291045a0b443494101820204e42e98df0820304e401c81010686040c1708dc8820700e41a182d100f6017c6d58ded048a0a2c0d2935b01824d3c6dd41018272008c03d805f0c960b8c9d685cb158a10cc9838cdf1bd237b46eb8dbb01820c3c3548c430fa615f42c186630d921bd43a9823f029e0f34081810125890b8e09c807b00be4c1c6d58dd7052e091406086ab0f821bac6d48dab00be4bec26d41398e8604e433f85d31c1104e6983874302724eb437941398e860b8c03d805f087604e494d80c0827310ec1da86a70d561f443e0868f0e8a1bac94285d31b26019c01c805f1b6a364c1228073000a04e411647438b960b8e171929b0e864eb4171867f0de7350c1da807b00be030435386a90fa21f4c34786c90dea1bcc5b8830f24f52dc6011807b00be053c001801100e60aa412746f38ba63712171c74300720b8c9838d9d25b10b8e2198743275a0ed401c805f05c60d0c16882e105e21bcc14483b500f6017c06086ab0f821d1435f93571ba648f45b846f39b8236f46a7836b0de6121c362874b07450b8e219807b00be4e8c2198743275a01ec02f82e31b711d0e3a18d1b2537068c93dc5d31bc5346e3a18df300f600e402f80c11a361aac3e086eb24f60d0c70482d126aa4a2a93dc7431be6346c12583b5253649ec6d8529b849637cc93d929b1b4d49ee03d805f01821aa43e986c90d4e1f443478023027a091496380730a96000c6f193bd029d37ce21d828f1c11346e3298655019a10dc3a18d1b04ae096c0fa8287006a01ec02f80c10d4e1f4434784350c960f7420385d31bcd346e68d8dc48e870ed401c805f0e8602ec0d293071b620cfc1a18245068a0b446cb927b1b81365e066825b04ae078c12e92d08e871d0c1258cdb0e8600e46cb834305a210cc03d805f01821aac3e086eb247a37cc6d6523d80f6017c99880c08e87365c21980cd076a01ec02f939504b607d49cb828b1b5a364401f824700e61a3c3e8874324794e5e06683b500720cfc1a2939504ae)) (q (ReplayFast.packedGroup 6 0x15b4215854b0e76220c9ad40bf81c602540a3803906860b8419f93ad00d21954325865106e202fc21a8083257619fc1b192b103a24b2406a81030512088c09183cb053a25ba21ac023051235aa1b8c095028e00e41a182e1067e01a402f86550c9619441b880832576057c079836303a2035420c8435018201f403f8682886b025401c834305a2017c35587c10d7e04a404a803906860b840118d5086e302540a382e380720d0c17080231ad9051e07180390c96051c171808302be00c412d8cda85c7008c1458d66828f051c04a8023264a0b8c2d8813e85c72c4c0a3c14703e3192c041803902be03cc01892bb02c21c5404a805f067e0d0c990825b068a0b445ef807d01821a9c35587d10f821b6435f81c3025235220a3c0950646008c6ba8d67028e10642138de4828f09140118d7500fe025401c805f01824d6c3558d6b0f821bac98d8342812b008c01c805f0c9602546b7936501061c540af80e3006200cc07981471bb20f7c6eb8419086610bc358825b1a86378c6ef807d035210ec0604147804602549b28d6f0c96020c01c815f01e6009401880e300fe07c46d393ad158a051c171805f0182017c5b841f1804602549b281f105c706a46ef41f1812a008c6b7864b010600e40af81071a76038c991868f0fa21a9c145807f00be03040a3c4251bbd02560118147012a01a49d68ac5254a0b8c3258087004600e40f88df11ae6057c01983df085e174c6f541f18c96021c01c805f06e207c40af80e3006603cc08383df083210bc21a843b018201f403c8d4f1b82347c9588e028877017c35587c10d7e174c6ad93391bf510d602f8dc51a8a37fc03e803d26f507c6011805f1a8e4ae46be80e30856030435587c10e8a07c46c3836506ea35c41d88d3707450dc601c871503e2361c019813483e3008c6be842f25c9025601182e3051a008c04a8d731b56038c38a8aec812b051c14681670c96021c01c81f102be00cc1ef8095085e4bc20f8c28d11b2059e011803900be10cc9438d8700660dd49378d711ae6359c6b580410762038c12280730d1e1f443739358828f051c6f481f102ce051c0119325275a37c42c08dba82cf051c432871502ce069c6ab416783e2051c21d886501c61c5432f81f10876051c43287150bf217b417e837102ce10942138e0682cf4ccc12e807f0c96020c01c815f01e64aec0b080e30e2a017c06086a70d561f443e0869b0d1e1afc0b3843527ae023c68e806f04e24b9a21ac07f00be030435587c10dd61a9c3e8869b04ba008c9928245252216b434986c304620f2400281e505aa024c6a582711a290dc636088dc828f07c40119325028e4eb44a4871501c612b437689490c96020c01c815f01e61c546998023264a017c1b8807f01821aac3e086bf086a170c2c08d930255170e02f93391b8110d621a8d6086e3017c6de8d591bea01f42438db6828f008c17181f108762364041871501c6192c01c815f01e634cc02f85c301821aac3e086bf0d5e07c421d88d90e2a170c0718d33028e4ccc12e83708b8717b42fa856d00fe37dc6ac8df5263e121c48f4371848a17b42fa856d00be30dc948854b189a0c94979414791b2038c699805f0b860dc446e807d03d24c7c0a34a9f95420c9c54f4aed848a33646ab4705894e128490a465f9b5a35641228cd88b870dac211807f051a192c041803902be03cc38a805f01821a9c35486ab0fa21f4c3e0868f0cee1afc37585c30cbe1abe6a693350255197e32580830072057c08380f30e2a017c0f48017007a34bc12282d52529170e32580830072057c0838d39264636820f8c5cb004600e402f864b019a034420c84310d5e0b8c0f8871502be00c4079810704b62b142e18de91aae34f403f80c10d4e1aac3e887c10d1e1afc99181290cbe36aa2e1c0cd0c9600e40f8815f0062096c562810700460b8c21880d10e0a08e42a3855b0b8637f2382c0cd0c9600e40f8815f0062096c08380f30e2a008c17184310d5e106402f828d15da01f406086a70fa21a3c62087051b5a4c8c69f4c418d5e36bc9918d408e0b1064146802305c610c438241f180460b8c21886af083235d46bb8d73051a07c2360c64b010600e40af80f30e2a008c992805f00fe109c2c08da11a9e0b5409486c10f5e1ab406080e101b2360c9588d1e91bb008c171864b010600e40af80f30e2a017c6e28e0702ce01f49e886c10f5e1ab446e80c0986f192c041803902be03cc38a802305c635846c98db505aa4cdc46ec0e101b223724a4c02312912f7e6a793911b052dc611b86ab05a235520b3c05f1ac2059c6da4aed8832033402f86831b42353c03f82d501824bd49a54865804635ca2e1c3b501ca1064066805f02721a0c69f807d007a4a3a256c1a71ac2356421ac5811a9d059e16a8128812b1c542f685f50ada0334325803902be00c412d86ed01e600cc95d8161076a039421b841900464c9402f82e3086a0f741f085c302ce12b403e80c10d4e1f4434d87650896138c2758c37049a025443285ad11bb363c9588d2c90cb192c26a8cb48b87008c17186ed00be381c6e08db11aba01f40f482d50b85059e37683b501ca008c992805f10ca237403e80c10d4e1aac3e887c10eca1d142258d99099e35840b38db491bb37142a58da090cb1bb4072805f279601f443248d9804635f43328d7890cb) (q (ReplayFast.packedGroup 6 0x357a3c6c41d1ac91e1603c8d248f07015410c477f877e48da039c05f00e501be02f806e80e3017c038407580be01d2293c6050a4d14a63028528829301ec0a4422d80c608b2049c0790125094603e8250829701ec0a5414f80f6053a1d3c065074d0e9603283a4811f01e404743cf80fe0f3a1d1c06507450eae03283aa875301941d4423380c608ca117c063045d08c60318230825f0184097412b80c204aa096c061025904a60308128879b01fc1e6409180f20242166c60705990b2e30382ca859f181c16742c98c0e0b221e9c07f07a518a630186288c5b180c316452b8c0a14aa291c6050a45149630285248eeb1f243cf47178f921c5a3b9c7c90f291c063ec87008ebf1f643af40178f82005a3b8c7c10ee11ade3e086b68ea31f4468c46738fa219ca39cc7d10ea11cde39c87368e4b1ce439247118e721c4236bc7390dad1dae3c7878c8ec71e3c3bf47618f1e1d8a3a7c78f0e9d1d6e3dc87a88ea71ee43d0474d8f721d823a2c7b90e991d063dc87968cf71f9433d473d8fca1e8a397c72f0f091cee39787748e5b1cbc3b5472b8e5e1d02372c7830dc91ca63d787728dbf1ebc36f46778fa619da393c7d30e791b8e3e986e28c9f1f8432747058fbe193a380c7d70c9d1bf63ee864e8deb1f6c32745eb8f7e17aa33dc7bb0bd5005e33d80168cef19dc00b46738ce6005a354c0e100be1aa2379c0fb00c24ada377c60726850f5e04383d68157020405540a78102029a11bc069046d0f6604383d887bb021c1ee423b80d208ea11cc069047108f6034823c84b3021412c44bd8c9612f225fc64b097d12ee32584ba8277019c09d40a581020292051c081014502a604080a8826b019c09a46ed810648020acc08302b1055e041815682bb020c0ae44c18c96130212dc08504b51bae03491fa8dd3008c68446e78046341a366c0231a051b260118cfc8d8f008c67d46c1804633ca35fc02319e11ae60118cee8d6b008c67546b18046339a357c02319c91ab634887d30d6a046a355c5a30cb91aa69d5806e8d4f102c22a46a38f721bf234ec0e326451a4e20692268d070d5c32e85a30439197e0768081014a028c0eb865f0b4e0c6c13f4663835e4cf232fc0ed0102029405181d903ae169c13c92228b87169c13f44db8e021bd2256c67108770c6c90644358b4e104205fc0bf09d61a9c3e886d9055607221efc63f09390f2e9c686cc86e303c422a43618f061cb21acc6eb0f821ca2156c3610cb20d62153c5b31995040e397875a82031f4436340c18516037494a82610d4502e605e80b9004603046808cf900fe06b495d817902c24ac438a802319d64d246728ce7051a01840d380430202023c34e87d30d520ab2080c02304ba09849998cf48183008c67c80231a020a9c9d68ac50ca219541af80b900fe1c54011932b19d633bc03081a7068e040c67380f51a12109406086a70d561f443e086d90d7e0724094812b05a2133c08042ad818210946844103804633d466b86550c96194c9448ce5050609845a78b47166a15f42c181031a110a9e05c87150bf217b417e86510caa0d7c180425781ea04a205ec02319ed02e605c93ad04ae02f42e3855b1af5095e0af8257061e02e49d680230caa192c32982ad05c62b6460c82a5167633dc13f81f3054d0b8e0119224855b02e432a865106b64eb401186550c96194c15381f319e209fc12f922516750a9e0118cfd00d2192c11b82e719d648946708d0884af02e49d6809484ab06bc06a424f804634020a6c0231a1902e60b380b902bd04ce01192ea817305345c186530caa02e4042825704b607d4143813301da009c14681a300f62c4c06a843125fe021412d81f5004633cc9128d35268a36a437941338172021412b825b03ea0974589828d034601ec0118cf319de4cac9a28063068e4a4205ccb83004602e468040bf81d6107c06040b9812a0c3c325828d034601ec0118cf3017e4894684806303d2109405c87d30d521ba439380c10266040460c82d1055a4a52099c067061e068c03d864b068a37bc168813301e6053c36687af0df2093c1538ad8847f1ab406041f18046343a0b3c02319d9057e0118cf8829b008c68786651a11048e98480928207198c1868704817f17e42f682fd0046192c6798ceb19f2489426d40bd8e564da205cc7530dea1b24255802319e633e466b81e9061e08fc96d8254812b008c67a403981aa00ac09a4023812a008c01c834305c20cfc9d686550ca202e41b192b12592088c9b88674817302541718023812a00e408180b9010e02fc05780bb012a008c01c864b1ace02f46b5833f0686096c1a282d1006a05341ef40bd8046359c12280b91ae602fc05e80af01760254992805f0bea17b4952813f0ada4c6456e8aaf25f64b2434092a1076a35da05cc1230171051e3d786b88247025401c81038e2a0cfc1a19321068a0b4432580830072057c07992bb02c21c5405f8103272206a46c641039a92067c6ae40b9817e02bc05d8095004600e402f8d67048a02e404292a304b6097419f834303c6499205cc245004635d405f8095007225246b5834305a202e437785cb0b8e1e0c21885470e9235dc0a18d72817f025405f80e302064a9433f4103817e021c01c864b0206057c01983df083210cc6f981f0820702fc04a802300be17d42f68d671ae609141458167027e) (ReplayFast.packedGroup 6 0x97410c82cb0e1e1c44926874110fa193c04380850986237c440820b1e2e24f4252824d21c121f62c6860710fa24ac10586f50992241c2d18931126a231e2878524914b0f242574843918e229446686070576210c1658711010e02e4955865d1196163495448438102020c08c8192900b00b411b92951ef61ff440992ab0056006c09080c30196203c40d8805106e050441788431cba41b4730849b03b24a3a421c805003600b40418fe71c8208a412188431fca3fd42b7821ea0db020c72e8e6120d611f48364e6185aa090c33e4e5d8102020c72e8e0f05aa05bc730834f1cb53dee3fe92ab0056006c090802d046e4a54409881b057e020c4078837059605043848f7b1f1e1c6c16a8314927324e4955c087010612fa954c4c30c9d417e040808303213c5e040808501063c5c130905ea5370204042827ca52b032c015813aa52700ec03745558aaa1802947c0810106415c7c7816f1e3135a637e86870bad32d60428083063235a465a528d8eb61c82945c6fd0e82148a944c33111954a1600d802d043d4a0e2c7859b11411a2e308868aa4831c44920468b85b6189c34587cea4f71654467527788b2104a934c2bb2451499601d8071274a1e123edc611057e0b2c3ed82daa4a7180c6ac52418f9e18a291ec1fb047148de9558128a44b014c05352238b2a09343ea871b0625481632882038402080c30052018ef21e2427851fb80fa0a249b34dad9b5a0c7c052467380c6079433951e781f636da8ebc07f084a1d42861c29703564c12860c0dd01ce3842276c4ed23d613ac86044ed89ce13b486151d5836a055a842c6130cd13fce202865c9fd746041dd919a874303ec0d0806127664c1499b8677269a0e8411947e38fc61f0a7bac52b1c13484431445298a1e14a26ffc6870f9534e669c83a29bfb4db42584dfb860219126fbc0f101da3be26fac4ab079937ce130808f27124e126f7c1a101f605226f6c76b0e09247e1de891e9bd7044c9364db780c236da6f4c0590a72087a6f3c059006d3796311860089b70a2415a84db2709378614481e704be09426efc1b3021a04ea6edc7630fda1df43ad85af0b0a177c3334733a49a1cca6ecc27f050605ec66b8167012a0c3c0af4dd7866218ac902866a9ba702840ca4dc98ed61fb26e3c66f0cb9371608381569b8716bc3344dbf8bf614f26dec75b1b1d36ee23084729b73126c92e4db58dae05da3d3c5230ee61e9a1fbcd5d1b160fda6d8c6070df90fee6c583fa9b5f0ffc2284dad81de029a6d5c4d1098613c26d4c7c526e5369e2c88d5c896f136425b4d8f8b1e363a6d0c46108ed367e19383169b3b4dcc3e386031b37166437a4d9988c2365e1c684769b2719c42804d918e3e49349b14d8f8b5e16226c6c1d506b9362e39e875c9b071e242774d8189a212ca1fcc4430b320fe26bdc11f08ed35e628d8519006d05d626581749aef118425d4d7188c212f26b7c07f00fa163c2c44d6da70e0d220e9c1d3039a03526b2c7d505761c6c18c4d638e9a1df26b0c2bb0631357e0fa82589aaf01fc03c8d569abb01fc03e8d549ab71f1c3d34d59a6fe189a6abc44307f105d603d8079038205d26aac50f0b151d26031874926024a7c6a9d305001a08ba6a8c07f084e1d426a6c08124d1352e00e82188bd715443a985ea9a93014c0524d4787b636141ba84169a8b015410f4d439a8a06846a14d459a8a3fac0d490849a8b069c0d181ab1fe5350e0d281a3206535061d286ff00e534fe342869a9a7b05bc0474d3b80820ec41d28d398dfe01c269bcf750a963da22e4c4310b9134d60d9810d02ad34ce2d384149a5f03242e54d2d820e06b40bc81569a53037c02383f1012504560ab815b022a12ea692c4fd0cb9348e0db81349a43348420f842923a934868f3841d23ad347627d84509a37489c0ed4d19a69a08b268ac4e308b1343e0f292f9255208b2686c68f1a13107c3a84d0780ce06dc06a4d038a7215e2680c78319fb00c40904cfb80760eec1f8807119f34e940484cf781ea4e4a67ac4c30de90956033825499e70d9c1d14cf1836e019c6d94cef838a024498e86da99db06dc3e44ceb85760c4a673c3f1012133960b4811a99c30e5401a821e8cbf03b432f4cdf8a72337631f857899b7031c19f4cd784f609e432e4cb58e361f52626c5470aed0d461a8865c86070b441814c41806a0e5261bc4e908fa07149c7812a97bf1d4495e4949929207125e7c02704312dc612e80a6969f058408d4b35807a1ab2589c36707490a060d881d684fb0a0432d827c95db165c3804add8eca112a562c05101da09e40c480a292931f9436e491f8d5a01c246ec1b72679236629c821a910703bc20580a690cb1a7c3f2c6b702350de6327873706910dde1bc83770c011f86028827b081e029a3efc1a50ea11f7603792ab0de51f6e38987088fb31c143ebc76b09dd1f4e14582410f830374022826b0f811f4607884528f93041409a46938c7e15da32fc4590d26115217dc04f030a197a179c2f30be60bea37cc6f927920cda05fc0eb017d1f0603c9276818301e4060412380f2048a361c0630d851efe03192f28f77184492947b981b64c3209cc42302711a0603286808f5f066c97147a980fa4e823d1c0e51ac506e614b81b88f431094977479f80f24e9a3cbc0552481095e0cd82568f2b066c5e7478f8336))))) (q (q (q (ReplayFast.packedGroup 6 0x4d2a9a7c45923b54d2e38b931f0e2e12748f153498e2e0ec41db9349093a47429a4c3b710ee111406880c508e211648f84877888a03440628877268b11647ee456b8e160b3a2b3c56b0bde159a43bc44501a2031443b84591f9521de22283b1076e45947e288770e2e15e29a1c0cf018a077a43bc0691f5e1c5c1c685391f4e090c44288770c5a132422d533ba3460edc8c85339a30a0ec48c85335876245fa958c24525614cc60c580a2a4f714e493d505d80f200ec048869f0d364cfc97b875100de089c094486582de2192798d33120ba05a4798533182de058c791532d8a6a1972992c7f30ea14c8e3058666a643090c400531f892a123c492531b8b4e028420b5319869e077a930c32724c14c561b583cca61b033c012926ca613033c1a58340a60f0c7418252ff8f8a4bee38582c89fcf3f9c31652f59cb638bc70581651c59396e97a8e1102d2396a97ac16f02c6383a432c86501214bce9738ea69a8300540028d40a5df019c72c4717a5de1c5a197c59f065d4bc61dd9034a5df4b8c41152eba5d60ed41dd8fc2a5d738dc1d68e34a5cf0ed41dd917a9027188417f8812a5cb0ed476f52e3888a20e2804c47f201134ee1b38d3aa5b701a474992d9848e434a968c06907660efc74952cd80d23a54963c24721a94b1673082c8a3670d9c1c248fd819e019c82582d5068246ca38bc717105623f4960c0671db6395c23f8ecca57b0abc47648fd80ce0344062845923de41348ee83b708fe23f295cc0cf018a20460ef831d03b11c5e38b863f01a2031422c919c8e2f033c38b92bd10220d0c95c9174a57b033c034806705e61884409833ea57716cc33352b78e6e1fba38bc801101a4adc40e82ff10220ae430b92b924b21f9c3f4870b0e2e0b2412082d8a5730cc440b52b7855e2002959c019004e168c2d382209ba70c7c6e9478ba49a1e2a41fc83f10460e7c41552b180d23a3c12390d0a5530914400529584863b5a947c5170ad14a261228ea6a4f70064013821ea2cb034406284588cc31a543a383b50cc1458614586c28d031a0411750e1836604d23aac367075e0e8a39fc41b07c60f341c2873f0ea9420e06980c903bd41be06485cca0db101c810c37507ad37ce14780dd26091b3e0fe823682930c3c13086cf0292000c0088df28d9f1b3c96b86fb0d421ea4002808e829f12ac0a74df3851237ca7fac1a101f604ba7cdc06103524d9a7a4c109003e04826dac0c501860dd402b8036928b0a44119493d82fe371249cc39300aa150a49ac1811b89248e219837b07b112fe09e83c7097d074e0e9850692331bf43ad85848efb1d6c3be403980ce00e2016c069047200b406a49138f8a1e4c291490f8ce248ea467c6210ae61902466c5e70599232e28785229193118427d84bd1a5a497244cc65b0cae4d723d2c58f09a222642f285e10f4a1612451c5c7027d2266268858f1bb622623d3c5970b5e143c3d38584913f04740ca48998986134425748958b5a144c2c2485f863e169c050828290ab014c055484f8c0e243a421ce8f224e0ec489447b58ee61ed240dc61f102719bc32142698dea4934164408b9036201440982690ce2022c421849b0c8a228406680cb0c3e227c2e783430b7a0cc48bc4843900a21ac06580851086217412683430662457a421c8050106210c0a09083109e093426c8922909f0214041906e908720144278843049a4aac49a484fa5564a22421c0cb010a0d0c8af480b89361912045c2691026022c49c88a30b3621ac42f82bf0282131c44c894489e709ac7a4432f841a14aa134c80504d20cbc0408085112a3d7c1309164865f4aac134832e894b11042eb432f9226134448c4269865e4aac134432f902620140658343066245d2134c4d909aa24aa045c8051016022c1978269109e4aac4658141010a020c837824d119d09a694a88051016022c19784a51b6a180c0408085005a020c2638141057e41bc78e8fe904d2193c392831505aa08dc83344a5a5562154308880509e6180c043808501062174126862920de45843e284a50e0120de3e286288ffb480c334432f90d6233415f886b063a02040418193023222fc9b187090e3624f412683310625022e405808b065e1ff2279c59510b90cbe95584e30c060204041831d0326046441b84c3065e193c3889363101d0cbe06680c3010e02042c685a124ee210a045c80b0c06132c045927b0faa4aac3bb88cb02824e7c464408ba52a201440586110996180c043808100ee0214041859b0e0a1c043b587c50c4e124449182bf09960934911906f20423d248b0832f065a022c0b291e7083610942794f919f363e440b28eee9fcf1f1438593629fcb1c443e786269ef7133426389069e6f169432e4f1781020214141827d0b4a4a12730c7410e1d397615c82ca9bb30204041819290d70c74040808310d536d69558836996b180c1989206926336d4327490f8e1a1bba425c2a91095237e3e2870b0ddd22761308f36900b20141834899849a32d2440c61110fb180c9c0486b83aa0642421c595121d20163378805063a417c1a781d5108621f4454886b11020aa44444881869e0c7404288811bb121f6043831d20be0d3c05c81d50cde02040418607255619740c9858d023221f4440888b113222749b184c30e19220600d802d2536169410f487d8b1a0ae4303801b005a) (ReplayFast.packedGroup 6 0xa2c33a824501c60dbc0d488ed22ca4ab466c82d10d623f328d5c62924be0b2a7e6c0231f9a46b471d83410a0a19741a7881d01a2031422a85a727190d06067867106814146071824505161d446db868f000601ba476c67506de01a403388ed231a40ac8978e25890e3416122887a91db0dbc0348067076e409c89492890d6311f443d467580ce41448b286b106de034406280670032009c71d91ab0dce3b2c72a84290352121c8dc845511da195c2d3840d0a0a4c8444982590cea3892476c6e70fee34140348e9700ce3954765805d0cba4334913863b11da39dc49282b3068e0b5c93a51b99dba46ae1b786b123724d9474e8ecf08f6053486691aaa55f03440148d87255e02e28dcce3b01a203140338019004e11548dc86c91c9e11f495e865d0a0a169c20688932642096433a8e1ea373031406884551c7611ec1d7814523724af633891aaa3731b1c00c80270cba14142d3840d11264c8412c8e1d0ceb1a0c73f414581a2033c0138e9d269e102c1438893237219740a28674a37319c415588eca27337fc9b94e3b8cb24dd428246b186de019c3588e371c6638ac71d8487075e38d474e913923574af443d513981a2031422c90cd8ce219741aa8504a16b42d48668fcd077e3f2a866c3b7076a3f6285ad3591c6d41467538e4b26b63ab27c5c47d10553dde243882a9e674dc479983b7076a466a799d18d077e462a48ac4f51dba0ecc76b4885a38a0ef48f1481787620edc8e844f5876e13d227fc0671cee3b4c72a84eb090e245227ac3b523e10dbe960888506de3e2c40b84ff1eee13d49ba850889eb0dbc7c58817258222147bb83b7076201a4033937509ea42d48c09039228203840cd878f048a0a2c66c82d1261246aa431c1e90d8513d61b78f8b102e4b0444283b71eee4dd4034806709ea4cec866915920a603840cd878f048a0a2c66c82d1261246e227ac36f1f16205c9608885076e3ddc0348067004e13d480e934f048a403c43893311e2609ac4314871804a006418f812089eb0dbc40b92c1110a0edc9ba84f500d2009c071887121424d3c0cd90d7007e091c03786950dbe07241a283472272033c0348935067641ac16887dc90e34b0444283b7102e0dbc7ea83e107fe21c4205825d1e66414403f8f7090e34b04122836f10e24e3a9c9c59f04220b3c98fce610a5521c698f8870a71f09144314f33851609141db802707c20ffc8288f331ee24d3c21187af1e75414612280e3007641427bbc4ff1eee0edc1d880230cba3a748e74f77876e0ec41da80230052006401391f1239219749a7853522260e542d3840f27023dda442d2c11f160dbc40b88849d3b03440628e9c9a1f090c687538d8556201a438c2ab10e14e26012801902414b6e75e80e300d2434c7a0803f04d641463c293a500dd3af612292da910b13fc01180d1018a47841de83bf2386477428293751d7913fe06880c500d2019c02e802701c622141da83b1076e455c12291cf23de41448fa934f09fe115488c90cb07c2102c01f819b073a3de2442c06922960a2c122938901c622140d38cd8910b19b49bd8884a713019c82252c1902e4b029c0c26b100d4dee3f19372a6eb009400c818702414dc67538ead07663aaa9b6cea104c2224a9b2cecf075e3b121cec28b03ca09ac1ce5331818a0064998439d8246024c1ce869f269a08ba98fc02500324c7a9afc24122c14d76013825d04b239fc709825f1c2d39fe130826b1cfd4c8647682ab11254b06960882a9d7b197474ec40908a90f461e8809484cb107402e93211d3a01f414887510d3615e406880c5005200642d185a50a6e029c1ec8e831c3a3af413283e701254c8601382590b4a15e240bcf8b091a126c406c82b1092183c406881725a33f949b1505da39613ec85b4fdf88aa168c2bc4fdb863e226a7e7c0cf018a07640ef8161030a0d143e98f6c9f8f178c1654fc58f8a1c2c72e4fb380d2452496891469f43441c1df91049f2f477c1df91e29f1713d441c4e3d9c6e3f4497580691f5a00a400c83950a724c847d2436f86de3f3a184cf951f3e06341848ef486df3f8471e84f506de45941d883b51f8a3e2c93d8fa69f1701a47d7824310fd0dbe71e83b1076e0ed4034806700ba3f7c7ed8fb31f163f1c27d8fa11faa0ffc1b78f97261a11ac25d4fd581a2031422a436f81f6066c07083e107fe102c7ea8efd08460db60b2905c861305943fd4233833608fc9b386df253e066c11982d106120d140e441eb83da07ac33d42d78a960a6498293010756004c1b7836d266e0b5c16986270cf61f0a9adc47f10554d6671d83b31c714d5e22c8e3889eb138c27a531f863a048227ac717263e1c5c22284f501a2031422c849d1da54d5628785910a494d4e28b853ea697090474d53498c5a0f1445cc74f0f9921de2bc85770a2e150a07fc28b00ba4ecc8b086770a9a152407e80ff0cf61f0c31388488d530c7418544f589ea1c5c24e44f5a69221dc222802726960edc9a9862d0f8a1f34385876b09ea13bc26184cb0d52081c9a782cf1b7622e247ec29719b11aa606880c500d2019c22c904b22a2444c0cd803f04861aa41a2806922a2019c825878f05a223f29a9d34b076e0ec49a48877088a1c5c06880c500d2009c22c915123924d3c889824311094d3e29c8d44a6971c5c98f844501a203149a75349a692)) (q (ReplayFast.packedGroup 6 0x173475940c18612008c05f814506de017401382d70d923aec71b8ecf0c7e342c70f80470d52196c4388cdd27123a140b0930704b20b4412080c11d3d1aa675d8d0b1c3e011c06d86c9033e06ec44884f90d521972448ce1f1d761b242838ec90cae19c41f88cdd082e23a414382ab1121342e31f86c90376313468285070cae337443b4d0589f2372c32e4c4d90e24cc2354c0d1018a0174013845507c2169c20082591d8e3a7c2128c4c85af051401180bf06de34140dd86570a0e372c354819f00ce342c72c8e2901b60b5a6e5c0d1018a103422a4d0b828a126c0dd88ed1a0b0dbc4888145017e008c354865d09f23ddc492c0671c9a0eb4729491ba5d638e2488c0d1019e019c01480250c961ad46c3926f090e0b8c48848ed8cae23b428342d780f2051405f802306de121c24d84290612123402e8d0b1d8a05341d68ed709f219742c6892505ae22d63168dff0bad224e03386b51c9a0eb47298e5909f218fc71246a980ce224c7158e59271218fc3544893890e009c44988b5123638fc714887104b24db248dc6550cb60064013863f0432243c18548b58032009c13c82189127121c32d8d050cb638fc746854510e2224c45a8211123519d6067802511260c7c9c481571c1638b403c91e68613008c05f814506de01a403386c11d263a3c7238e311d22121c1d68e951d3613e431f83090cb621c466e933126ba224a184c0690d823892011c14500d2008c184867507764aa48948fad228e453431f83df09f2372c712c8ed0cb9372e034865b10e23374998880721a609ac7a04d25a6ea3492682c63f10ed337631f802706161e0c487849c989b0a44130812291db03440628fde903b09ac049480d89f6459233ac309004602fc0a2836f00ce45ec7e19035035219d48df80e5083e471431f880d103a42cc9ba84fd0cba3374034913d048a0a2c4768c4d045d3376034913d004e07a40f2916b21fa09cc3c148ed80d244f4145805d269a4a7c98291fb00f245ac7b382771afd20768bd91c50c7e46fc24681bb1092141c338881d0ba60d1c93a480d87be47123fcc5170a7919d605f8309028a10dc8bd848d238a0f0431f874510921f2c316430986de051405f83b11eee12340339025207a18fc40640bf828a0c24238836f017e034406280670cea0ed422a8f771f0d19d60a2830908e202fc1b780671c56121c48180d1018a11542208e38861305142388308873b019c0cf81a91c850c261b780bf08520514034805d06121fe41ce81a9090e19d471f8fdd1f6a0ffc66e8fd68ceb0dbc05f81450cea0c243fc839d090e0df4246863f11da0f143a287cb0c5a2492476c1450cea0dbc05f83090ff20e7424381a9085201a44768d050816101c6e58fae9a0b01a402e8ef91dd60ffc77b8cdd80fe4142476c39d0c7e01e424381a9085215e429c806900ba41447d1824710f50e761f0842900ce3e1c20584fb1dc63df40cf80671c56036401d8f8d00d23e0402e8019004e0914145839d024633747bf47f9861202fc1b780670ff2121c8b28f868ff30c241b780bf085201a403387f911da45947c38faf0352341477c84071b973f4c03f805d20a134168b283e101b200ec0348faf00ba0064013824505160e740918fa719bb097448ac539043923b606880c526891fe606880c526ad0c261c680bf076a19d471f8cdd028902fe33a814506de0c243fc8fcb1c6e3f4448a863f00ce3e140d4841f01ca01a47d6805d017e23b4982934d0af214e47d2824303ca1ebc1168f9f05a20b54182834f1f8102fe6828f9f1c7a0f8405f8ef5080e35da05fc0671f0a38dc48a81a9083e039402e8079007602fc0914d059fa218fc36480cf018a127423584fd097612f471e8ff319b30d540be81d6922b01a41458fac91db034403c807f1dea41b47e447f988e205121a0c5b30a9d0c2633a814506de459423886c91d3a13e432e84fb019e031401280191f3e0d046d6849b06121aa40ab43419c6e019c7c280e1035201a47d684e3019e01741f083ff08163f2477a842500760d047ca811502c233ba1a0c0e106811ac645c83c08ceb05141b7806708e23eec7bb8f8289ff38cc7dd83b51f790db61b68ea7077a45ea1b6c3b7075e3a921a0c0fb06d905161b7806900ce009c0a28f33216a19d43588429122a1fe47698e551d2e03ac14583ad090e3b043fb934f1f363a2494f81e5048208b416882d51d6a13fc1a0850089ff033c062931909fd1fe6358847b10551ac60338ecb1f16393a33ac0670cea3ecc35883bf208211f468246b19f2e3ecc033802723b6410c1dd80e5083e091414581a923824d3c7d0803f0d623f3c85e84eb0ff21eba358c0cf018a017428085030ce2075c0b081851eda01e41358dca8ceb01a403383b7076a4544712904a828b0dbc06880c500ce017401386750046459435883b1076e05144768f892072414c71d80e3048a3a749a79227201e1154801803f07c2102c0cf839d1e2523b61b786b1090e19d48b283b1076e34140a2c0d1018a01a40338fb1203a45048ac8e3b090e0512358c36f0cea459406880c500d2019c35891491f5a40641de847d1c7644f40a2914c8d630dbc33a916500460344062806700ba009c35890431f0a0ef471d80e3048a0a2c81a90471d3a4d3c913845520163ffc1ff803f033e40fc03791d70d1d05160a284548d63) (q (ReplayFast.packedGroup 6 0x19c348931d007a03440628e9d0cbe114c1f0840b07e63fec16b8f088cbf1a5436f80bd0046019c27184f90cba0fcc7fd902d033e07140b781631e1222e47f443f380461fc43478685017e03d41f990af087306a4243812a87e7008c07a868f0d0a1a4401e80bf00d201743ca825703360e5c243839b0cee44c4115c22b0ea109e63478685017e0ed41d883b70046019c8c0917f204a03d413c84fb2306429c243879484f302fc1d883b522ca45fa05fc0bf07e6008c13c8067204e10e4406918b01ca01a4894805d231e06a420f8cdd05161a74992868e8873019c1f99027231a3e2c8c743f388720fcc13c8023017e00f436487c101ea245459a865f1f660914145869d0d1e1a4496792a724f63e840f2822f0a8e2d3c1c68572969f031400c8b4f01492cd636480d1018a006459a8f9719ca114c6d69226922b1f04071811900d201746268f9719de45348ec828b0d3a1a3c48a91e499df49749104c4d8f82038c01e8c4d1f66091434e8691263a1b8c93d8fa119de3dac1df8f6c99df0794014801919de09ac1f082130a420e52626c0d1018a1154626927b1d7931361ff83e101c600f4037868f0d224c7493d92db05163134677c0270126207412e826104b2437a626c05d1ede3da448ac1a923ad1f06071803d0d9201a40338019004e40648218245077e410403790470d224c7432f8f0d1faa0f84049825d04d62454805465f81a2031400c865f081636b2181c1e505161f043fd83450d3e4d34181822c91d3033c062801903ae076405180a5081e243a419c40f07291fee135808e887302fc011827907e620cc954880d0ff649ec31f803d00d2019c80c80f500ce01a480c80e50fe2017475e806f0d1e1a144749137051a069c3a88439083620a496d8407228923a60338069203223a416881290352452a474c34f060920ce05f8279101a01a495491468ff71fec3f8806900ba45348ef91e50516039434e81a91a191fee033904687e709e405f83f3110a203467743f384f202fc0118d0b189a18fc24e80bf004609e46858c4d0c7e34944248603091a00f436480cf018a13f43fd865d06aa075c3f288e9063e05f40718417100e0c14316882905a21f142d087dd0e0242341f98f228ff702fc01182791a16313431f8849091a04642c68d3103aa1fec301847708c220ac419860f098e3562698c279017e008c6858c4d0c7e349442480f5091a00f408c80cf018a075c0b0862d0f861db408d84770d66117441586850c1e122c0d4812905a234c2692c06725e24102685c119101a11e2677d1c50776477a672cf971d3a2212626cc4d077e0ef48df4c4da3820eec8ed4b359f2e102c44247e5819e03149a181d709fa1a2e0c4865c84f302fc13c80692552427a13cc023017e00f4034806704f231343f280bb03360674813901920820efc34e82452086411c34786910c7e4b3c953811b002203e4116868b10911f9605f802300d2019c3f2914720822cd434e47e5817e008c070803d00d2019c22281c50dba4cfc3f24cdd80d24a248944b3581ea2cd2626c2790046033c012816102c631340ab908c989b00940b080cf004602fc1dd815702c6058407080c500d2019c02e80191e6241a47f79087014a066c203908b00fe106c5e7c69d05164b7a474c31f11d123b6222885691d3246c75e48b9819e00940c1815684f309e40cd8067033e411213cc0d1018a09e422c46dba74a1a7213cc0bf004623a436e86db04f24cfc01e806900ce1f9634e901901ea1f9236dc0bf0046038401e86dd267e1b6c98e80d1018a22e447687430121246e00c8bce91db01a434e8f409173033c0128161117123a627180bf004603840678025038a058413c88b982ae3cc213cc161018a0064052840b080609e436480c50032029420581191a0a11e213cc0c502c20064051816301c200f4067806900ce0174012827504f2055c845906120e6421c8348fef06d24be407a88710d2102fe05f882a85af05bc16b4891818a006413880a290e301f40f4867685af036c04840bf80ce393c05f82d690cb010c67240c18cba0d5418540bf891a02fc0118119093621243078ecd09b20304419837d1b411aa622088288ceb05bc677436f8be211d2184c04301b6219216bcecd08fa3b2a132c53d028b17ec23b40c18c4e22e41e140bfa2ca4b8c764402381a203140608459004602fc0a28ea71d4a0eb47554145817e008c0a28ecf1d8a0eb476b4145828a0f7c060c023017e05141b780cf00ce0174013830901820b5c13286c91d7639c47278e3709f634940d48ec905f6107c70f804701be0fc4145812304ba098412c8e9e84cb033c03389110cea38d47268e6f035213ec6928ebf05f6126c7628e1d01be09940228e830a6e15e233ac0670d5213ec72184871c5e39ec31f839d09f22444214828b11da197466e8c4d26ba430433a46a986ce0eb4488842901a2033c02e891b124a39d40d484871a4a0bec71186a90e960eac2a3854b0b9a3b62354c0790516037412942fb9afe09dc17d42d78182008c05f81451d4e3a9473683ad09f63aaa060c309004602fc0a2836f033e030405e8e331d4e3a9421483ad06ce3aac16b86a91c32313468246a98d4a0344062805d004a01e406d804704a60a5c22a8ea307c202440b0816523aa397a16bcea700ce392c243842901a21d2c1d585470a96) (ReplayFast.packedGroup 6 0x4bc1d0927b1c890e8603380c105a601a4723824110010b4e0608067017e0ed403492a9203504be033892507620ed481b40c1817e1a9c060812f07620ed416983a107be41721d0c0bf025e0ec41da80c1074201a489f802300ba1f02169c6a705a602fa1d0c6a7101a008c09787f1017e0ec4060806900ba0e841ef87c122850f7e7bb80be874301a402e90b7213a06a4214848720a10e6e0bd80a485a70b4c24e412f8d4e08ac05f812f109218fc41584871dbd04be06086a7091a02fc011811900d220ac41f8487091211dc31385f10bf61f0c2b692030b56199a060c6a7091a08ac1be80c1025e18fc42493490d4e08ac09780c1100218fc2bc838d0a723f5412292cc860b12f46c2412f8d4e04bc271849d025e138c05f82d39eee1c5a097c12f107109d62cb85d6825f1a9c24680bf00d2126c415883f1092121c24485670b5603fe938866681831aa401180c1088a1fc4074819b017e0ed403483e1025e03fc7148e9b080e3b441b5841d076a03d41458b4f073e121c244848305a504be021867481ff0e3406086a7045618fc4248603088a1fc407480bf083a0ed41be848d107620ac1cf84870912120c31387c50f861e4c07f812f033601a40f58e98846709d412c41eb83ca4d7a097c06900ba39f40f5828b046503fe10385970a55030605f841d076a1a9c11580c101fe04bc1ef8e7a825f03140148019255e4d0c95c8865025e0e5432e85350b4a029c714412f869e4abc0348019004e197420784050b46169c70a8e291c363884341863f0ae203ac14581a705aa01fc709854704821efa07fc0c1017e0ed4353822b004604bc95784fd01fe0c1471488e9081e07543f243058c7e49ec18285350af10c1631f92af083a033c06280690cba0d540eb87e5063e05f470a8e13060a4d74707804903ca03ac14582d10fea0e8207fc6a709fa08ac05f83b5004600a400c839509360e6c714927b01fe0124709439ba55e031400c88e9014e07542d287e481ff1a9c014801908d60e5411592af017e10741da848d00d249ec29a877d0cba12ec1aa930d0fca383c7108e1519c6384c03d81a106d6079412080eb01fd04be20e83b5018a01a401480191cd639ec70880eb051604bc1ca80a70a4214e412e8e690092079412082131cf21b9424387f71f3504be1da8e11080e39ec31f84370735030605f83b5086e1a9c01180f50456010c09792e30936030473d8e7307ce20a41cdd24b0af1030624d802900324abc27e839b072a201c29a80c0900f0ed476892e507ce121c481439b81be022403c841d076a10dc034805d004e104c2d3825907363a6c7688ea125ca0dac148887103524eca1cdd27b1cfe201a097c6a7017e08ac1da80d10052361c097839b12120e3466e92b91cf618fc66c4cdd8cba18f44328cd9876a15e473d4909825e2422432c35726850e6e0688029080a0f62097c023017e08ac35380df00860ed407a80d10052126c1cd8e7b25ca121c09783d887371a9c01180bf0456126c01480d11b0e11ac06f8043076a03d406780c5073649ec27e877d1fe604bc1aa848703ae3a2c18f93808efb00a40688d87019e031400c839507ae14d425e8cd90cb90e6e05f802901120ed400c877d072a14d429c88650cb219c41cd8e7890cb10dc283477d886e0e3491f850687370a1c2439320825f00a40688d8707c2033c06284fd1fe60d540eb816102fa0244182869f05a24bdc7fa812f03523992169c0e90336107407a805d26ce0e6c43292ed253e4b540e481c505a617542e982af02c605c48b0930f03da1df467f92148efb0f341e784b10efa161a626cded09ed2426220844512112d3e0cd80e71b6d2cd627c865c922b01ec03c807d019e009401389151c1e385c12c831f02ad245603d807f018a006445c8dad0806398a1cdc6bd07364eca448d3850df647ea432c6dd0db24bdc3a8839b873604aa3e0c19b01c203d434e824505161a3c99f8685259e1e541cf839b1aa51a9e05f86a7076a0edc3e0802301ea1a9c05f8f77017e0edc1d880230232473c6778279017e008c01e83b700d247d48ab8f7923d601e41b5869d0d1e19cc93d91188f8320ac24391ee8d4f1a9c9ad80be8d4f02fc7bb8eda8cef046423c465f8be217fc17e422b80ce08ac72580bf1056121c757427981a20314353422b81c6008c11580bf076201a413c869d224d09e6011803d045601bc13c927b25610fce1ff845484f308ac01180690d3a44ca115c0bf076a008c01e80d1018a01a4033805d004e1a4498e827926724cec899902f233e08ac27d80f508a60f841ff840b23323d841b5809310e2097412c916684f31a4413c83f30cbe008c05f83b500ce40a407a92a7263a00f406780250f822d3c7ae811b10ca058433b47c1819e00941f084071eba02440b081690cef055c840465f804602fc1da8067205203d4034912d0d224a9c347803d00ba00a400c919500fe0dac339887121de458c29c83950236058444892b308250fce13c822b017e0edc06880c500ce0fcc381902a87e702fc1db80d1018a1c0c05f8f77234108ae34786850d22008c01e80bf076e0464034806700ba1fc432f83f3215a40ac8978cef04ae066c07a919708460dac115465f8046019c3f8868f0d0a1a4405f83b5007a01a402e90ab205244b412b819b01ea04ac1cb839b045708ac33b43f38046)))) (q (q (ReplayFast.packedGroup 6 0x227624687349137187c2b14899a49a0b3a449c56b0f89221e7f58eac8f0f1ddc3c348858042087a43fcd6103fe1bba3f1c7e30c4d21ee1cf854e90e316bc93a48659f8a18aa42bc75b0fd619a2424c2170a8521063e39372907f16cc842483b835a035241cc7011b5120ce2cb864e9057182c43e48298c16484a40ecd5b1b1d205e063825b0062055a406c5af1969201e2cb8cd490034dfc31647fb892235623fbc5970b1e2f220a4c28d02911fd630b8dd68fe3067c61b419d81ce06721a0c61306811986072866085f7194c17d473f86d21cfa3f2c25f11391f4e03c8df28f83018c86147b981c2071209cc0e502710e762cb839c808b011440e47a9902e22123d2c5af0f49053e0d2814e8f43163c6ed479f81be339a3c2c0431a7912de22f84b68eff130c6c0477d8b32355a3a1c0df19f51ce614987a88e2f01943d046e580761e7a371c603240d02fe20d80be85af010c16b45298b2214a236dc10d21c11aa62c7889484af018412b46a781b21e122eac07b00fe35d46b9807d1ad64eb46b392871afa17d42f685d482b7192c0ae803302b6034c6c281b501711a7636489110dd11a0e1ed83d908c21a061ba84768ceb152c119467380f601f46b045d58a9615b44204571888613ba27ec21104d90fee08c82ce87ef075428343df80fe01f46c7439d841e14921ccc1bb06c50c5e1cc8317115e163403f80790b4a169c46088c311620e0c1fd8d5c862f22bc2c6807f00f20e744588441062e22ac15588870b4a2304461838307ed0c5e1ce88b1099a21341ef88bd11320c8c03d807d09fa23149b987c50e3a0c5c45344fd873a22c4266884d07be22f432b81d509eb126c282448988e617c432243df915e163422284c91162168c46088c31aba4a743d983a18b5e175a1cec5a70733221c1548868860700c400e821e85a717f42b4427981c608ca137c4330b9d08ce6a08680845707a44a242138b1e16642cb8cae82e316cc2d78c92825f188c28b856281ff03fc76b877f1db903fe27a8f9681a318041bb80c58a3e00da060c60b01fd02fe1b483e3079902ee29c8059043a15e413782730c72197202ec24525b100a6014805d1462083c51c405d841608345234029943a28ac1088a1e804f167429140238c1a143448986288033019c00c8069018202fc01183b725524072011c06700d2395472383af1c9a396472b847b24f63914120887a8033019c06086b5045602fc06780c500d200a400c80bb004e008c02e8e471c862034432934303b204bc1a2816125de49ec722865d0fa614d44198e0c80bb019c35a80d1018a00a400c83b500ba114c0979001209e0e54432932c80bb03440628459076a017403386b5025e400420788650cb9017606880c508b20ed403380cf018a01a4097901b2002413c788927b26860764806834502c21f4a011c0bb00ce030405f802300d205c401e83b504260f8402e916520363c4436d82d680bb084c06880c508b203841da806700d20174097901b080e412403f842305161a743478751033e4132109c0e1076a00f403380d1018a01a4014801908a604bc80d904f072a148429c900d0486079497c8691263a1b8c0ce821316e23c420b8c0230182019c0b88e0d02de06ec01380bb02320344062819511da116472941718182019c67480bb091a08ac05f802322ca04bc72992ef088a18fc49f82790466215c0b8862d0f8a17543804279a5de019c0348e47005200641ca85391c8a090443f42338182019c05d91651ca61114050889b055221fa013c0bb018202fc06880c5004e0df41d884591249009e05d92b900ce030405f802301a20314034805d004e0b4c7238e43046639341818e5308a609e41f083ff1c1a3944021842306d60b5c34d8739079a127c9868e410f720a4412d8e488607030403380691c8e02fc011841d25de1114074927b1c8a01240f2828b0606383445c83a11c820c7c0b1885686071114011816f04d63f6c47642d3a572019c034803d076a4594097904f203649ec80682432002038497c868f0d224c74967806700d2406c0f2828b045e0e640ce8f1111723fc403d80f70ce506760b787fa8177030411580bf00460b4c1ce83b1017600f427c84fb09c6019c35a80d1018a19746828e9d1ffa40ec78580e1033e1d0c33a40bb876200f427d80cf00d2019c1ef80bb015e0c0c0ce819f20aa40ec819901f24f60d2c19d901105a2343a181c0af00ce033c03480251ffa3fe4803900504f218fc93d81a51e063fdc7f1824502ae058418143df876200f427d806700d201741ef8ffd1ff2401413c84291e0601e406c8483848a0a2c97043df876201a4033805d01c20f7c7ea84832076405c785842911723fb4145869d00f64b7a241c06700d2017413c83ff1e0a3c54787842900fe2f3a1efc0e1007a138c33a83e11fa90e7616984fb00ce030435a822b017e008c7218e57073a0f7c59a8489122a120c70644898852019c062801904f236b445c8e4d07c2100c72083671ca203dc0b184ab079a4afc0a5448380ce030416980bf09f6395c1ce84291c86008c02180db02de019c0348e4700ba0a2c9d9931d0ff6023c722825d12350f7e32d8e9d11250e8611980c500ce017400c88b9014e028c7208407031203dc7288e4306d606643ab423380ce009c03e80791c9208cc70642d381820b4c03392ef017e) (q (ReplayFast.packedGroup 6 0x104a6b2c6071ac91aee19386baa07f266426c8996a07b0c9c189503b855e2b027edcfdb140213644fb5039858a0dda5ecc329064e2f6281bc1090216180281ac1b1067d07fe377832703fd40ce0ef818ca05f237c9b94cdd89a23372815c469097940168028b98a04b11142218c6c90832104991501f8b5e491a80ec4d91fe9406e9018dc29f670ca47d950179302124c4bf501188021972806d31f0591322663984c51911401e26c8f66a00b13645cb50038b5e46a27fec24b1ff94006231838708e53ffe50484c513e53ff61e3858a9f8b436c87b858121d937f628785849b1310cc6c445658c461592474c79311d1199e7e287d4889f185426c845f1bfa199a226c44f089a03523fdc6030ff53fe62628caa818b14740624f0986fa3c227fbc38708ed3fd64208f669fe712444c04d638232358a708c50f0b2238423f1c60b0fc53fc614680eb25213fbe23b837d1fdb4b142944d6386fa11e2259c777096522469c5844a89b703ac26d47fd851222421facd6307e91ec63fe87b09fd7185422f84d91bfa19aa7f4caf9098a2c1271bc20f1c6d3f8e09e818e9fbf110c6264fdb89a213544fa485790ae3f5e28785869fab16bc2c348c7841e231a734c58f1cd13f4e1068962918f376c73088c69fa30844706d2c5118d1cce39982ca8c37144c30d85ad045215426d6c6051c1936a66d48dac9ad718146b548238c1e208a7e7c111026d2b9615582a915c933762618cdd095d3f361be88769f9310bc1ed4fc7878e0df42084fc58eee12c27e1c2af15513f067e08dd780a6064a5a4c61318f92b9e5738b49055e2aaa573c2ab15cd34ae0cf81ea95cf0aa457346f78e0234aa0f3cf031bfe498a00bc1e7002e1bdc9c24bb78a2e1502593cdd7176e2c9a7e0c18f032603b40534de58a2e37926acc64f0e220b242f18d589f6b185c33443918b46008404e83911a190d661ac83369f6716bc3714fb18572184416c487b8102021c06180cd24ed208e28985ad10f5006600c88229f5f110c2228ba09f5b047423b4fa78a2616b42c34fa59326123c4cb4fa389aa13445dc4fa1933612444cb4f9b8362063a400c60310013e5e24e84729f1b127423c4bb78b422eda7c5c4c909862eba7c4c491092a276a7c3c0c30196077c82f4f8593be124c4fb4571899215c27c1c60724513e064fe83c913d13dfe0c7819301da077a7bec4c909862fda686cd0d08293de622184c90fb13dde1c68f6f86ea0f623d2c3c90f493db62678cdd23f13dae26a86150b5e199a3ebc70509aa123c3eb4f678b5e4c8a323c56f0c8d39ae2c78e6a9e83166c5994f2383a20d7a78ac5b3248d30de22e85e9186d3c4e15c86111d3d3c462f8846b0c813c3610582c89e1710c422c4f0988ba11ca250c5af0f8a1f0c94e92031b1e12849914f0589b24c8a781c5b30bad3b6626a849101813b1e26c86669d7b18443144c37986e11da75acc05098a2fe274fc207265108660fb82189d3b168c1c687f89d3316bc2c285df0cd13a2e24a88009cff082c6ed4d738c2235ca73ec211245939ce1088e638c16398a737c4cb09922a02736c37507b939ae2cc859b16cd39a62cd85971701399614792909cc74dcc90987c50bce4bea72bc119091a224c3164e558992130c6524e538922125463f4e518992130c6504e4d8422083c5554cad9c9a13142618cac9c9b33142648ca6919b49344664e4b8c46147c3004e49976213145de4e358bf617c471a4e439c8629142638bbc9c87130c2658a429c8310fc2774e3da25a09147554e3b995213146604e3784222aa271ac2350ad938c690886269c5f0e0c7044e2d86ea38ae02b83949c53144c43d4e2584162c326aecd5d0a51388e7118e5c83d7039c0f54e2382324972710c4cd1451387e70f8bb1099a291270fc4c90996290270ecbb3099a291a70dc4611c2f016402a847688b7116c3164e098b2238244654e158b3e1c02550c211041e2a826a9cd530c4d384e91588ca9c1f1c447074e11841a484a707c5e3059138361088d6a9be703b405142698c0e09a26f6c4d50ccd21ee1cf84930c4e1f2c3a9854e8b7b144c2de887a9abb3984167462b9aba18aa6edc2b9059136a62c88da89baf16542c98b1c9b9710cc06a4dad9b5a167c2ce8b669b5b2e042d08cae9b5316542c98b629b0710cc2b64d8180a202926bec42f0a0135ee21b85009aeb10bc1ec4d738c0e35626b5c50f0b22359e91585249abb0ae497f49198a1e164448c4d5787fe10bc239846308c236126aac4930c4d354e3e2877923f1350621784589a7b187c2b64d318382282a537c14114dd349692f862c9a1f37242774d0d9b0a10bc20b4681810e00dc09086809a17282c682c49513c133fe0e0895c99f70e3c6bd4cef8636371a674c1070241339e24a84931979339643b85448ff7183c3fd4ce38062096a492c0d3124933763bc8d8299b304649b14c93827a358261bc11905952f3e15c82cc979319b432e4b718b2235521bdc37b1b0920de289860d0f7a20da0ffc1ff19d52d3e3039268966b0c9c9b9925119d528e69b18945a4be4dca49fc433124b096c01a8d84923722e4420c8410fd1245692a8668922716cc93a491181e21162484c7010dea1f149268fc70c51240e2b7851711351fe62b787f891db4a74474c7b30bad230e31f8e6c918311142eb48b98c264aea453c50f0739) (ReplayFast.packedGroup 6 0xb262f382c8a6af4b0c3b7534f8b2e398a37fc6ff24514afe20180ef257d4d2e0ea8504a693102c6a4479581ca1e52709c5911c2535b63088d6c86b3268c1088a1684630a5c16a835904614d1631182fca6870aec1268318a677083c8175339841a4d52692c1191a49413e17a82f9036e413c09a4d25a6c6123469253318c0215b4175c1fd05d5441674383b72209310600f8c4085d70bac11b5329841e398a992c5172647168c1c6853ca643169429f5319871a11ca987d0d926963a3286cc245048e4362727c05f1c9d4c260719308a61b1954329827f213d4c2607380eb1ce9393e03080651c9d071e27581c6a60f017c0718289047d4bfe32d8190a48b07cc6a2505b8c96197282cc60f099e49127cfc16f0086036c04785a105ad252607a819b12913e766c3837501713e663058e089e3b015c2394f1986620afc18948a588be22925f0cbe120b23c722a2c5a30a893a66083810b097936ce0428db297c305bc78e47eb82de058c78c468d983a0cc45f04675885619d22edc0d900e517662c785d90eb6161474c85db0d1917663f586fd0bb219a27cad0f5048244ca797c50101e21412790cf2102d2058c7974f219e4205bc82d4f8f9f1e3bd2796cf2d1dd53e4e7c981651f393e3e7cf81651f293cb67c781651f313c7679681631e3941660b49058971f4bfc5c7820b16614bfe107820d16294ade01f92b6a5f700fc03842e9847a08e417481fca5f34c7c166402f805e0e52978c03b011d4bbe74683b722154bb612d827ca5d703ec09552e5a06e0482971c1f71a894b6e07d814aa5b30c740c8525f8926183c313925f1e19473e0cd91cea59b156c11c4f6f87fe3dba962c49f02b1088629c8220a58318942bc52bf885e115295ec2df05d24aee2ab8600a5730e540198120a56f091c03752b582b6059a959c47f092d4ac601d8070a55f031c069845493b711fc4ed4f6f885e3dba956c08d13194aa60ab927b803a49ea944c2bf06294a1e02c80370716088278dc07d00f63c6a299c533044149ee0198394a07300d401990388d4b1cac3525277933613544cb52758a2e4daa7f8c1fb046d3dfe7bf81af031d39ce00780150d8535f64e581c112a51086216842109dd35be6be84ba8443016411048398b3639ca41bc5af11d24d52013c4410706175c3da80268df347f423946b1883e06ac7f845518d62189a2a7c5970b5e4662289c4c70e01129e30184cd107107be2d7860b0c06144c9b986e310820aa43e287cb03560abc15082b1253a1d4c3438d6f0d52161c2a785511e061094032836b0452094c0f78103106e20e425383e5079907be18681ef0df24e12938c0eb083e4a428ccc50f0e821d6c8cc8524a11716bc845835e91db23b42c2526980b2421a92ac54b232109e61458278a4a3163c2cc8afe912f06b404180f1112d48fe0d68156a46305ec0d68157004a3532916c1fd047548ae0a5913700e11d562148754a453108c1b583a2a42b03dc0cc814a923f13a40cf87b886a700f448f434d86a60d3432e4d3f85ae34fc12b51e7a3ce1cc2908c60f25a1481e312849ca3f74adc82e51f989921c028f5c49d08e9479e38e91d4a3af05049cf51d585760c528e7c0e103864d0403851b9857619ea61bc70b057630dc33d51ad9d1e152c75351999fae081c8cbc24b04fd45ae31190e10bfa0bf28b3c5a522cb05142a1419d808606728b1c0a11a6537f62c88dfc9faf16447eb43f78ce20fda465c591119545862d1937c808b0374022478581b61e123bec4c90ef9436e2d290daa2b301849764d39833641b23cac3bb008201c2330c661076a48cc3ca8013000634e270ac6051c29455e2778dc90cd5453626286f49b6703c46d94d6d9ada18a2399c73320b9452e12d8284a28b134492c50338102021c20a4edd8f523b727c5c0830102030c06590329c933e2c724414981ba052289fc5fd0bde0bda89bd2cb0d2115862b08600a1db0c740ea8194934b0c9c4d250e18c4615a286fc4c90ff54376230846524d9436e28d82150a7d434e0d6926ca18744941218ea28fb313543ec4915864e245437746af95721254560422384461aba860c2bb21593db62618f6ca16f0e2c2318476987b42dc61e84c5185d42de26184c9185942d612f8cea99b706c466d81dea16719640ca44f389e6436a3f2c7e51e9609ac86e5087810e421a856c3270629427e05c83d187a21afa815c1552055427632e939b032142361268312a1170c8c3714223a546088c13080948f3f011c3cf4d4b836a49b268bc0311a951a7634e8191032a020c83481071a2e015c05c908786ea00da842c3dd0a320dd42a1506d81ea04aa1e8d2a307a141a601a80310c9649b495a80d31b0f361c05c4d2385f2348c17a506188c23e5a82fcead048a44ba254c71d0f7a12a418a415182a2063c0d78116a0bb0c9c1a45053861e2592824c469097612f41ec8155246107fe12681fe97cb188c161860097b32f645f24ad3864e2f2a563c03d00e11c1e5698707158d3e268248e81048a43427c2cf891f09414610586eea09f0be4825c1110c010b0e16082c29107014c44142c3858600da569c32906622b4a816c06320a13086264904a8f1f44c4757902d0f1e42ba5f2cc2106622f92825c43f09ed412612382411d1d411e7589045848a44ca30cc45f09b21862821d1fd006e047423a50418142))) (q (ReplayFast.packedGroup 6 0x3bc2119ce0b1dfe10c477793771dd6091414581310b92151c77a82791df618fc2bc87dd04660ec477985391dd2079411792cf0d1e4ada13cceff1dea151c705843126ee3bac12283d30fba09e22a4c0f108621c0a1e9c3b71de90c462e280259dea00942148efc804b009477e407380e6382a0a7c07d029d033e2a593a7061d00960988031004a01f49894025804a3b8c06781a91dea121c0798db6861f1d2473983aa829f4eb4776407380e60014116402b8aba4aea012cef506223c041e9802b004a003c0a780d501ae0c3c77890531dd6043477280cf0a9610ac2a68ee7033215222a6c0d71bee4ed433a8e0a8a9301ec3df82d111b90f4e82993a71dd50c460a78eff0222043c68985550b99053e8298eeb274e3bd46788ef920a63bac0988ce31dda07a420c8063021a3b9403d80cf01e6344491b8f0108663bf477b81a509564ed41b5823f260a094c36192d72602040c2a4854d029e052c91483d3079a0c44240857d260548de20c810d1dca033c91b53a5834a3bf2678c13119c63bb420c80c9061e3bc48298eeb021a3b94067802b19e23bd478092379dfa152c0d28862861f043477280f3006248dc9d292d7276210cc77e8ef7029e0c3c98953b1a46e04440878d132762155477f53b18b9a48da9d2d237021a3b940d1807b019e414c7758063274a08fc3eec7dd1df94e96012802b001e035c0dc80d508623be2989c25b1dd948de9f08f00a0a74ec40188236819f414c018823720a648dc780829b019d48de8298031279d15862af8560a0a73bac1488ce31dd9337e0d481a5278d0a4e1608e351c9504a60d380610372337c829868f267e4b0c342812900263bd420e878d0526151c9d25053837201c46f4c3b51de9337e0d38007000600fc0948ee90d8a1edc3a585470f1a3bd23d7c1a71dc6068c9e145c5801e04d2281c0e100e1003e0078ef483730394705400f801e3bac0dc8ee3036e3bc414b819703663b9403d87af1df206bc77380e900c6382c1da841d260a4c042818cdf0a9617147804cdf84660e9412183671dd23bbc77f8cdf1de5171606985c48cc30eb467945038f5e3be40dc8ee3035e3b9c77e84eb1df6140c1d9847b18f106e69e987af1df206e4773841d01d2198470541b98f5e3be420e800f1dd606b40d88e0b1dca3bf477880e5090e06e23d7ce0b1dea1ebc77881b51dca01ec77e81b71dc6003c77581970852121c81647af8f5e3b8c0d78ee701c2065c06980c7068e37a468a81c89bd31ebc77181af1dce03840d98ee500f63bf40078eeb052e018c0cb86d90ea21f762148ef48f5f003c7758245001e3bac0cb80e311f91ce6101825a8263038c705412d81c64ada007c00f27b23bba067d3ab1de1003e77180cf1dce06c47788efd001e4f3c3328f00801f3b9c0d88ef1035a3b9400781fb20a63bb2067c0cf1c164f74096803f1bd23ba2096c00f0f5e03840cb812d00de002c91b412d80be003c0cb80e10f5e1f749708ee5053606d477840cfa78a3c02007ce0b001e1edc096400f9dfe382c02f81970a8e156c2ae8f011dea10ac0078ee3036e06cc0d78ef11dca3b9c14d807b01c234ec9d98ef32626033c11b8ff103c63bb41548738819f033c0658d13046a4f2c17781311bce3ba2007ceff0ab63c0477a842b1c164ebc0078efca75f382c11b81f3025b091c774400f9dea121c7808547032e0b4409686c50e964f7c1d5806d001e004c8ac829b052a4ebc77853cfa79e08e29e2d3c51dfd4f863328efca7b30b9c9ec53df890e0ea23d7c2d11fe23bb414a807d046e07cc7748e0b0f5e4f762158ef49bd33bfc70580e103e61edc77a85470ab63c042158d3b1bd23bca9edcff100fa3bb209dc1b702754ebe9d78eeca7b308dc0188136a7af3b8c9eac2f11de1412e087904aa7a7121c77e53d1890e4f02375d3ab0dd64f3e2ad8efea79b05840ab429380fa0a4c98253cb84863bbc1738eea9bcf0ddc6f353c99dde0b9c77153c79dc64f0e36d8ee4a39306a40d291c91dc54f0609d8ee2a77f174c78053bd81ca01ca9dac3b51c154ec61738eeea75f3fc49d5c2e11ddd218e03e8862a74f091470553a5a47a3bb28e4cddf1dc936466c891d48aab15642aa4f918b4a21da04bc31f012e0652760cf911d820ed48e44f91875a0ec47694bd797c23e42346c68d06520c9c5eb53a381c2070a9d0c01f014a09f29cdc0f522b1499606c9264934f004c1d149a5934a269a9cbc97112ce07044a353958226055a569c32915a540ce55b8aa115d13f7e22f848a969318545a4492b89923f7a3f2c3270fc9242e2d1838d2065241e495890b0986241a495c4c5099224aa9c7c6591f0d24663028918a71b169c90e507f828241fa9c5c5f30bfa158a9c4c08d07f91cce15d8732a70316944874f8f8b4621ea795c1691e553cc67988f8ea6fb03342e589028fcb020404287e48acf172c2b342d38be60b4a9bac331262d4dc60b281c49127224c9b9536d8b4614f20a2c38d028a45829b5c593099a1c02463c591118d4d7e23384ba9c6338c4465535d882e104c3d3c37d078e1e9a699c38707aa34ca7fcc64b1885295e26484cd14ad395672a8ff9198521262d2839310914d6e28d821522c14d662c79252a483132c38051e7a3ce41727bac6112482376a726cac1178608345914e259c9a38945bd4cbb8b2e3dd22f3ccbb1601) (q (ReplayFast.packedGroup 6 0xb362928e61059937de8b482611ec537d62d183d5071210526f4c51f04b523a62cb85af11d2232a3d8c7b10bad14362d9850c9bcf061c1aa81da8cf301f433c42cd85760b326f0c48105f1372e29a85728d4b126c9214385841e3632023c047070a1a940484d8d8c0e1bf432787410e2236326cdc59f04221e4c3858d8d859214926a8c8df0c592b569948ad49a7f0c9c9a34d13a1ba0632688cfa921323cf48099111222e0f9c69f4d0989923902683c19b038933c615d900c99bf156c11e415d8976057266cc08904c213ca054c0ed015130e62d78fd689d310a4274847b07464d5c24b4bdd877a247c9a0850286a703dc1a94b13884a37d24d2c191009e063a241c05f0905077606180cb03b924c612683ca91fb161c946831282b3041c0ac48dd820e06b40ac486381da1e1e02780a489e31aec5ee44af89e21e1c25747f38986134490084b08fc717b42564527841e149c16747dd9af215023edc4430bad1efe2cc84a68f6b457489082431dc11ebe3d79099223e13ac88b47af8f5e1ed412190a309d6456a3dace7b09d63b7a3d7d29522a91d261c784768e1b0c7c0c745279cc2149a381c4cd1b351bae20b841306ea3612368c03300420482034c08700d2372a005c00b1e7a097c7a946c38cae196c1ad46978ba647ca33ac5990b2e3282304c5f10bfe0bda2a9c39f0aa517ae338831d1b19160e76083bb1d9514362cb850d0bae1ed429143f5898a164c1e483f5114904c6034813087e70a4443143d388c2182c92e8477091a0df471843cb8b1e3e9a1d2c5ad0bad0ad62d2854284f3187c30485f104f230e45dd849d08ea3e1408c92d084f326fc13c85f1056a0cc47ed92590fc61f9c246870b08ea04649b1899a856b09e419885f1056a49643f187e7091a1c2c23a8cd91f410ad613c83310be20ad4246847d08ea3e8408c87da856b17c413c862d0f8a1c7415a43118e1a39fa186cf19250209441e5814a85eb0df41e39162856b4a0409e84bc84f3188c13c8c0b056a2cbc41c8b8c856b1824311827918162fb415a85a7181e38bc5fc42b58c460c7c13c8c0b26e61f2c2a78c0e84f34dcc3e586870c46187c2f88bed04f22fe42cc84410bae16bc6074279893a4c62119c247078908be01b91fd1fed08b607780a2829f169c82041298bfa17bc17a40cf883e06ac3a8402d880e39b2012c9a506520cc44da400f863a0d7a006c41f01be0f9c255814b0da24b5c08186a1079a001c048400b84d60984872400581d23422001c003051a3bc41448eed051e3c0414586eb1dd5000e3ee800b000a3bac00193ab275d000e1888ee30bd60014775814f06223b8c01680d71c16017c9708003007e456477482d124f900169d3800b06223b8c01680d71c16017c688800f068a001434786950d2e009436f92e91dce0ad40cd93a30392166c3a884cb00f624c2002d3a7005a035c705806f001a00040024025869e3bba007c00b001e0cfa006c02d06223b8c0cd8ee71bee035c0068e0a800b4e9c1888ee3005a035c705805f0ea24c14970902d0d1e4d340028075045e0e7c77a400d9bd201d2005c00b1c160034123824502523ba40f98eea801b00b406b8e0b06223b8c77881a7001a23f4775400d8016382c006803f24fa3ba2006c3111dc63bc40d38e0b00be00b406b92e100163bc41888ee300fa00040068eed004a3ba40fa8129019e1a3c967822d24fa3baa116c2d5045904a67058245046e3baa067c02d01ae01bc705402580160c447718ef11c16091c0128eeb05aa21ba012d3db00173bc40678eeb025201ec772807d1dda002c16883111dc600b47058025001e08cc6fb8ee7068e4f349c842339dfe0c3491e412985a20c4477181a7005a035c705805f0ea24c1436c92f702520c4477181a7005a382c012800f1bee3b9c379834704f104c60f98de6825304a470540cf86223b8c77881a7005a035c705824511f901ce02083bb277900b60168ef480cf10bc1f9402d805a009400781350bd63b8a016c025001e04d40338ef9005a08cc780402d805a3bac771828b026210ac9e980ce80cf00b4775828b1c160914098800f00e60ed420e83a51dda021406a80671dc617ac3f983d2874b00b47758e0b048a01cc1d28ef10b0617ac7718d0701064e9477245eb83523bf22c1c02d1dd601f420e8e0b076a0a2c122813107a7017c96943a5805a3bac0f4807d083a382c14582450262017c012800f0f5e4c149a68583045900b6034800f005a3be47008ef71dea3bf40168ef9004a003c1198f0107a60a3c1b5842300fe04c4705805f004a003c98293010bd61c5c1d283aa8bd70a3c0988e0b00be354434785470f6e4adc77443d387a606a49e0402d9dfe00b4186c55b277d00b677a800f0ba608e4186802c8b8b115425684588b070b4416a93c08afb3fc493e82848a9b0ed49de44858a4215ca240c1fd04710e969e493d0837310741d68b1280e73bd4775828b00ca06e420c8025001e174c78084331dee3bf403f836b276a337c9b38751260a4a7c347930107464f441688072861b3c042198ef71dfa4ed41b5807f03c601940dc8419004a003c688822503e607ec7748eed0512097c2a69367260a1ff437d93011bc20e8c1d2858327a2121424084870bd63b8c18693d48a9b47241e9c1a903564f5a13cd3a3279a3b92094ceef05a20b9c1708ee30252) (ReplayFast.packedGroup 6 0x2fcc16cc331057e18449b98cb526f61f143e185bb0e3a480c3898f1925020b6c16c813d034a0c3256ac31d17de2ea419893730f7628e43e6813d02321dac0c78d71037607546428c911b563232251cc271722165c56a429182c22b4c62993730f8a1f0c38e92030e26304c5ed8611057e4a2418982db05b204f414881a1061b03ec0f48d7126f64a2430885971b8620ac2518ba510720c325edd3730f8a1c745c28bdb107228e48ea81bb1652046409e870c98274dcc3e1871324062b4c4698bcb1722304c2cb86e31cc63ec49bd883f1ada16e46954dd79bae02849d1400f8ce2075400753af82d628e291bc59710552fce5c2933b159129be5378c8497b72fcc91b8bda95a72b4c5ed8ad30662304a9d5c28303ee4ac27ebc4cb10f91e463c8873d1fad34168fe8474992332446828c8c9d333a6477b53a7898e13346364c6f898a299a536ca6d099a132c6374a6d94da132453353a5a55e141a0ebc0c901a6075a9d1d25d08ea11948694f5b85763c027abd3a31eb60f9c1f18f569eb745f41f88f5aa7473d748ca83eb22fd434e869819295472a8c55c4dd7a4ba11d423c846508c60e546eb805321a540e681c8394954708445514dd79bae0e5282cc4c320b146ae11a85790ad10a1618f828498a7309c6488c5317de46ac5d44f7f8db63dfa7cdc1b51f354b3e307887c80330064967483b803220ea234c01908d12bbe00c8aee9df3006477c4ef180323bc23eec0190fb9031600c80c4a4d30064934422f803208ba5f2c01917c935e600c8d78a50f006494346f980321be26d9c0191b65225e00c8896a10f006484350438032410a226c01908990b0e00c82c28d03006434040d1803203426a6c0191a99035600c80d4806f006401b51fd803247f23ced29d0f39437e2d090de8e7f1cfc2eb5399840e4d520e9c01901a64abc0e953878496217a8d5c3250c220aec8d587bb1ada046409e82ab03761c345ab51c78b4e33ba142c5a701420a128ccc597233142268e991c70956422249cc393127211da344c68909ed434e8698194a6ef06b40bc81d68acb08d42b24dff8c4e37fc252504ba09604d29bac2b926e304648d553118ce20c74988535f8b1e2002743ce9504823a1a113c2bf044e0cb416c53579c1226829a6d24909360dba9a4c49f07ad4d1e2d2921ca6831694913439d863e09fa164c7930e160b241ce49098572242298ac31f0142169c1435313863e16945e440af815e01c2983c61f0c890e962c783a4a607091c74b4dd780ae375a979c4610dd94bc62fe85f30bf217fc367856884cb168c1c682648b6316c421e85d687df0fbc2eb44a58b321292975c51b03e614fa726c3e70d4d38967128e4c950b2a2c26c8a849077020c41d52e99f46498c5de51e381ba03ac7ae4f619ec205bc8584f3584be3cd28e8d1d123c60eb48f84f2580f201fc792485d8b5e2172969c1411fd517662d785d89e9f01f403c807f1e9d4b3e8fe8476a5774b3c81444698c96180423492baa59f174c81852bb88ce00da8b4c5d323492bbe2fd916895672acc1558aeea56f18a43e2929d04be161a958c051043d38862648e20a52f07a41488250a26f3f8c89b928ca52b10cc1ec47df80f61f7a949c47d1d9130065f68c0d073e3002948c0c701a61162931c4d917750fbe1f783e30b09237e46f86269ab7498c6ad83caa4ab46a492a9132a46b48d4764528d807a0384037525b80fa0a249824f4d80fa01e47a652598142169c686520b863e257a8f3d3190bf64582709c13d23cd2bb63028aec8dd7181470945e98cb61baa18ac71d0ef20c542f4920a88430a3c2109290921318448d5402f8c06242200dc01b005d48f6193923681cf039c33c523786924e1c9b952158b1e2682900c5970709476e28281af237d47261078cf0a383036494951bf9e5e075c2825169822e0312856c327273242b28aecc2f0996294a8add1710ba645e28abc2bb22ab083c706511785763832888c31b061543962cb858f1429205e40b827ca1470c7c32a884925c933fe67f8a0ea0bb058c82e413b821e04ea829c331268d4126198925881b7066406d4bdd80822f726f6c6151bd90f561ea935e9e470c747914fd58b1e3f52452c4c51149410603e9306803b00c400e414983460522816c42326291986338934a8a6710743304223a592088a0fcc1f90a65403606c92b08bb700ec2ed475588f61d527f1c1632429218e0c2886291bb05e446e4f1b80f23c6a7e8c1b3252d3d8e0779348817707d405d4f538636452a42bc59110ad38362c88e0c9ab3181c6ac401d803a412234ec6550d393c062ca8fd089fb167c27e43f989920fe2725c2c11c953bfe63b84d519053bf60768d489df7180c3038bc0873703b41cd4ef980aa496a06dc0db26e13bde09080571b753b260d092ea9d8309849784ebf80c2069c9b34ebb80a60dd420383948b07160c76083b707660ebc75f45838b063aec1de83b91d913aee8df83bf1d75160e2c191c09deb4bcc8c54ef3893619b42804ef1823e04740624cff99fe2752777c4511bf13bb626a91569dd70f1c6bb4ee9a5123b9e09e8d709dcb13549ba47db8b321f6a771c235040939ce17f85ea9cc3126c23a4e41893604d4082811108e9199e26381410ccd38c608c8fe29c5f145c8b04e0b9b763dbc6bb45838b06476a700c56f1025149679784550a01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x451e337930686db0db48af4e919d260ebc7484c8798fa13646435141a2520ed489650d7a1ae09041228e88a1af4c0c86b51139d12444c1da91069d2b450474a83b31d2545061db83bf228d3a5e8a08e96a2933a5c8a483b522a15066a0c82aca28345041d89148a8334a441a15365807a00ec001533581c20722111c22306b51ea63d49364a2ef0ef41db824721f91ec62d787b09deb3bd48bb93351d554b9e2288582a4c3121c8c951799d62467c1da9190a2bf457c8c05177a5ce0eb4752516f846a413a8afcead0762463273bd2391221230e73d88c31ced20be3258f36904f20bc24988269f5b457c8b791770b02156c8bc4c5d8726047c6d04a7792160e347d64a63992e131c53b4a5fa832051252ed26114fd16f652e8c5d099a297c2de8a62a837132426284cd1515317662b8c4f0b7a3172a0cc90b071a168c85b8d0d00a200649ad80a3019203bc6c2924aa7fb124c4fc53dfa7fa13349ef4a35a83213342628a34a83328cc2638b5ea82f505c26684c514a9505e61684c714a530c661884cd14b13f1e3c9929d11963f1c6fe5415898e131453d4e298c1e38a2a09d31510be4c6c0a781f519c649a2a08c24725c14ec62cc8bfca0bb430482e9362980b4ec452484c51495293652684c71809500e3778bd09efb500c8b34eb59efa3ad2a07c5910b262feaa06c4c51521502e198883ea7c718a43e393e2a81302140408282a80f4ffc5175405828a0e349ad9403842e00629f3c50f1c124f9c9aa4b71899221f200bcda71bfa2dc414a8016a2cb196c8b24907a556241aa00c6250aed4ff652084c514853c262bb90da8cf716bc25245238a1e148c784867aa7bb163c38048778b4621dc2a2480d866221c2194c80d06523ece9ee89e4901b203419489ab092626a25f1c9e909262762568c95309262542406cfb3101a26d2194d3fd06522f8c1578ad086534ff44ea89770c22189c3e187130f8a1c2c19489a0a7f32bfc8a68b0886530ca49fc53ff841e376a2a7c5a70a9d4ff60128870a7f714e498d53f99bb609047d84b4585522d129fbc38d26354fd624e925ca7e7047c08e8d78a7e305148b0811f023a242c6bc503389962002550caa12066083458c53ef8b1e16bc4388f670d631ac42eb53ed899a023422083fca7d711141d243e58d520f941d253e987623ac29f3c20706fa144282bc4c91101054609b933d021e054253cd05714f134c64ac8d3113a1493e303936aa373181c8dc4ec181b23b0282cc49120b1071e07481c683df163c0f74de18ce2493a2b2c51f0ac90076019801c8a3314646f04f2580f63c9209dc2ed02753fde2318ff6a7cb1954329914a986f181c61b53e38c0a1bd2970c05f25c1120e0718482895f130c25748ed8b1e23b2745c6031d1500160cf8004804f167401341c7833e071a118c1a7046120de2cb88369ffb165c2c78c108a230a147fe916286ff0dfc2888522a7c30ae478053df898e2eba9eec49313f93946010809f00ae343271dce511c7539be7378a809b8b35dc1ec80d31b8a35c29edd3730a9e1f2a774c0d31dd14f662378600a7af241c400409d813a016a603ca4f098e301a9eac32710e14f4e7378a91098a2a02737c4c7099a329254ace6f152a13346554f23818e0d0c79153d183aa43b408392d8a79f13246ac53cd9416132c4ac53cb8662370a0e5c0c703954f2655d84c5157d4f1e32b865904fd4db609b937908ca11d2333c45f09b2199a650d36d099a32826dfc5a31b7d415e2618a7a945728ac2668afa9eab2fec2668a4e9def041c77b4f2d92b213344f74f2b93620ca44e8400da2e245bc8ba9079001a3d523f5cf2d0fd63cac82b4fad8bf63eb46bc53c588f248949d14e21a78a132c2668bf8944f388457c84cb144d2cc69e38b310b222cca9e3c5950b3e30429e2ca490992293254ace6f15294f0e57f84cd145d2bf651684cd15f936066c0827ea7830c1c05e53bf81da0a0a9dec1fd0ad12d6e7758d8e96a74ef45a9859316b54ef62ca85a118e54ed61a1800ea76313342638bf6a6db2a342628a7c9943131c6504c47988e132461850e18716410a6f0c38926d92d96028805503291f7608e811f0fb916261c593b0897f09349a184bf0b1117be2cd859916c906de3389218820b17bc2fe85f50bf637840828135036e43821a8c34b06a14ec628b83931a554b4e1c68450a55334bc785528983ae141a930c4c7099a328a8a2c2230171438628d8239025142d64ad81c1141936066c082829e3b0e4c6bc4dbf871a36fc98c4d518c5a1f1438e8327216a354210ec0350042087277fd051160d394e30484808397072c18e8153134a029c96c4c8f9ca6323a774cda1255235c274fce37157d36ae32584610c0135b663880369a5747f45f24c91892625b2642c5fb1de211d2638cf1d08e931be26c926098a7131c9694c278b324532609c23521c124ae2cc892a94bb29742668c4e97e74e9c6378a6a94e731cc2668a7297df0ae474f4bdb81360e525d4c44318e12e9618391a2972316bc3ed4ad58646003a537c331228a13440a083150fcd1eee77f84d109b231e2251c31f061b02840c842918522279a16cc3310e363ba2148c291136e0c344d4833126e61f1438e9289027a35c438582bf0c06165c16c882b0a2605ac1658ba4861b2fbc5d483310f7604f46b88a6e8523058414884a315aa) (ReplayFast.packedGroup 6 0x1694194831b037a022c2418e2108421664a1d862d0f8a1d7c31283f2884318945f684410841120e2cc834d0116120c27bca6d1ae5120e3128231069a1694672862d0f8a1f2c3a2870b06fa06f46ed844104650d360de832904620c6c0458e1f069a2e1c5c68b8523fe10fc3e2875f0b4a1894210c59907950d360458fa104621694194831b0c4a339413f8ff106fa022c228834d0c2218a43e6876b0f961d1470f81bd084222c45d08faf0e32154427b83c5033e10a40358483258d1086118808b069a184470f81bd06521664a1d86250b4a18a43e2875f06360fce21f83cb850e09fc0448ff107fa3f34987434d8c2218a40458e1f037a08c4194831b17621f143af85a50c4a0f2c464828704fe02247f883fd261e0df47c841bd84620fcc210825d01160ca41a2834d092a18b42ae87cb0f9a2b2c4378a2110da1a1c3b58c211a121f6c0de81bf085a39921a6ca2715e216641a6455d87e6022c51392511ae510860458a29159e2be430886290f8a493c58843f38116289c118825d06520d143578ac110ce21a455c8a1f156a2aec31686110f9a1dac61081bd037e18b43e6876b084237fa1f2c6111fca39fa118c231011639ac1f283f30552157424a8a6d11022ca22aeca37165e2d84266888087e718b43e2870b07e624e42ae8800927328dc5978b61099a35ca1f2c3e505522c6c24a8b22919311047d78ba68abb38843088a3287e7082c73f8e211ab10f965938e1f10010f2e2cc8bb0869b20044408acf092a2b22118c08b206a289c3128231284222045644231a06a289c40040aba1e2091c756408b8c4a0c1c194867101160c6c05e8f368117022c24680ab039f371492e40ab9cd62b4c5f5408b8652022c18d85a5121e485c84285f501720ad493f8d49050d022e7358625060e0ca41e5808b21ea4d4c75886c3048e0d32045ce6b0c5a1f143e38bb70652189418383cb0a2e02f438e870b0c06022c40083e508c2371485b8da11ae20e4c0558f890aba07f46d58113006d02ae6e28da10a6a4f0c31687cb0d0e39ac31287c5065219c418383cb144a16c42308517017a4a7432e893913da02ac6b88b5b07e6073c11893950aba36aa1f9c2ad069b0c8c8e8423188c2151c05e8345039e0d34464939523c615548a092bb22b60fcc19a823087cb28d4a0b905127f2093460143cb8c5a1f2c34387c5253a18942bb90f51d62091c40093c315fa0f941e58af0976f38a431687c50ebe39ac31283071cde43d45db8eb106fa091c5fa4e6f9cd638a431687c50ebe39bc312830708c2400c23b8dc58da23712801c461017a0df45fa8f890aba1b3a737d3df100138a631283070aee26842e390029807301478c941697eb2aec54d8ab927da287a5f8c58f0b3231cc24a8caa97d72d744408beb09262f9a5f5c88117e92b4e3018bf115a6220438087e718062fac8038be8980711046014ad3899a13145694c038c0616bc6b44bf19c5222045f88493180538a6266940c980722046014bad993e2fe4a0a888096bb298c2498bf295a729ac2498a82951f13942eb4a71a8621c021e5c5ad079638a45d68b5d17ea097c3154823899a208c5398a5d87ca29c2411cdff088216bc1e08a99073e2a22346c6270f8e494c5f9868d1cde29744118a628d1b180c2668c271bfe2a3c2d68a9089e313c4569839f0d1945c68b69171076a3a8aa1dca6d10014fa65198b609e0b0aa44c481ef131524c64bb896112ea24c44b24c5798b23c1462b4a23899a288a9d2c5770a81485e338905a9e83163c7a0515d8b3a167c59550e78b3a167c55250c3a6e61f0c30590c31b5221f2861cca118620b647aa4e158c164dcc43e87c5206638542ce8aa4a0672ab42d08afa9567430c8734a5794ae45721c0c38115650816300820523f926164c2898c9fd328241e489f285ab0b5475c4e93a42e25e25a8c05d04823a4a1c0c2af07011e463c8935495ef2bdc7f4438185522d4200bc381002d36666cc89be95df17f4577479d8232297a354c6a90f3a186a6ccc4911375297e6cc8a5e946740cc92984c9146526167f98984a42f25c4248896c95ef130c2648af6a30b034c0ab44cf899e485a81ac59b0b322a9235dd0d30d763f02403c58f100d3e4e8c893e923091a0e34184ba9e4340d49d2833e80073c847c9800293db196499e89d9835e4e921bdc9ed13b1028e686804f045a028c20880c906f550e651a88008a9b00fc2a654378bbe359aa1ac5d71f8f10dc7e346bb80a61aea83cc95f0996284264acc9518ea0f246454ee98b5e286a6a0cd771fb5305e6a084148d0739b477486828d771aec869400d9a86408c83c80fb00191aee05380c724d911a60108035010e11a41ed44f189e20cc435d8c16a03340641db8e46a86719b43225431898e50be2658c9e9acf18146b3542d891e26baa15c44118b542d685a89d2a853061420a54278e7209f2a12c579029946a60b891a882cf06640cd81670e2a1ad276ec3b71e613b462558ed08f531ea476e541d8452256a8e8d41d12f10ee68e89425077a0ee476b54259d8a0efc8e65423888a110457c542192f212544b841058a2e041257ad2a3040928965788af5094e28924ecc9d90886277aa0fc4cd1c290b5672c82d51d355076438897693db111422089eca283450474753079dea0a42981c9ff09b228228afc473121647f2648cc9112f1)) (q (ReplayFast.packedGroup 6 0x41745da4357986631bc651435198e60ce66588ca50c323272118c05d16a23a12111c23505f907ae2fd93f308ed02a605481eb04623e142d2831d04fe021411187da846302a404586251f0a1f7429841eb811618940f585a5063609fc143886726a6145c1188f90840b212c23941eb8152405c5f185a1094e2b42054c08b1162145c31180a9063a08142d2827f050e0ad478b809b07164eb41618dab1cda088c22881eb067202f4827433986ae0d3c05c934683d7188c6d5854703d60ce482741eb8d7e093c35c86c10d9a01fc0b3841b03d50ce6311835127b24d147e8870c8447243c0ea866104b611c4834870c840b02a404588b10fba0c7428b8625040a2154672865725460d8c16081d104460ce242ac08b116202a43ee822310950816054808b11621f74312831d0a2e088c4258ce50ca6195c95182c1040a074419cc49d278a047c37c4205863a188c28b835f05ba0ce41708204844739ac111484b87260e2c3118517058636ac736909f0b124a8c16047dd863a188c28b931103aa21ac00782dd06720b8495187dd0ca608161028de521ba2692054c08b1162145c05485a5063609fc14382b5046335249d686231a5e15b2111d2ab27ad02a60548e6b110220043168a95144e1f2c2d7860b05521a1c25293e88153022c45885170c4a19c4118822319ca196c9518363058202a21a5cdc51b4102a673580a8844722c4118867110aa0d2c32a822286972154045851725460b042c492ab019a172c7358801146a3dec42e8df6846319c404588b10a2e39ac31186030462196c951834b10960d7c19182dd1b5620049ef9417146a182c31688df0f8a1f0c3e3820b0e3a30dc90193f919d615fc334484b916239ac045851704624a8c1a582c1015302a408c8dc510024f7c7f39416815302a47358da108ee016c8fe8801146a3dec425434b8116145c160865310aa14d42c4800b255650e2118c5170a860e2c1c987dd06960d5411847dd8ce2197490b9085213d08c6338835f0caa08c406180cd0a7f115428342c185823b8a298c31d0ce24c44435800f05ba0b9417092a30aee14fc29893a50bf61f7423b45318ca60e4c29882049163189445888678b4a0c6c433827e9163182c31387c5253a3c14498453f8a7e17d432e488196a650ea436d085017121a62bb932090cf15dc3afd0db04b51c66105902e84632f9423590cc839747e455d408b865208c431281cb0aa20f2c43381cb0c4a022c194831d079608c42a885a50ebe35c438c9373027a1f1438e91971ac115462d293c1121d08c60e583cb0aa208c4433ceb523ee2002118c1cb0aa208c41e591f70c5a20046b887c5027a1c744338bcd09922f4a433c86709922ff49a18b2a90cf303c9a18b2e8ebf2e1c3058b7117191c665e68bd31796132474543e5899220aa118cb87162a2e3486f8b88839708c40e583e50c22180c31487c515ee4944380455d8b1e1c62241c8690992130c5af43e5839608c430886290f961a1c3e2871d1ae204f49408adf15ae2e4456d42db909243820e5c08b03961234330832884f32adc1558a9a8397022c30886270f861c4c0e585a504f20ca484281d5121e17d405c932106464c9c6f184830cc20ae47d880bd049e1afc35c82db0d2601fc213819b0a8e07aa13cc1cb0b4a022c18f92170651072e118808b039639ac194831d03aa19c4845880113e2131458441cb8116072c1944233a11626820e5c1cb276908c6308808b0aba0ca418e855104f208c41f285a50c521f143af8bf110ce124424a823318d5219e30886290f86480c4338c2f279632aa433c6290f961a1c3e3860310fa309c72a867b19050f9673586110c0618a43e287c70e1639fc7f988688463022c2ae855104f20f942d28329063a189413f93ad04611f6e15a93f322cd0f9630886270f8e0f943018e6b10d22dc45af84c310f909e62ae861104f212349ba925c84f34aac0458c5d003a35e4230864b0aa20ca418e855d0c22189431387c50f961f0c3af868710da16949a382b526420e2c2bb803704f208cc3ed82d910cd1f6e308864d05b21f6a119c59908861324119427984f221be902827e90db184431387cb0d0e0f944368b4116722e4459e486d8c22189c16c87c290d32dcc8a68b6090cf30d461785af1182308a3edc87d26b21c662cc8c348d5f2d9c6138b768abb184404583291342163c24186290f961a1c2ae8bb10b5e23045d0455d8c22022c1948483134218a43e586870b1e23241d0455181160ca431284f7860e4c42241c9a1063a19c40ea908a88430c8c80d87c287e70aa458e43cb8b1e4ec21a6c58f0b322a02118c3071f1106f69af89a08117022c0de91f7037a12341a6808b0c06184431487c504622fc41e5849514da1c021e5c6110c521f14385860314f6397408c925d14e108c630886290f8a1c2c0de848d069a022c2cc8231110108ce31283ca8463388ca0d41bd84621694194831b0c4a339413f8ff106fa022c22881bd0c5a1f2c3a283f304662fe42418be684670fcc31687cb0e8a08c42d2832906361894672827f1fe20df40458451069a06f4210823309ee120e22283c5048e091486a42338466163c63942338c5a1f143858ddb0f961d1431285a519ca0df4222823288430fcc31687c5253a08c42d28329063609fc125808b1956163c5ad8bac87e718b43e2875f0462) (q (ReplayFast.packedGroup 6 0x265482e8c3507a630b20f3ca811482079c52940e782824ad2017c5530b3a00bc25f88391cc6133410485b10a623e6442c8b35064e48f4544937b0dc6067c26e829501cd16c6a0b83d314b5154e4d0859d10564f7c1e9cdc507a514c6266837d07062fcc6dd8da1091a04649088a68897f1674415402f811600bc2ce9329147a133443e860f172d00be0458a230b3a12fc400837d091a2adc33b802e897f180c9f185df25150fbe3e287cb253a1a1c1f744a588ea31c495c84728907506c53c443d871a457a160c51f05810fce261941487db165425f43e58b2a4ada1abc5991ef10d4630a8ee486970c7c6eb43418b1e16c2165c59723910ad630a8eec84f33a6492e41e78a1e38241be8c368117079c045825d068a00349b987c50f2609e4109834105960f9415a42cba6e61f1438587930f8e180c165834b26764d8c6138b1102320f4c582434b95b6229c624434184264dcc3e192030f961a1c305834107ca32bc2d78f67151e21f21a0d3730f961a1c6548cd10cf6323213cc27926e61f1438e870b0f26079c045831b001a19c40ea821306a20d041f6820f06ae0d2a1f6d08b15bd0d5e3c993550a560e0c614435183aa0c6c9b18119031e04f456a91d48683422c62542cb985e4cec57c4279a6e61f143c981e7011609741a2800d04260b2c1a08279056b0ad41a5d33b041e4d5461a4341994220aa165c4611b8a1a0c1a542b5a6e61f0c90187cb0d0e182c57f887910ea370c7fa85af0d6109e69b987cb0d0e1f1494e860b265220ac9e1850f040a3822119c60b042621f20f6d27f06bd079e0f3800d26e61f143e58793253a1a1c0f689a10fee232c9aa804d04662ec47fa85af09a2230439f8dfc84674dcc3e2879311964a7428787cb0d0e08120f6c08b03ce07b49b987cb0d0e1f143c9800d0c0626843fb850f11960df41198a410a260d2c5d74233a53a08162d783ee83cf022c00693730f961a1c5d981e703da2f0c5c889a083db0c6c33881d50465079e0068bb30f7e291a0e5d43710f9022e045800d039620e46d481e7154a4cec59c41e79072258441c93730f8a1e4c99d820f0a560e0c59b41cb92c603e6154897a8117022c006860b26e61f1438581e7039636a44ce887d01f20ad48288c4681f34dcc3e2870b001a18944b982d10af203e20e5c1cb03cf2d5c5b193730f961a1c33d8b8081f3075418e8161068a082c78682cf213203e408c818f0db63a349c8901283974dcc3e2870b0c1636a443e8a2b1c3a4144618408b83da0034301820503ce022c9b987c503962aac55290571539079e00681ed040a09e441c89950c1608149b987c50e16079c41c8b71133509e600681ed040a4dcc3e2870b03ce09e49948b1c84f300340f6820526e61f1438581e70c162dc47128e631645081615a93730f8a1c2c102827916c508169b987c50e16182c10285a116e238945e18ddb181508165bd84c9059507b6102800d0c4a0c1c98881ec840b189427b8205001a1894861820d060e4b0487a42058c4a13dc9b987c50e1600344c381e704090b2e6d4882a839720e40e58ac0856b2c3457d84c91c2909e65d98e7f17f507b604593730f8a07b44b08d9b1576507c50f4205a65220ac51884cd163907b6796882a83cf167c8ae859d27fe2c72045d0e72065021618e905a801b189404580a9003a003428b82b5253621241c582c30c46145c18580bd22de162201cc31f105d003600e80a90a2e022c312830b001a12344138f85040a212c2fb85ff0a86195c042400d803a022c31280a9061639ac28b862d0f8a1f1c38582791002079c00685430ca6195c01c80850bfe0adc23b811905960aa49e440858c4637942328f2105ee276409a40398f8a1c2c3e386250616180c51a86af007217fc15b847702320b2c1a081ec80734a8c31185171bca413c231846507ba3c843048fad026a0d5c0e9400d803a022c31280a9061639ac13c8801109639b404180850102030c06580cd1ef6115401c833f0b9600341a88fc506ae097c279435791160c9c4474351934223e44728d51114109e6054801d0c5a1f14385808b0c46145c32592ab08c236ac72582b70b1211dc08c82cb134209e40f682a906831f2c34383398cf62c6a153c64b255611846dd8e4b0b11079e3018801187a3924241905115ed00761a0801d0c4a079c94d87db07260e2c153848d1e12410a153c60b0c521f0c90187cb0d0e079c18f85a501520a9c7b385af04fe092c6ad8c87094a315c1ab8c9a854f18a43e1876d0f961a1c3e3860306a21664153887c803b18940f3834125361f6c1c9801d1af221a2153cc890672129461382a68683182c05486250c521f1494e8577061643d47588247126107b61f9827883cf079c0f6860b091a0d0443e81cf16b90d0630586290f961a1c3e2929d0c060d049b5887d0cf629721a0c82b14e613342498a8883db16642c78c9d092631ca0f3c1e70116182c054862d0f8a4a743e192030f961a1c3a982d107da200434681ed0b7a0d047758894868314c453f41ed98be24346588c9d14e63c0c1cf8913117216cc1518449087a0d042a987c103da0abc68c43ed83ce02a431687cf0e6e1f1438e870b242a163c62f8a8120ba15720f3c60b0c5a1f1494e87cb0d0e1d142cc8801099a208c1f681e70bae16bc54c461999ce323a298c7cf0e6e1f1438e870b1866) (ReplayFast.packedGroup 6 0x37c4272890f18f116f610788a70f361c443778c24889b16bc63f4349876a288a197c8850b79088e8899105077e0ecc74241df83be17c419781db03ae19b424d864508f23bcc1b8844d071e476c0d891fd060217fc2f88222865f21142308161065e11e424d863f11ca3bd43dd8eaf1ebe46743a19182865f20f40ef8463065e0e541a488e5039a11321a4c46508c23bcc84185e921a50cbe41e846b071e0df4230834b03760cbc6d483490b7b2ba41548b4a869318142de852b0ee60d241548ae5184e2b821a4cb43229a2d1a197c32f05560d241578a9e865f36a43988793110a181429587dd0e021314197873f15490cbe108832f157521162f89249210617ec2b1c5cb0ac520f60ef846508c217c42b79249107a11ac0ed87f90cb6434a41ec5f10bf615bc2b484650bfe17dc32084790cae04c493a41dfa6fa077c336849b0a0211e421b837d108a23a441e41df8196030c0ef47378e6e1c44392905c944f31546458bab14ea30ac0a09382842f085c10a8036944b0c04310830a94474d940384a218c0207dc089926880eb038403a4a1f80ca01fc211930493e315bc99046bba4ba11d423c84650d7527b67788476841b083455144138102021c20949d99d523abc2558e5e892312446a945118b2218143758d6b0dfa0df4103875b0a21269e33886aa934b263412689c4930b4584006497d9c5e0032214c6852586121c21489a70871252e15482af12f9017602e894b04822d4423f8e4692973a1423f8e4480bb017412382452011173684185cc927335f44fb4931a47e12f2489c913154e0aac5714913855e2d12278c33d02be13c436447d1a1061f4247cd41d129523968418910919b075c1b848c98c4250ca460ce5f21020ed483e48b19eb238641da8f5c813b047c04e401d803a22861c68544912b051400e405b80b600621acc35913191a0e2f88682911f44a421491309117183c6aa4885855e0aac556488192c20aac4b348799a9a0a1a14ac4d1052921de2d2801f042e027c7a9451b8b4a146c10a854290eb17ec42491fc90d34efc6c047fb8ff63b6424885d108b5219e32591c68fb70e343ed480b8c42202a028c0511be50866230821887db18b43e2929d0e3a16bc1f6485d871a21da10cc64b1c36086242cc4d510ab13bc6e488b890973c740f5482f8a5a07aa411c6071585203626584c30295202e336880a841b083c1068b1a8fef143c2d7802685eb23a417a88ec8f7f268410787be8fbb3a7c71b820d16411f3e3db8d228f83305c22847bf93420844558462792e225a431389768f7b188472982f28e7f083c58e448389062584107897a8d631f247bf46af8da23fda346c6570cb60d8a341c5fb0bfe413a33bd00120860e3c08f8478845b01441164627888a20da1f9d41b07e502761c7809c8c33251c263896e890708447e9435d842218646b1835c87e7120c1f9942e86bb18141ae46198b3e39f22dec521154116c62d789a08ad708d469144f78b2e16bca1a44bf867e1822210c1e706510f96238819486bb1bd44668d66868716bc6e187b11f8e1f9a163c34306b9079e01486250a42079c16385a709ee0f941be802903ce0b1c3059315040e32ea1f2c02907ca079c1639163097e4c6a1f2c1e700520b1c9b987c50f26374c08c83e506fa232c38589a10ad6083c9b18ade87cb00a40f382c70c4a4c6c6e991631aae11b47cb42c7805210840ea82c706fa4dcc3e2879311961f0c90185b0858f00a421081d50c4a4dcc3e192030f8a0d142de847727ea117430587930c0a0f942d8850f26aa1ef416392e91fe916f62108029023207549b987c324061f141a283e4897f10bc48843e58a4239a42de85b107ca12fc4068a39162913dea1281b68843189421084f7005110862108625060e0ab22d8c9a11b362dfc5a08b6f20a62cca210c62500520c74210818f1f3643748f544218c1616f431387c5023210842d845bd8c4a366430c89851eb63e822d8c9a11b364b445a045538a623be22a7c5ed0cb9079e0458207269e022c10385970c16079a298c03511090b669b18e3123a9072e8d8854b227500a6014832882d71bec94b4029a6e605ac014831b0f96153c0e5416ba6e61f14385852113420b640b5853127fe165c41584cb162114c66078ffd09b7132c415416b93420b64014831b0396169c9b987c50e1619c42cb882b098e136c72e816b26de483226dd05b18110b6652889a126e61f143859406805300a41a285211cd24dcc3e192030f8a182c41584c707ca0b642878e0906fa12fc9e58c37162912fe9b987c50f264d5428787cb0d0e4a7458b85af114e3f5410484db0bad0b665a08b7705b22cca1f2d3730f8a1e4c41c89a10a1e4d5430585af07c900a69b987c50f2614840149355134220e451d43d3949a132c2618a4a852b135454142338c222fbc01741cb839600bc103934e8397165c0e58b870c2200bc10381e7a426143c4d041cb8b3a00bc10381cb099a00bc103859d26e61f143c9852b0706398c51f402f805e003414a82330116316c5d98a7d26e6079c6184233801a08ca14ac02f001a0f4c6ce84cd052a4dca1e9c08b001a00bc3df8a60852b1f0c90187c50e3a291c5438a59218231bc09e8d711519079e3e287cf0e161c7439b905c805f00bc045800d042620ac9b987cf0e6e1f1438e870b0f86182c0f384c71392)))) (q (q (ReplayFast.packedGroup 6 0x1ce7478073008a44b420f80bb01ae02643b4844b07c20f9c1f8912b224e0dd494a40998176026209cc471224d01ce039913481334cfc8064073808a174c8964001a25244c4022912d000201cc2e9913480e744c489580ed2136067c7478045225a0264891828900e604e204cd12b1d1e01148968099028609c46af41439d1e3e242a690d081330114896868f258601cc0a14001808a44b420f80bb01ae0004347869925861cb404c844b0ba60d941f0929522690006022912d083e02ec06b80c90002112c2e983e1226644d4491929504de15642344099808a44b42e991351d1e1e34039c54720dd0006076909b1d1e011489680bb01ae00040648289224601cc1ec803504b501ce14491231d1e01148968099080e357c8938f8900e5001682285da8003017c3b48765267e0014000807084d71f7c36d9066843b017c747419d84ba09ac216417387763a3a05dd141008b035c6d280ef01e23cfc84d8e8f00f200ec02f8045025a01c48e090d1071205cc822905f2252210c10e853901764c742bc9123107a0a2489584232765011674780f1213603bc79f804502e644bc0ce8fab05af11c44214173876e44a2022c0f121360e240778f3f1d1e0b5c348931d008a1a5436f80f12136368c1f0843708a2166427187b902e635a2022d265008a0974216c261085a43420cec691263a05bc0ce87851d82434412e842d9abe448a16bd13101e2426c0cf80ef1e7e3a3c21682d700be1f4c99f8843201a3a3a16bc28f1d1e017c0778f3f007601e4078909b01ae44a421582d7225e0edc281868f07121d422a1d0670a331b6c80a42d7a25210ac1478e8f00be03bc79f803b00f203c484d80d70a324ecc98e854325c2087602c90450a720b5c10e825d0f0a11c47d5454380f23a3c01d8f8925c11466078909b0713067c89842d7872a11c41f082d71f550c36975823685eb143c050935d086e0bd20f8c5af0c9a0c4c47e87250bbe1fbc6e1416b8c9a16bc5478f66827f064c1258c928267143c32688570bc623f204ac61f0c81018e94485e8805b053404a802d042a096a016c0950186056c2ea86550bf217d42f685f70b4a150c95a8287275a1b04031864b07c200b4205824f0d9a106c075828b0d921ba41b58b13034a4d8204ac6550b8619542d282830a72030c1f0825d02664a8405c86c7256a025412786e910c219fc1b48b13027e1b043ac858102d504ce2d28539082204cc95281f0819f033c56e40c3a62a217c0618dd3063e0c3408380830142085c1c48df522c62494936414f888a3db2061c0c301420c7c2d293f72592489a061c0c32106053c2f585190b89053e0a780f1128917167c785c50186420c8158d848bd724449fd93148b8b085c98a40c38ebe1f6c29c9163263610bc06181d51221030e3ed875f0a724c6c8b1842f0186028418f85a51ba60c3408382171bea49b47e88d4b018e1f042e287e30bd617e40f487bb05f925f6492926e8fb71f6c061c0870186033443589448ebf1d7c42f494588b2053a48ac30b0d052406480811926c61c2438d938719d52406050831f1ba6064c0dd8e1291ff06ec16c48fba71a1142451c6070e01221630a85af1d8d21162c7901e907b0ffc910806708a2310493d8db51b711fee0708bde8f770b8400747a5a34e498481845438a86194c300473fa2a20914769405d80ba435a398c4d50ff51a4e26a8d0f1bd9045e2fd85fd022d19e600f8cfc8cd33a548a44299823e47f20f4c0bd0c961cc439f86c103e20a640318669006a1a4c05c824f067a096c1a78427012a4c3435c932b03d21604939816704ba19e2349c5f50bda00840198035210e1b242b686c7075e053434986e68e7f00d411b4669806a08dc32586690e634c9c5c18d2f1b1202e2334c5f50bda07c42b681708b7b180c2de46478c3e191a2dec64f1c1e21f22d5d161040e40ba226c5170ade187c93e8568873b47ec69f40a981522e8a12fc207011502a639f844d073a02a463e85b304be31442d58c7b0b7a4c4c45185c7184a39cc6f1833117d116f612f8c51089a19bc2d58c7b073a00e463b80a918fa16cc63c87bb0b7a31ac3d28c7e8b7b19bc9c685c71c0d11360548c7d19021134579439d95e60e741548b54873b02a463e8af304be31441ce866f190211360f78c7e873b097c628831b0b5631ec2d28a69015231f42d9905b18ee0e740ad8c250b8e49aa1cec5ab18f6169412f923b18a1097e61280a9169216ac63d82bb064e113448a8669040e1f9c3f7871d0e6e40f4534824b04be2d542d2839c8b5716ac61240a9984a2e8c0548c7b0b572bcc10782bb1c1a31fa054c0a90b1e31fa054c7310ade320489c80a90b5616f43988af30ade32045d189450ab6188c16885170a8e23fc47d85d7055e0a841589209108206ac20f9367260a0d84980833707521bbc1038b508e63145c3988b550b4a436c29e85bd120205342c445bd8b7a1cfe5aa873185522bca2decbe90b7a15bc6408ebd0f8a1c2c39882071bb62e8a398c5bd0ade25f464045bd97d2145c99090db040e2e8c7ba8c810c3e08dc94740a995e60abc6288c7f17460aa415882a116aa16f45f480a9118e31ea054cbe9120632045d18f131c5e02a22decc510b1e2e8c303854711fe23ec2d785bd18f638042d28c8126e61b8c42087c50f9606ac34385d7083e4c1498083a90e02) (ReplayFast.packedGroup 6 0xeb420e81398872121c362874b19e5019e0328fab04023cfc8948067225a010c06f816f02d2426c8338e8f2282288c347810d02724052086c10d277108060298001080e029491280891b4a3aec9a38201225a10bc27c8452840300042038053014a01947d58e8f007a058489483b501ca01c434892a704c1022689883c71d1e038c897912b00ca3eac747803d011244b41df80710d2a1ca4273912908f6125a033c00100cd0226747800100ce44bc0328fab007a449c1de80710d1e4b0c3aa9128808701947d582011d1e44b406f80651f56010c04491290d5a0d22130c11b00ca3eac100c0f501ee150a06cc0651f56419c0b48e8f01b20004893874306a644b4897842f033313ec22b4143834a44c209dc42f04d5042e24f92208177121c28c406580ca44a203ac0410a05019603a912700ca44bc05d84e3075e042c80a92b30ede04e62149130821701d4032912706ce44bc1d793b70402426a03ad12900ca44bc74783b7027244b474780751ec63cfc894900d0d2a1ca4032912f0176138c0858496827344a40328143225d0196747912900ca44b420e813b0271019609c80bb09f6426c898819f1d1e0384447912900ca138c1d8804100e21a3c34a933f08521b7c80a933519da2094892832b260904ee03a80bb09c604ec3ca82630f45036e36e933f0f2a3a3a03ac075224e036c79f8185213605fc8338199017605842718e8f008203840e286dd02e74cfc421807080eb036c79f8185213605fc833819902c202ec03a8e8f09c603840e286dd0dbe4cfc0b9812d21a105ce44182712246223c82040759d1e036c79f8185213605fc83381990176138c0b0912d01d2071436e933f031600046d2817300ea4bec86887e11792340c8234173a25a0efc13740db82e6426c74780db224e0984137c471225d09860b09129076e403434a86df123e44c20b9c0db224e058405d8179039a07548338289034205cc27d9131225e4a4c35e92cb25b6127c2559221225505ce74780d900be01e4896826102e6107489442619d1e1a3c8a0900c82e7068434281010ea21bcc6f7832d05a20cec89240db81b6036474740db81b644bc05d816109c644c47478743225a13ec84d819f038a1b7499f82d72019036e0b9901504c23a3c83380bb09c60ef480686950dbe036c9db909a84c305840bc909b1d1e2f74898417382e611fc894417384c21d1c0b9912884d7000422a426182c202ec27192330dbe3b24683906702f2426a0b9c367075e0e9c1d192290a8e10ac895826f226904ae80680d919f1004e96186850746004c095413b80020f841f887871e7d02ee894813b225e02ec89681438766050a09dc13b07c2098209dc0bb225a11c489381731d1e010409d879484c302ec1bd912c84b33e044fa40bb88a244a4135912f0176098489340bb87fe44ac05d909b04d644bc12c83b71d1d02ee13580bb1b4a0a7420482ed0cb90d1e1db847f0dfe4032176c001102206b46b88122853b44bc8938dbb11ba4edc8989067202a11f491a875484d70f842388e8f224e0104894884323661cac34c80e300e1098689483af028702a4085c47b226102ee1f080bb2136050c897810b07fe3a3c8959129076e09661b5820189d244c2085cda508e6042c3418137202a44bc894836d13b5050e2388e8f224e210c070804100e204ee3488727236644a2091cfdb226102ee05d847107fe44bc895846f097644c446e9067095628044ee848f13e902ee32b8911085e50a491c4099a5220762049c121021611ca039c433008f16dc89a4045a50a154a01dd3b9202900161f880468003001479f8e8f00be44c4049909b033e011489684eb00e6107c00080bb01ae031c04c9123007609c47c480750d1e1a5436f8deb0392419c15187de8133017c0cf84eb083e410492d86df267e07241578074807702640004005a262024c84d8045225a13ac20f80bb01ae048c2258767263a0014048803b1d1d001609d8fab0126426c03980c702c205940024123808a44b41f88123224d04ee022912d2262024c84d84eb083e02ec06b804302de0564893812311220242091c073008a44b406483e107ce40848954093800203240638d4d1e7e024c12e82612246026610082588127026434f80c70192353479f8e8f007601cc022912d01ae34a47268093224e44ac1f090208133031c0648d4d1e7e02647474073893e35c403981610002031c9ca4073808a44b4898841f000202ec06b81231e7e04ec84d8e8f028609ac80a829d25b601cc833429d8076017c03c86cb25ae4cfc350823f0bb60a7404740739d1e02ec03986e484d7043c9dc4143a26200040d281a90356419c80a912505da377a09dc045225a44c420f800101ae13ac0cf8143224a04ec80a81c709c21cbc37081c4838f44c40cec487225105661f888910f3d050e89886651a5e44d2091c045225a44c420f800101ae03b4747909b00be048c09d9125068e0a340e3826b0db1048e022912d226203b484d84eb0176035c80a8d070db210a4894407384ba09849999122800b05648334001800244a4022912d2262110c06380c9008a44b4275909b1a9a3cfc0ce80c70192011489684eb2136353479f8e8f0076017c20f80bb01ae1a9c34f9301267e00142ed81430542048c26b85330752449c2a385390ae50006898800100e63cfa144d3b72029)) (q (ReplayFast.packedGroup 6 0x2ec45de88770c960f549ad8d2a85db4dcc3e5868701862ec44d0867b174d0a6e4df83450c521f0c90187cb0d0e097445d88bd178a22e441f81ab06664854781927103de2682126cbc71776183c5d889a10b5e09320d1cbb10b5e068a126c50f0b3218a41f793568347143c06ec027174d012e108850f0b2a0aec12686ef10fe3fb4387870900961a8c3ad871b09fa161c2c58ceb01ba05a41f5829b084e068c98542d79b76395c6d042a389f6239214ec94b11010a262cb820f25f109c67de863f1fb109be006849d23cd09ae31191aa84c70e0c2ce820f263e4ffa130cdb909363bda022c045284d08fe7bb8da0843b42fc85c83b11cf508062d7869283e3181c504819d08be133a0ecc607016107263fa89c0838f16649e741a9941627044f784c9109d03e618e86ba816302c44d181a90162268c30586290f86480c03a899d071a168c67280f9038e26644cb90071341071e23084bd1b42386c67440b18162071c4cd84451325071e05881b9886e3bca058c9970c2a07244ce80b10372266c93b81c7133d07264d08597132e18542d7850f203e23b4775903e838f3e940e2c8590c9a3c5207cc0f912c506e630f856f2492264c74e8995133610fc7d284c9132e16c434940b18cda126c058899f012b15bc04a40b1932e185440780b120024c648f3846508c2085c81f897b0b363c52058c9970c2a26542cc8f15207e14942308d6e80eb18942cb89a100ea143c05888290636081c9ed85a7011501d64d18991134216bc03a40b19346182c058897a835306a44c941b380aa024a0d4c1b30f961a1c0d441b39116265a0d4c9950cf6268207cc0c301f106962f885ff08ca1f3a0cecfe91435066602a8d0082ff16544154173a59e02a20a8cc751742308c5f1860f11bd052e0eb85ce828722c4460816909fd04fe87b82471d6504ee29c813986163bd2095c9f3255a257a091c38d0ae9011e2418046822340046b640f38b5e169c17a40e9a6f23f3c0a840e5a6460e3448581ea81b709340f8922281b3183c82c8491086e0f1c92540d58b1e16bc45a404f809e041c0bf81208177382c77940b1934238444b1407580ea263a057c31f014204fc14240a5a35a3aca044c141250101d619386e280e3181c188406587020cbc032883900cf0aac1548ab680cb0e04197859700ca019c1578e631631019e7318a9a80cb120c1974047930e267410589728087228c4d0403b8b1e166c5bf40139dc2091c890400180e200ec023909b002606bc021912b00024ee4086811103b2419c89884c109f612ac8a089dc8077011c84d8013008644ac0328fab02c23a3c01e8071277200ec086811120ce019c27d9131225a45040d284ab01ca48aa038c0472136004c0d780651b4a4cf4341847480cf12f40914013a02a44a4021912b00ca3eac747803d00e2004c0339228802701c40328fab1d1e004c80a80f5008644ac894836b0846011c84d807f22820edc8978549226a44c40d484390d7a1b1496a874b079e0eac2df80e31b6d01c60e39014802701947d5901501ea010c89591290846004c8938843027244c2033c7470e9648cc34c80af20d9004e80a8067225a0f8489480131e7e3a3c021912b00e20d1c8974071808e347484d4013a02a019c89683e1008644ac8948423008e426c0328fab1ec605ec83381a11d1e00f407180131a3a44ba009c3b708fe01c4009868e80cf0f84021912b008e426c1f383e31e7e449c0298efd0736058483381a100ca3eac07a80432256019c35e92cb029612ac8984047843a44c4023912d01d2010c8958425033e01fc03a8089260901d603a8089808e450499f8047225a03a40328fab158e3a3a03ac047226244b427580e9033e1b7415181c880cf01947d580f5226210e4894404780ce011c0328fab00ea449c0258043225644c4212819f00fe3a3c02f81732609011e7478075224e44c489480b1008644ac2128d3b0a8e17240234075a262067c0328fab00ea022480a819d1a724bdc91986dd0d2a029405881c31d1e0a7c94640a5a262022480a819d00ca3eac07a8043225610940cf807f00ce36da044c08920ce029424f8fd0814b44a40449067014a010c8958e8f01c2017c03a9131084a067c03f87fb2766138c96a902d07c21142052c1b30106000406a8431051e44d2044ce8f01c201947d5805f00ea010c8959131084a067c03f84ab226e3f8c96b8101047e1b6414f81c280eb01947d5816102de3d8c79f407380be0ef407092df00e9019e0708e8e8087022479f8073213601947d5816f0086019c893804b02760f8474788430255022689480a5080644b40339127075a1074039909b01d20f840328fab226202240cf84eb038a112c0b1876920ce4c0405d8532814b01cc84d8067224e04ec89680e9014a10642199129226a3a3c2d98d3a814b01cc84d813b225a03a40009131033e13ac04481c502c2029401083d700ce01946d0408980ce036c89340738112000406c8f3f00e610bc201819880e744b48948067224e3a3c3ca868f25864cfc072805f037203cc80a810d035e419c03d8143083a021c000930500e60352079c03b00ce449c74787950d1e1a1421c9130807701947d580f301ea00ea06cc067108601940338fab0402419c0b48e8f224e012c09583e101b1080644b810d202a44c40328fab01ea019c893912d2252) (q (ReplayFast.packedGroup 6 0x132c1d58ba112d248044f043ab89961354222848f09de1e245768bb30426228a1d3c3c9099605841d38c4f088a123c1008c5e874f0eac28b861f0ade19bc700844d074e1504188864b1e221b3a1e4c9f30787132c39843ab82e60eac2658445038a123c1008cb0875729fc0e28a66874f135427183f3074e292419890490fce0d3454087010b5e38149938ddc874f0e9c27183f3028229bc22785af17f90e9e26a84e307e62fdc61690490fda1dac6369025091e13ba0e2c48f03890dce9aa89a086bb16bc6694253a5e611d20ecd23102f6075a0dcc613088a3c54326885482a726ec00a89bf0c2a13540b98445108a270a05fc48f02e50056058801502a6001c24d8dbb1b720df41c6811913824e4c05f415393860054058800702a6076424d81b903670e3452f81b323cd0766058801502a6270c003866d0936040c0dcc9c10b220d7405f4153937a270c003866d098e253424d8103138202fc1088837055610dc6f089b4820740042d1838d263211e468685f703161aaa05fc1b9000d00560b989b903b2001c4e185930fee27042d784411ad21334262894d02a626f2003c3a70f86480c3e586870e8a1f1494e89bb138a182c40c881502e6124c4e18f671b8619ec1a0888501aa137c224828d0ea24d9c129868f0df6040c1d5902d017e0f341e18007002a0dcc0378fd505524e121d5c819074e1f2c343817313860d043e19203138a182c6e189bb09260a347b384df102a035422493670df6163c2d787c5253a16146c78515270a0aa413043a9a67209821d3d3731389024e0498478837306e4130820f0a420e9c10782af136a445c4ea43a78b4e33bc2fa814d0d7e15cc29883a3075202e46c38433074d0ea699383a7a4fa34f21d1c2ff01790e764fa84c712a506e613081b9114e262a0dcc5211cd21e4c3d981b90b5e262a0dcc1b90bad0e261ce80b082e727941308173055225fa0b9c173074e19bc18d83a30b5e0e2417f8e010b8e375479b43898b5e0e244d483a304c205cc3f487750c360d0c4f1438993520e244db4343889a0d0a1d1c0b104c22784453820f0f361c441d143a784c20abc4e343a38dde26da1cec20f04c105ce4f3839d0b1e05ca1cec64d073a05844f3882510424dcc2d787cb0f861b8c420828d0d0e480c19181ab02d6175c4ef80eb083e003c5ef89c7247a26da1cec9e7104a208406789508737479c00640cf8b1e4dcc30585af10561f2c7eb86e310820a342668687019e175a1c2c59d09920e121c4c3311f690e067c4826086db15b42d493ad046e49f49d0436780ae1b440908e2b0a5a40da0a9cdb9093636ec2308d7102a624f4336893502f242740838c712556192c9a3838b1af214ec29a9043249217cc30f8621047a2bd2130c1c712e625dc28785af04c225ac013896884c325dc1b58367038e25cc1b6849b0702186423082611b761e9c260438192ee02c40e3897312ca3d6c079896086db25dc1b381c712e625c426589470c4e03cc023436b92f2071c4b989770a1e182c9b98e090f8a1f0c1be80b1186e25921b3c1c712e60d9c4b5896907061bac4bb436786ca259c05881c712e618141b38965064e24044a3873710650d9e05881c712e62584023859f1b190d960e3897306ca2584023859f06ce02c21b2c36b12f20d944a381c712e61814433896f12ee16444b2866712d90dae0e3923712e50d9605881c712e625dc2c88365008e0d9e427896486cb071c4b989770a1e1442137d3630161071e058896d038e25e44b4888b0f86480c3e586871922200c3ff826f068a25dc44293ef12de0fb44b2426f838e25a44b38979192225dc9ea8964838f071c4b6861504de25ac2d1896909360e346dd87f912de25d42c1836509b210dc78a426f92da071c2cc83e10c2a19b424d8969088209bc78a89750c3e15bc924426f838e1364280852512de10bc6bb41c792da25c426a826f038e25a40588607038a25d428b856f26460d9a0e2c4450c2a13540e2436786ae25aa1b2c58f12ed09be4b48971091e25b20e3ce9312f202c44b8826f040e0d940e3896a86cb25e4058862d0f8a1c2c1fd838d1f190d4e3c586ee8693192c4be430d99be0c32195c4cd06550d1e28f8c128687145c4f8433b92165012197c5910a4508162c78204807f00fca08432b8b424e22176c58f0f610a6e28d8f7c849b16449f341c183820e72067c0eb083e033a0d1c02d087506560ef819481bb268417a832b0636163c0d18bc30a1e16bc06e87410eb61a1c8cc88cb0b4e08145d840dd8b5e068c5e1850f049a03745d8424d86560bd41268bc703462f0c302858f10ce03cc72186fc849b068c5e182f506560c6c312824d0b4e4f6a0d1c1a306560a6c7008bc705da0bd214dc2f50b4a068c1958bc50b5a0a6c5e382ff0b8e3754677429b978a0cac17a860d0535068e0d18bc7171a16bc65a89be83470cac33782f503462f0c2d2831b065e2ec4016865c865f0bd40d18bc30b4a0cac18d866f20b62ef45d3844107920cec1be832e86770bd40d18bc30b4a2e343fc8bc50d522b02197c2f50b4a0cac18d866f20b62ef45dd926307e9068e5c68bbb0c3a068c2c782f50b4e26fc1988342865b1e84452432ba0762e6a188c61f0ade4a3a17acb2305522b0206dc33101b50bb6560921505da0abc5cd42eda6e61f1428b8603117e0bb452284a70a26) (ReplayFast.packedGroup 6 0x34c0cb823d203241b4362873b1a2a126209dc1191dba396a09cd25d018e08f409c86691ec603c43f586ed08e9027e2228ba880eb01d4337809f0c82187c4fd409f8e6a027c33081510b4e168c09d41518cde0c740428dc71fb61ba209dc0b1135626044fc93e113f9027e05480750e6a27ec2b780b1135627a413189f880eb151c054809f027601d42b9413b8cde19042f6938d01fe4d2c2284075813e19bc06185a500ea486204fc2a9130101d639a864b03d20f7412c824e809b02c43378075013e013472e870f0e121a1c901883f28160c8c09d843702973ccc0b9413b8b66175c1d2859b06b60c6c5a0407582760df404f866f029601d46bd850c80eb1cd44d887350cde191409d91470296198432485f10a720e4c7308121006201d20a5c09f0e6a052c4d481c5135d052e39a89aa82871024228413b8cde122209cce971d220ef41db913c813f19bc32285f1013e11ca038c59b00e1040e15c8288813f040c04f914702722c3c1548b7c827319bc32491470ae6372c8a3810302722d641548968827319bc08180b10c0e19142f685f1228e04e458182a916d904e6222848f09aa0d5c09c87d9263217ba09cc4cb24324c6453f4123a38e1142081c66f063619142f68f370cde19248a3857281db43cc1218eae813f19bc32285ed0be2198404f831b241a4e04252409f8cde19142f884730c9239843308057024200c411091470e6a01d611d838080c70f6425d404d8cde191408c836e8047196432d8655243a0c6c0eb8023009a118470d89311ae235dc0188107047e087a026c31b0cb2196c32a921d03b6013424d802309f62b140eb80631a8e444404f8075019745e40b940758636081c29c813b00e9027e18d81db09f6196456280632222081c2bc917904262fcc05492cf144d01d67ab81510151013601186590cb6195490e804d00ea11e423a85f10bfe119418d81db0cb219548df80cb035e06c409882fd06520c043228bd9260645d203ac0230cb2196c32a921d0636076c04f91bf0f2e06cc957404d8046196432d8655243a073c92e8dbb071a1e5a011c6590cb6195490e831b03ae008c6b886590cb6195490e831b00ea0134076817303b6126c09c40ed809a027e32c865b0caa487418d850103b5013603a804d0cb2196c32a921d0636076c27d8093003e4bb203ac04d0cb2196c32a921d0636076c03a84fb237e06bc0d886590cb6195490e831b013e4eb413e409f84fa096c00f8031024211d404f85f10cbe37ea067ca252491027e18583808103181441140758636196432d8655243a01340eb802303b6351c031802f00ea027c88840758cb6196432a921d0636018c04f920b010201d204fc49b0a010206799849b08e2050c9054075992a30ac83f8c8a809b196432d8655243a0c6c0eb81db010203b46a682550362013488880cf0d5e027c6c28075071a3d8c280846b020644fc5f28123029645e48d4410386520a445ec9170819f03b404087871a9211e423b829b09f6182498340758636196432d8655243a10441518092809b0c6c32c865b0caa48740ed849b1de63d8c23c80931ca2218a011c83b2462205a00bcfb3002e163c41540179f0a005c246925d0232182c31487c50e1602c49b18014802f005c026848d019e4004011837d24b201d441c901680471234067804d02e6124c21088270cee14843268625004627ec642826a809b12347c280cf002e06fc312890b07360e441c6810326321be40f986510ce224541944017802e13145f14017819e005c0b2860b0c521f1494e87930c9a281c9f383a9202d005e0b2860b140e382431487c50f26180c24687c3065e1e4c9aa804d06fa143c94e83a9016220c44f58c37057a0fa400b41659f0a033c0b2848d073607042fb927902990706413848d073607042398c71071614ec29c9043036e436c57290168383209c246839b08c6119410b90170cc22b920b2c9e1092632ca067c1c102ca094430784930c521f0c90180cf12ba221453540cf898e281c263860f0c521f1494e84931b4e20c4067425182ca0e720e0c165091a07041288a83150e13140d98a6284a313342638c97036632ca0e0c1c102ca12342498251098e4e9c0d9892d125e033a128d01d12a907060b28a07098e25720dfd3fd13c10596246827881fb4d8c4df40a38d5e028a046c24721d501ce987826080871bbc4df40118996135430a84e300860f842cc844303820ad42dc85bb06ca0d5c98b87d50e0a0d4492b83350e361d840df877d08a20584039808d02ca424469a904d1d7e456437d801101fa094418c407387fa01cc76a436580860f8422184e309aa3bba15ac4d50c2a491a0e0c5af0dee38144308df880870ad402183c90786201c1e687e71ed633540e08ccc856b010c1e484cb09aa185415a858f0b5e3dac37b87e70c0a181c3bc91d7177d0ad602183c90996135415a8597198e05048eb8a6f1fd6113c3bc8ffd064e17443c48c69113a13ba15aca07142a070630286668087070426584d50c2a010c3028597262e1bdc19385af13aa0d9490089a080870f241e18a170792070426584d513c21114247820109de0ad43c4832718d2219c7348042879b0f0c265877915da475c66443c98382132c26a8173088a123c10084ef0f121c2c0b089a10f3a4d8a1d5c11906750e9e222817283830eac0e083a68757))))) (q (q (q (ReplayFast.packedGroup 6 0x5964688673115504ce6b288aa816f01ec03f807d02660284059c0b7016504e603d807f00fa04ce47a893b1b1e1eb43928d9f137d02de03d807f00f201f41fc875d0e3604e405ac8e31b3e23da059c07b00fe01f4475890d1b1e1eb43928d9f11a902b6042807b00fe01f40d4831f02ca2f240568277016641d424d81c081670c7c0b28bc904ee19b49c6807b00fa02d473680b302f641cc03e807b20e201ec03e92bf20ee0eb441240b582ca0c7c5e480b3039a0bec6dc40b38cda4afc28340ad82ca4c4c03f807900fa02b478d8f4d1ea21b6c783848711de247446b8921064e17642d78132815b126c0e7807f00f20c7c0b28bc904e63ce43368f711ee6141428081cd1b663da423d80ad275a3d0a056c07f00f23da405680b7016602d41208d37061d073e0e7866d02ca4e347798fc91aea119c25e41cf8cda071425c8e611a5a13d20e2c9250b69059603f807900fa17540e28d1f02ca349a0e2c5d520d24b7412d85d50e2a01f46a78e031b8106a604281a8838319b40bd8504837f3c7c3328f288353207c0cbc2ab10110216042815902e3126c002416599c60d220a8c7210eb601f403f8d8f1285053e33988c4810b02140a8814f126e01ec03f877f09a2250c03f87a0829f01ec41a814f105a4e7c3c087250ce620620a7c005091a01fc45b814f115d05460428929122e01ec03f80dd137e19cc3918763096d02160ac8085137e235c469861509aa111442288e2810b19bc0a8808500f601fc03e867310fe1c7c390924d0e9a1d6c9b1877d0232363c103890d10ce05143df894082a301fc03e80dd02a224ea042c317116e0214008884c82b301fc03e88c51286239c0a8c673029336f4390413980fe01e403e83f91b16363a093c0b126c6054a07ec0fd01b9049630b82ec82434eac13f40dfa7760a1a054c2cf2429026670b821e80eb3e1c0ee40619dea05ca02ec0371f0e0482026d3a906c501060f992b0800b049405480df008219bc04a801b190a013400286350e6a01d418e80e900ba018404c921880c349ec62082c506fa1634329806127b20d2c02340df800a02a439a8075063a03a433780991b964862030c0b102a633c40d440058e6a0984020805d000a19bc320861f08a2171c07f817100c10016054831d0cde001406f84730a7614e42a7864081bf0014054866f0be217dc320853724310016054866f043614c4942812708e611e42fb8299248a335c0fa80411b760f747a7825d00ba114406f8583000a348420d842323b9037e02e8fda800b02a423c8735009a0c7407482610292054400280099daa09148a9400582c204e406f8d29069e05e4002869b1a8600241b487510516453a0a8cf47048a389a0a4cec3048a450a09cc0df02b200141b484ec824f14c40208059072902a60548041024a0164093853919c1049e05481250cde190478885ed08ea19e43cb87830a7633ba092c05d00820492054c05d008202a4092d2e702e5040e1de817281531cd43378041015209e402e826108a23f6c1bd91151daa090c8a940a9847a0254620823680bb198402680750e6a4db402082610cde364c04c8f2f0a0a43341aa805d094a17c42fd86410ae61154218836c80bb4db404a9341047a017468b92fd01a64d32030c23d0f69010605880750cde1cd4020812500c202648e340618206010405487350cde013403a812504c2049c04c90cd0812017411284790232011c167870f0de209240b9917700c1049e6c98040824b198c28241038082479c054c0750e6a086c68b8137013201342d190cc81331ba4373847d0d6901867448223220e10241d890fe808301040308679013210f402a91e68133010403087970cf201d439a937904c208dc02e406188f211d42fb91c7071a0df403a925d0082054c02386ef0e1e1c243a0877700c2256450591d714050186734852a808319bc18e804108ea11e49d1840f2435010603a831d0cde02641308103008205cc2478a0b118e283a020c1030572046439a804d0cde201433b81e300ea0c74074809904c202a410d8041008e39a415c861d201e3a245e78061024e0494387870902a61d043898227027204ee154898682731c6c339876d00d601b4303837f065e0b342958757141e17941d884d30915010610d811904c2278410680410511040e08c866f063a026413080750e6a040c0548b8f059e1c3c3a089b126aa26ca081d42d02e50106026873526f2403c0b08261068a3a2402091cf212e0d3c0c2817921f6435c79d90631fe2052487140a98dce483204cc6ab0bee4c6203ac261016202640548075041e497423c837d073a48ba04cc0990cde187c320856f13f102a639a80990cde187c320856f01620464054837d1356040c4fc40a980ea0264337861f0c8215bc3cb8119016202a439a813b027226ac4fc82b905120ec41de910682770264337861f0c8202c42b7820f13f104e67448e83075e3a12069c5370ae5026605887351356026472e870f0ea627ec30d89fc813327ec39a89ab045201d44a9811902a2026423c8f63047a3d140b78169214241ac0d682528133013403a80a912a604644fd8735135608a4312813902a2034c09d834f0cc6350c0b2901920da1b1439d849909c602620b2c7350479054639a80a9047a19a209dc0a912a60464069813b1ec611e2069c0a902321cd43128ddf04a6) (ReplayFast.packedGroup 6 0x345c01a91851ae1065e0e591bc82ef0a54542404380860372067c0cf0d4905b61cc892a803b0074417898482cb0ae43088f75040e00349b88144825f3824287820481b306ac06c40eb81d6107c0a440d982ca0cda033c32305b101465c1904a805b00b49c0402180424dcc3e2870b0a2e261410386ef0c4a001a010c517130a008402880d900ce2c641578a9a81b3242c28b8849042a030c016833b0da234aa028c02100ce268402880210a2e261431193730f86480c3e586870f8a4a747b380d9042a05b432592ab08c22d6c25e85890536092c02790a3050501460108517130a4dcc3e192030f961a1c29b85a5134204bc02880d986722c72028cf67055635dc802402181b219c402885a506364e040d180171342485c338887121160c8c0ea80210171014602880170379014628b898524e605dc06c80171342035402884370b460fdc9ef4051934219c406a843707ee141c9ef8051071a34320bbc6230431036628b89850c464dcc3e6876b01ba3e8406c8faf02ee08647d18e4909dd05de06e80d91f5e3e8428b898526e61f343b58625042a05dc2b884ef1166392443a864b0b123e5a0bbc0dd0c4a3e8c24e82a681b3145c4c2862301b2030c19d802d206e4bf206cc0dd0a2e261431193730f8a180c10c80d90b361c04261817585522afa06ccb1f01b20864590416da00a05a426c82af157905a61578abe82cb0d840a44015802a4e6a01fc015007d056600a875682a30054938414f802a4c120a4c01526cd04e600a9336825f04bc219927307b104ce3118562825717d47ce8d830171039e1c791fc81bf166430384c9088635a205bc5a5005a21b2059c6ab0ae502b6765863f1d9d01fe6ed940280fb18a43e2870b059e1e7431487c50e161bbc52a8c43249e30b203dd329161101de5728fc3168d018e006839114ee2612025ce9b1d9e152c7704035a4e6018a019c033142202c43038a1b006a27cc2c984c90c9e1c44025849d24ba0464093404b943600cc508803513e613242c980b103e227fa01ac033143602c43038ee90b1e00d450b804b20f236b46b486eb1232263421b8148809700d450b8ee9143603cc1ac89a50f2100d601a80c3015900d650d858f00662844058860712be41e452f92410c9e04643d9871102e60b3c9f582071c5e2862019c04b00ee01ea010c3dd006a00cc01084630d0101de325804b13e600e44af84cd0162286c2c9807d13ae19c430386f50ee601dc18d8f3700fe285a03bcee70072012c095898d13e6257c26680b10c0e286c2c9864f0dae36c43a681770232118423b837d02e61104195403980fa275c3388077016600e405640b3809601ea03bca171436143c02589f31dd2009e01381728097005403e89d7143602c4423804b00ee26340598a17016e037a059c07d13ae02cc025831d0ce21aac2fa916081bf02c403e89d7009601dc50d8359059e054c4d2870905761c6c56a831280ef19c406194252719012e003804b12be02cc50d80b101be26344d280e702661c3c38486a30eb61c6c03b9343143205b471784fd142d04ce025826e81cf286c2ca8b4f0161037e2d3807d13ae0c6c4af867101bd012e4af807d13ae19c450d80b1108e046452f8a1702a6012c4c6831b0b4e037e906905b01ce2822059c0b3000d02d605090ec816702c415d807d13ae19c4099831b0166483c09c8119143602d450b82071fdd02ce10380b101be1e6c38880b2827304e40034149878e0df421a41398162081c50d80b5142e143c2c882cc81bf02d450b8a1b040e14a406f89f2826702d410d40df8706279a025c015009502de0258152816b081c05b80df0e1e1c2492686a30e36001c50d858f00fa275c33880b10c0e04cc18d83ab0b4a416c05a413381620aec50d807d13ae26344d29343211a09b41918169001e257a06fc207017702cc05840b7840e02c444c807d13ae02b418d85a5016e00b44d340b7816201f44eb867120b6286c2c78607016b3ffc37a40ad815a2632059c6ef02a502b61548978810b0464057407f914e25e203ec2af12f101ee4ff8a1b13e628240ce9303065901e632d840f07c901de2ca8fa6802b005403b86290c16005203bc07700f201dc4d040798f8a1c7433988e280ef005403f807d103a4dca00ac01500f21eb4392808500f601f403b88f31b3e236a03bc01500ee01e43d58763015a1cf403d807f098e12d42ee858f0fa901e600a807f00fa01e46c780ad80f601fc49984b7124101e63c08725010a01ec03e83df016901de03b807f00fa02b200ac07700fe01f400a8079015b216c0a480ac80f301ec03f807d099601e40ba86d50da61d6c38d8d8f1b3e238a03cc08500f601f446888f70b1e04ca00ac01500f102b603b808500f601f44288d9f10a5005603f807d1b1e1eb43928015010a059200ac07f00fa363c3d6872500f6367c00a89be80f3056449d849b017501de03b88e700ee05440a74077810a02b403c8077032d01e603b888d11a201ec03e88ab10fe082c439407780ee02dc059807900fe3c947e88f0f1ee64e747b280df1ed102ce03b80b701663c6c03c807d273a3d2c03e80791e363f447838f511e9a037e2438138816701dc49f80b3067e071405b807b00f206fc79340b3924a01de05b831f00ee02cc2d38d3308c235c467d815501be00da09cc8ef064e235a059c0b30271)) (q (ReplayFast.packedGroup 6 0x1f1438e808902a501ee0588067063601dc2d39217004e131c7fe882a80ef079c01782071eea30447aa940f0b79019e0f38a4f152e0ae49b987c50f86480c119871d0c160c6c30185a7242e29640138cb520920cc478c857f095100a63108642804f009c4e68067000a00a403b8a0109920f84246807a80ef05c4033402980ce001424d89eb00ce00a403e80af000a01dc8e380bd0c7e053203bc07d14061f7405b807f0c0a01dc5c540b780fa1c3c384874124064d546048c4326a24122057c66f000a0c7435585a301ca0e342fb863f08ee0d8c0f481851a1901f60b98067005206f418e866f10260bfc1d1807d0d564c4422892190a6a3bd203eca030052019c0de82ff0cde0c7403e81b906c6019c0de8605000a12340b98029037607540a980af13d60e0c49582cb160902be03381bd000a123417f866f00520c7406e816d175d01f610d87dd00ce06f417f8d9500520c746e3868d03aa3f6c879407b940227d44f584430402281a013c027016101de59089a117260afc06d4027804e260c5038077042207fc0a94027940e00a401389eb018603cc501402780ee281c2d7850f004d01de50182af038d019e05b806718c60abc58440678b1e01dc03d80670052030c0068207016e0ca49b987c324061f2c34387c50e160b443058f671b860e8403e86ef01be0a340d588f1066e0d84075407d816e05a45cc407b816e01ec63082af160d01ee033860b00f64dcc3e586870f8a4a7403e80af025e2eba057c07b134101f6033860b00f601dc9b987c5253a1e4c014824d134101ee03393730f8a180c03e80670c9a02bc03d8cc6815f02dc0578c190c9a0abc1598b0700ee00a4033860b26e61f0c9018dc30f961a1c1d084371ece504c0d5841f04ba1f1494e8e63041204bc61c89050ff902be033860b016e00a403b831f26e61f2c34387c5253a1c7438586ef26c607d4103811918c2318c057812f18b101de05b807681bf00a4061816900ce003410393730f8a1c2c3778006816f019c05b80df02a22aa441c8abe82a3019c05b802902fe2c2206fc067016e00a40a880df02ff4dcc3e2879326aa03cc12f40df81be26820a8d3730f8a1e4c29087dd26aa05441b940dfa676310a05bc0b70426019c9b987c50e16037c014831d02fe19c40ea908b16122ddc82889a082ff019c014817f205e081c031417f9342019c9b987c324061f2c34380df042a2c14554816b02fd085606f82a91641084e05b80df15b20aa459d40df80ce00a4061800d040e084c81780de8427019c9b987c324061f2c343860b005226845d78b911b862b5406e40df80ce169401480df063a19c40ea81b721163fe206fc06726e61f2c34380290186037c64f8ca50b1e40941d040df80ce4dcc3e5868701be059466140df80ce4dcc3e586870992110c5c89351002e116a05bc06700520c7405b867103aa422c66340b7987e2efc5838067016e1c645ba40b780ce00a49b98a39205e1f1408c82070e3a02bc71d8675114501c61338f1880cf084c6538067199205cc1c1844111d23332033c213194e16640148213194e2c2c6668067195a32e40b98615055e11041768ad518c9019e6228ccd16162f0477d80710b4a00a418f8213194e1f5437a884f0e36493410382af18ca16bc06f8cc5121e075403380b6842700a41098cc9018601c2109c029042631145bc8bc105763c04666421381e63332014c029037b2734157826082eb4dcc3e28625016208841b5415b864a1a22051c39b1a4a051203ecaed27ba331a014c07d0052028c03e8029042a00cc9b987c50e16056c5ba8eff187d056e03e8029042a00cc3ee934e82a32ddc41c8cc680fb00a40ba8b20805300a410a803326e61f1c77d8151005a01f45218703175d01f610a8033005200b401782070c1601f20a8c151042a00cc9b987c5151a43940de41518052085401993730f961a1c3e2879315da084c2d384f7121e26845488c4302b64ebc9b440298052097410b821500664dcc3e586870f8a1c2c3e38efb068a037454589270e06327c10c81ab0cca26fc07e833302320cec660822102a209d210cd3730f86480c3058dc3198500a60148215006621049b987c5043226842d98ccb00422c246638221841e0b2210cc2151fea00ca051c2150066182c03e8207014600ba10bc21500664dcc3e28efb042e49041e1858f196d085e10a803326e61f0c9018a831ed62a4210ac1711402054c4fa801112a906e61d191c680e32de41548b0a805301c4014803282cb19ec0b9402982ca06e4014860b042e242c19d838d005a4d6c43a811908e61234929858f042a24246044217805e081c43e8599175e3dd45fb4165837200a410b93df02ca301210bc33b005a0464721890907a5085652180dd07862ee20dcc17303722e2c5968bff17a20aec92f8acc837300a40b280b0805300a45014071800a126c4fa80b1140213540b98955135a132c13081b9140a01c490089830686280a0dcc005091a06e2109c02f27324f4a106c32706f108167d780dc83eb48f40dd832705b107ce2bb80e483e34854377855c83c7508c4b441dd84c20dec71e41cf89e6336479a41cda3da47d425590948147168c7178985112a0e3405141cba7be18ac60241c58606022a0e0ce25008506fe2188370837b180c2898a02835348543158f40833b18945d2403588c2) (q (ReplayFast.packedGroup 6 0xc6c90b800f26e61f1438581f1011626849e985bc8117018c00785a5010a00b4006820726e61f1438581f10636485c0138671211621a412584a110550216007806306524dcc3e382610c06021404580eb0e0604d461a408b855e07bc0108c1c810b0ca403193730f8a1c2c1308085055e07bc0518021173d02169b987c50e16018c05189a0801f018c1308085011605cc00780d9001a081c9b987cb0d0e0abc33d8b95205e305206cc00d040e268481782af183d022e04293730f86480c3e586870c1609840b982a901160abc6e1867b15aa2d0a045c063001a081c4d0902f168102160978062800f018c23080071b2e00ec033808b033200ba03dc461240e4c62033c38d0c961894830803b270204d2003c60b00c600341038017000d0196680847680c7018c13081750275018e0ba8a1526e61f0c90187cb0d0e182c130817502e6019c168806311c23d9c6e182af06820ac415080d880c70984031806502e64dcc3e5868702ea1894157867b00f629f45309425095901ee2c7860300c60984032937302e601ec3e28513004e192c0428671095a0714845923f1ae1021632582af0b1e4dcc3e5868707421f1494e817502ca50ac81785a716b61974103824b278d01ee9b987cb0d0e19642c783a1086e008c2834065a6e61f0c901806302ea01942c78f6b09b62a1a032c06302ea09840a8858f15260c6c033937304c205d40f78ccf0f8a4a7430186230a26129c0138ca90c96169c5ad846104960482031c06500c605d403d89a1010a312a03dc06504c2018c0b493730f86480c0ba8625029e021403d89be829f4dcc3e1920302ea189406e807b9ed601ea042d3730f8a1c74385902f010a097a032c26100c605a49b987c324061f2c34387c50e1639a403281c1029e059a0b4d3730f8a1c2c18e81d5001e19c4032908b02cf05d44d09051170101960ba82a9167d018e312806504c2018c0b2c175055e2e72031c26102ca4dcc3e2871d0e160214031416584c20abc9b987cb0d0e05d4634816518b505460ba82af18cd018e0ba82af183500be312885d005d0076031800d1c5e4aac00e414f82d620aa09ac625071a05cc010857706163e4a097c03b0117189404540a38dde081c051800c820b368401340f993da1802079cc330dde2ed2075ca2f055e299206fd2852535036e2fb868281ab12ec01340c19ae2009a05bc1b110f102be99786c2808b01646704039a2c2051498c863f0209003e0ea80392702003c35c8167262201142e04077800a013631f80bc808b21841fb403982e20c7401c931103aa19c4183804d284a335c2bc8072807301dc435867103a6011403381710071011633881d5063a42749e8819124de43b486e868d001e0b94022407b8b1e32fc30180170b5e0354060862d09ca4dfa02fc20f015e446c02f909909f6127405b83ff1a82447a02fc20f015e446c02f80db21ea02dc03d40db88163cf42388fa9061203d407b90130db6419203dc07b006502be0b9820f25dd017e0b9820f0b3a0e0c29587990e9e10dc02f83c5091a1e6c38887730c0a0b3c08c925d229a009a02fc0af041e16740b983830a561d043e5805f076e18b41f08033016f126c22840af82e6017c1db806d041e0f841c18521015e446c86b90f118824b3494c911d051e43ec24285790a8e05cc1db92af08a220f4720910f201e069c50f93010e2e446202fc173041e0f841c1859d0a561e643a784370a4243f488583c1188208c411c8c4121d605cc036805f0462156c94c910d21f215e41478625255e114441e8e4109c6440c8058427034e053c3b8849908fa4422057c0af1d0502d68c1917d095641ea057d0fd076e43fa053c58302e502861bb8e2a812f118c28e9330811700840f940858dde4d8c103808481130b7c169401988ee38d400c407f813a3bc4695407d8f9204d4232847680f7022c18540078c4a02c446f800680e33e4c0b9403b80fa00ec038807b1cd6081c01a80170c16072c929407b8c4a0c1c194807d007601c403381730aa2114403d85391de901ee22881731d62467c1df807a80fb00ec03880670c4a0ca452f81b30cf21e0c016849c80f701c410382050c56182c71083cb10f900ee01d807100ce18940b9832900f6154400b8451060e12744438539234501ee058803b00e20ca410386251126046407c849d063a07545b2867121da3c8c053403b80ce168c03882070c4a05cc194803b278206da01dc90b071a07ac061803b05ea16ac4df403b80760e3424a862d10021f2c3e184c30d0e480c01382d702d6268201dc1a9092a00ea038c067001a38bca0088a080cf0ca40f3817327fa01ec03e802703ce019c058862d0f8a1c2c38e807f1bb6022403884d9039101c65b580711875022603e81e70c5a1f1401386030a262564058806700fa01ec31687c500fe219408c871d0c4a0c740ea818f027a4a04003407f8ce2079c3018b310e02301c18e81d52116304203ec62503ce001c03e8331136101f603f87c501621894773807c80ff079c0b993fd0c5901f638e91d5000d019e033807b83ce18946858579093a0672033c06700ee0754338807b0232025c007932f0a7d01ee03393730f8a1c2c03b80b103ce28e45ea825f179d01de0ea86710636169c05a938d0142128c90b8e5120d2087c8a54067863602c403380770b4e485c013807b26e6) (ReplayFast.packedGroup 6 0x5dc0038049000a0c740e386370366194c2388dd908d605c401d81430096103c04e8193013200bc0898261261e1584009c01301721a5a04cc22f018a4ef2025c007000a11ac32981c70c6e00ec0d988130b52310481c809b25d9012600381710286001c00281c70c6e11ac32981b3102648b40258049013e14ec04c409f800e012c0248005038e18dc23586530366204c916803b01334364130404b800e00140e3863708d6194c0d98813245a0d3c03c8261261e14ec0224049800e00140e3863708d6194c0d98813245a0c74074847102e21234337804b1c9e48b40e4814904063a6c71f8e5905aa3b5c75c809901ea300420e81a7052e3a340a88139009207940b28158809703a432986ab0b8e012c16a8ed7013e30320a4ce4f03923a6c71f8e5905aa3b5c75c8ea101ea300420e81a7052e05440a48139253e03fc11541c9815a001a0e3c007038b06cc0b88143019506ce00380191b9506c635584510a6a01820d4c311000d02e626c80b883333a8c8b9812f22d9058e885813b220104de0bc81da824b3cac4d88125142902e626889f6816f47748f7812f1da9008e003849b0cda02dc0118504816f001c3368171093602dc23980a7241e233409840b7800e126c0b8866d026e16940d98f370716153c05480eb249204c405c853903ae02da09bc007093619b409b85f71cc2129433c81c71a8a4f9209bc0070cda05c424d920d0262075c2924131800e19b4282411586a613ba087c08303510346011920c8193185433584d9018102be0bc80c0812f3ab48c0813b231901fe07f8fde80b70c9c327820d0e221c9447f401982e2034403b800508a2471c337863f0c3e15bc10d801906c60c74156929100b611c4235883d0816043c95181151f12073c5eb8a1c80b700140b880d108a201dc8e3866f0c7e187c2b7821b00320d8c18e82ad00fe49fc002863f02e2034403b8451238e187c337856f043600643468363063a01fc077841501921abc43d929125460b0402d846d126a0c1203fd2910436116421781150182276402380b5027643aa00cc451252239dc2a4891101e2204490c809d019a0d6c20480af012e0064149807e81a3001431f8061000a15bc0b8863f00ee04c48e3821b01a204dc0cc8e80826f0e9c71240d184360342098c0050ade05c431f846b188202641bd8eab21de091c130412788e20182087c2eb0055034602390ee80ef01dc05e85f70c7e11cc31f86e70bea15bc30f86c9029e1b3441e80b924ce21842b6406d86fa15bc30f91c7006218040158659063e142c04c806d0c7e11d408c8de904fa071c06840fb825e42ea073c8c31cea053c73840d184c202c487281270c0e149c38893cd0c9d01b630f86590c8a11c408782f901f500c61c3838f0b4e15bc30f865d281218ec31c806d08ea00c401b81090606072a018c031040607dc06882851e9101b62d3865d0c7218ec8e394091792187c2ff846501ce04c4036856b01f70cf41308025156501b62d3940901ce11bc2b7820708ca17fc30f856b026e0d2c19e8153004a098405881db0cfa42947518fb7204645cc8ba80fb02c601b43f84131a81204c40fd827e821f196430f86450936195408785fb08d6412c0e292910361043e18f86af0ade037c32a87490392026401b810f039709840158f88839300c47258136838f102c280417f82fe276409a918f20fa12ac8c4416982d23ac20e2c1c51d4a04d48bd41c582aa0074753419d833a3ee20dece2b08e506e684991f3095647a20dbc12f1d5506c68bf8eab0276462a088c889115a1f9445440a3870e044416180d1046a0f44051408b874e3132010c4c309a2022c18a85e1004106ae07580268353021c06c4085909621d4042417f82fe46520cece3302763eea0ccc13521d5064676f8ed11ccd063e86490bf026a39ea0bfd19d095642020bbc61f251e240c28b92f1061a194c32b8f110c0105d60238d310162357467f41739ede0b8a0b6c0bf0d2505ae0078474819f05c40674169826a467a0b3c42f2691035600780d482cb0e5c0b94155875a05ca0a8c44702e5053e1d9817282770ec40b94135876a05ca097c3b702e501ae035817280db01b40b9412b875e05ca090c3bf02e503fe1cf817281e7127c1ed40eb893e0f72071c49f24d9009e25e802681b3130401340a98c96009a051c5ed025500fe071803e811712c43c087630e4a1fb4856408585b611ca03dd0a90c7e42f2033c21d02e5018e1dc8172808703fc0b9403b83ee026201ac0dd1b2226fa019c7d702e500be0aa802680431f9c335401d877605ca003c0070065005e8158026801f1184013400d85520abc5a6400780c600ec0108007004e018c006801d040e003c31281f326e61f1438580430f8e180c0f88cf4801b02a49b987c50e16003c03182610c060034033802f010a005c30582070086022c46f924114ae028a006c0a9001e018c01a807b001900d6007806300f600d2054c0d926e61f14385800f00c600bc103804309b602143ce80a881b34dcc3e19203001e05dc48d8f671531028e301834d0e01022e9b987cb0d0e1f1438589a1172207bc0794085801a081c0f8402d8f5205ca007c26105520984031800f01164dcc3e2870b005a0984031800f03de02144c4408b934207bc1548b25010b008401d402d81462d02007c063010a00b400682070b4a)))) (q (q (ReplayFast.packedGroup 6 0x7b641e800683bf001c00281de83d3001451241e7800a336a0f2c00511c9078600285cc83bb001438341db800a12fa0ebc80b000d0756323800683a7001449c41d1800a13c20e7c8c9000d072e00286b083931ef400341c7800a3e2a0e2c0051efd070e0028cfe837b001469841b9800a075a0dbc00526ed06ce9898006836300148df41af800a476a0d3cef3000d068e7308006804b001401241a1800a4e5a0cdc005271d0656924800683270014841417f800a3e1a0bbcf11000d05c669e800682df226c0034169919e001a0b2d243000d058e0f0800682b7001419041598c82001a0aac63b000d05463368006829318cc00341478c62001a09cc621000d04de30f8006825b001419f4127800a0cf2091c00503b5046e00289c8822700144e84101800a253a07cc005139d03de2b7800681eb001457540ed8c7e001a074c645000d038631c800681af18f400340d3800a0c0205ac0071fba09c47e5812f1c7102ce00289ca815f196c20b40ad800a04da048c00f037a05aa047c005129e00444e7403d807a466c0db918a80df103c345403d800e049c24d80ad000e0014057918b0936049c7de848d016618e43198eab007a01bc0dd908303b6058405a80ff141a274c047908101ee046c35981470d0a040434a8091205206843798def101a056a048c00503b6373c04840b5800a076c0b090831f7a00f46e789f7011e420407b811b0d66051c34286951d9240a4048c1af1efe412c18f81f9025a43ba047c161037637346e786db02f620ec0be90291eba035c32e80f50b1a046c62686b709921a7c048406f800e0014057918b093642ac0378161127203fc85a406f800e42ac09380af2316126c05a806f0e1a027a037c007093602bc8c590ab016a049c755808f01c23ef401e80b30c72373c36d8183205219740d880f503363aec08d91950d6e051c50f86dd0d2a070c14f806e811f42ac0708fbd007a02c47ae816f016a063436d902902a603d44a482bb02360c2435b814709921a7c34a808f1f3e47041058268816b001449c80ff12b502ce0b4918a815f467c00380af08d6187c6e7856f04c200ec755824721dd02be003849b024e02b608280b92339027e002829c81330014003861f04f600ec23681948117001c24680670c7e01ec461813b214d021e88d8e8d025e442a042c007000a02a49c69347001e041432180450602509c04d8395261e0b7c1bb4083800e003c239831f023a043c04186570c5e021c042853910dd021e007831f015200ec39c827e810702a49a3938d001e11cc71680d48103126c0034069864e314a032c14f0461000e0018f3102764bd2026d0eb21d204ec740401984c202e4076400ba5fe10342284005800e001400c863f029a001c002801905fe01340348343001618dc235803b0c7e0192034c0070032001400582ff0c7e01340bb821b029a18dc23580658d9e01ca026c007009a0c6c002800b003218fc31b82ff08d619bc0a6920d245a3cdc0228072809b001c00c82ff000a002c31f863708d620140a6922d00e600be68b81f7250d006600380190636002c05e81c51b8d006601780070032206a017c007001600bc0b892d30ae6086c02390f4805f001c002800b08d602f40658633003215cc296838b0726180401782c30106021c0bf810e805f001c0058005019600642b9838d0c6602f42358171245a0772005c007005e001431f8061000e05c40058e77000e0014017863f009a00640328069034a11da034c007000a00bc31f80bd02e2013400c866f010101960038005005e18fc05e8069003201340b8866f00ca02062b9845122ca1aaa034c00702e2048a032c007005e006400280d30c7e002c0b8822d055a49fc3e0404d800e002c0b88005009a00bc31f8e7700c101360038005005e18fc0b880612832001c002802f0c7e0184003800508da00bc00c800b02e219bc2b984510072068c032402f800e05c4005802f06360124228804d2646151413285fb00cb0154032404d8436011c0b18e8c805f001c0b8800b102619bc0179239265e0d7a017c049000e204c003800b02e219bc22c8e7703d9002e0038171005e022c00592910093012402591cc8093026476281551d9d002e0038005009a022c017848d001601240258155003a02b2025d1df02763b5a024cec500964732005c08b029a001c337921902e21144005831d0802103406a92d9113e038a005c007009a022c409880503a2001431b802f02e2027c00592f10102053407c85fb0ad2226c03490dd00910206978808108ee03e40c286530f81020600385fb10c2226a024c191211200740dc400b800e05c404f802f063a19bc024800b08ee17dc90c8451081a43740c9400b813e001c0c2800508da074402681bb0c6e022c0178171091a11443e080e50b1a194c2d3821b05d21ce498780810015027e01780af0209026600e804b826a4712005c04b00162aaa024c00702e200bc05c8048809b0134003808b005e19bc32185f108ee0c742a7881302e211449488401058e03540bc80b513b204ec8c8408b800e0c7400281710cde18fc00c80bd011602cc228408b800e001431f804d805e0182025c4c3011501260248ec31daa055476640498092007409a91c28093472c09d91dc805f001c18e8005005e371c0268007063a00bc0a68dc6805f001c0d988130092) (q (ReplayFast.packedGroup 6 0x32018c16b015a0302015c13902b20544091819b00560d1c33b402b827205640a88123033632140f286590ca200ac0318001027202249ec402b88f211d47e0817b03bd00a623c8475071e077c0378df28033014c0ef4011863e03dc0d1847908c601dc0188bdb03bd003606980008007000405380ed0091000600181d70002010407b803c80030034014800300020bc40a9801907122564505801113f1006600686db016200a409186ef0e12480c05b90a50192074a000c07b0006000400680bd02721b6c01d801901810036001802b001a04b4179400d812e0104001823500a200a407b86af0aae00340158123017a027c06f8d2b03b60e3c70b804d01160e240de40518052048c00180bd008204e4006803d216201c40de846b071200ec87a403da64a025a015c029008200ac01e9291019500f60918003017a04e400680f70ab64a44030803d06fa11ac036803b037a02c40d08153027e17448e4402b8052048c00182d105e606d43c780b9018100a602a8003017a0104028807d00564a4402c808d0aae00a432c81ca8057000c09c802b025215b2015c00d000602f417780cb00c211ac015408d800604e48254059800604e402c407d80a2015402080bd001a01f4070809f271a025a03ec00302724e2c17b4051a552000c02a813900fa04a417980bd00a101f6020855b01950166094904a80ab015402c80ca80f7036c0014059801a038405e809f271a016202ad2910259010602a80410a4215cc0654055801a01042908003027207bc22885c9017a0154238840b08d615cc01d848100523efc7b08f9524aa42cc5164055800602f4948807d025a0722020c00d0082015403d83a7007a02f40f7845125221724969807d0f4a023405285b303f102964858003027207ac9f880c30f6e49cc0d2904f19f60b0a046d0a9215e121c7fd407b80aa171c04680f9055e2c3c07f919280ab01044fb89fb012e0e9c2d9838d007a17248c9918702763aca020ca1313f2282c07f84d5231d00e60c88135000b47648f284ab211d000e130803900060abc07c4003800600e4130800d074e00f405e8451000a0384012d38d013d00167589047048e49f487a40038006003401c812303a208f40028471014a022c0d08f89208e0154297814925c900160018005047a000406380390246098404b88f9208e15cc0a2838d0676365c0ce8061045a4bcc5f04005800600e411e8005012e09848238a5f0ae50016006812308e20094030808b08b210c402081a0800700e409b80050352000c00680bd035204dc1c0803b0bf611ac0b88f0b00c1000e00680bd014a0984001846b00763e22001c0c70246018423b80ef25e6000c03d40a5801a048c238879701163e240d04005800a0982012c679046d001600680bd026e00e404b80a5000a02ac03040058162048c21b8127004a054c00290a522ae070a055c46b0d9d029628b80f72645025e228805986f600f201cc081001b016401c80ab012e029407f800d155e0aac07a40a5807207ca04bc03903e6463c8c6815101d217c4073847d09b2409c6ef8026811b16cc1ae403981ce00e2020c0a503f100e60558097011a15cc29c80411f12049c01c408d82ca0232020c0b501ce3fc407d813703aa03a402093c681f7039c11e40b5816a039e0e78058816b08f409b80e90cae19642be409781ce025a055c13701d2054402c40a580020914052405980b202360a580ab08a2039c1c68573232204bc7584059826e03a432c865702c6075405e80ab01ce016405a803d01f611442058287020202347534101825e3abc23d81f281f702ac05a803d01ce196432b80fb08160a1c080812f02063aba080c103231d03ee0f18451007901662988059072a00c410d40ab9ba202ac09b816301d2196407d9169007a114404b91a10062040a07dd18d10c203ec01e40aba34204044fd810902221edc0554111a0be042626a8b0e8203171c080410383e613540ba41018b66469207dc14f026a3ab2073c0e71d4e040c8bd40e7825604bc75240b7864e023c05940b58242053c75340958262114203dc2af020101b60738121026a01ea032c0b70097012c766814f1db5012e090813523c100e60ee81988013002403290d680131cfc118812f1d0d001e01e80b5009607a40d3812502b2001c0698039014e11bc366855500ae392c084908701aa4af413080b90011001e01e80b50d9a00e406981e9034e04940258159014e11bc95e8e4b00ae02540889001000e05c40fd8122800f012c01e80b50d9a07a401c80d3034e049404a80a7022240042378e4b00ae0df40ac80fb02e217f40fd800700d907ee08e8ef100ba196c2094111814217f416f81708073012c05380b5007a07a40d381250096056436680390ae503ee73a80fb218900e60ac846f03f6034c02b85350a5a00e41c5865d0c024b9418f82b705860b7448392831f060442025c0b5007a03b40258471239907ee29c92e2824b00f40aa80d71dae47c409791de800b00140924175800a2b9a036c00502e9001e0368006806300c4003407b80f6001a088c0050221039e073800680ef01dc00340398072001a006c005001900a60148006819f033c00341f9800a42d20fbc0050fa107d6002828083e7001448941f1800a346a02ec00500b901d60028074812b025400341ef800a0a8a0ecc00503b1) (ReplayFast.packedGroup 6 0x4f436d819f04c227dc07c84dd064e4e0c6c89309053e00fc00a8e58803b001c007c00f003631c4239816b0152001406080d519d206041ba80250cba10140484017800e005c00d802d02d5005e054800d027200140ca815903ce0122003c01d0032005c0038041000a008404085008043000c4df802101b9007600380410006069c4df80dd09b20082003c0130172004c0158007218e007473c801b0242432a015c013000626fc06e8021002e0072010c60701662c0419382a516d2240418f8c99197a13142c9805a803b004c05c8019a3e63b7c09a91e4800f003400180dd137e0aec00281d309b2001c374801902ee00040fc80ff23c900060d080011bca06f48aa81c28033005c0e94007800e005e00d8018800f47cc8e9801d1dbd000e0188007091a006c00b800309a2433c1d384c309c6074c058845f0c0e05b40198cdd0af6070a001c0170986001c00d803109c6000c0158021005e10bc079402f81ca128c01e4021821600bc0108476805f04f41e3800508ba118c25a8167005e1dec90f8047249a02ea015c003001a001c0b084e3002e006c01882d100561b6c010826101723b7c82a90cf1fc201ac67b825680430474010402b800a138c0188003002e001c171800b063e196c00d802b031a220c23b85fb0a7a00f610d80470172447a015c00509c600c40018017000e0b8c0058471031600aa005c00b0cb900ae01884e300064bfc20a845080434a440714003800e006c002814d00064d1c04f4003800e003400d800308d611c40a680310042138c00b8139000a00ec01e82610f5e00ac1bb804500a6060c1ca80790cb9011609c814d00760b440c680450db63442010c00d000e005c261801b0062138c1e38003029a11ac1ba8021027a00bc75d8045017602e42598708808b04e41039427008d00be00d80e501d500861ba846b08e2063420381aa802f001c00d8031001a04e400280a9001e043c01080d5000611c413081530162012c00b8085005e1ebc015804503fa1804026908710960c9c1c780510225012e003801b004200c40a98261031e138c0e982af011d008606084e30072041c010929102ad00e606a8daf0209008606a80c10152138c002818120221142003c4e3000a001c21b80210dce00e4007816b08e631c40a180c10cba0604674403989c6130c0a980b104c202e476d824702290086003800d000a04e40ac84e3017e3e940a9826101660c9c1528981007200840a089531202114201cc0b302d6046404181d30e65001e006803100ae001409c815902d60464003806d09d6012a018c4e3007200c402a805789a2019202ac4e303c900e600d848d09c600340f381bb00aa1354374804908be1fcc257813d078e079401c40498036048c0048139001e030406a8049021a05e417e81050bfa2884039405589c6079c02a80b3064e054a02ac01b09c600240af805509aa13444fd800f009207840cb4055803646ea026c18f236a13ac8dd4043820e06040ae402d8022000a014c1ad21b9009e26c8eb7236e04bc8d74013800a0204284400580520544009800503ca010a002c0050026009c0168472804f009c0148013009a36fc328800508de00ec32b86590086102c0438287008d00160a8804d002600a46df816b08f211d42328043252207b42058d13258a0012016c013005211bc0164051870a046a026c02902a2004c228804280030224000404985d20002022c2e1000100ae16f8000805305540004027828e000200dc0ed0001004e06b8000802300441c6838b10c6004c05480eb2289004e02b801300220e3400d818708de009c012804302160012012c00102aa4cb200dc1b906e20102009c17919d1004600480130021006626c806480270064237800901e20ffc0db8012803311bc0048e2d094a05e4009c0d90ae600160e68191025e0012008c573008500260008137002603b407b8011004a01dc01480450032028406982df00110066000801301ee00940148c41003603b423a80191a0900a6000801301da0044053402580020044009815501da01dc0068025005200ac024811d023e029c000807701da40042378e4b034e0172024c0110083069c091402b8002004c076807702aa00940148011001a03dc6bf821b015e11bc95e800980120982012c001002601dc0aa80d080230004009801100ee055401281e50046027a008c001002601dc07680f102aa11441b881bf255e033406981b1052632140b892bd0532077c23c80112449004e01581ef002500de0a6938c802700040678193024600340098de702fa071c2b382e7006e05bc2fd851d022e03143a481ab004e00f605c8038806f00040678193001a004c2b38089024606246f3865503be1582009c001001a00ac067819301ae004c32e85f50265004e000800d026e194c009803705be0ddc00140378a3a04dc2b44013819e048c0bf8137002600dc7788568806f004c00680cf0246079c0e2916a8027003411a80cf024605fc02480370082194c01e821b1a56157c00b801304c10126020803d0436033c091809d0b510106000802b019e048c18f8193007a035c03a80d3029a19742e580990aca096c13e818503b2026c0e28aef026500e601c91f2807b000406980cf0326145c099402b8002034c09b815902a2064c091802b026e056432c865728123214099402b8056))) (q (ReplayFast.packedGroup 4 0x5c84c90cf09b2179a00bc1bd00be068200ac06703a613648f291d302763b7a009c00d000e04e4004819508a100466e984508017003409c8009032a001c002800a8003000c0068139001206544df80dd057600140ac800f000e0464238846d01fa1c243b680010017048c01b81f68003019c0a6800502720564246819511f6074c00084d90c2a01fc0fc4009801e001c001801b002600242398475002200540058023002e26fa005c005063e14140b9800a802b006c0048473000e11d4008800f0216004c00680051106236484f8015023a4bfc00d847308ea004404a801b08e623646388139000a4c640b480a30a0a21ea00ac13906ce056c204865c8013006c0068007000a17dc00a800901e2006400e81f5035e197c11c8023003e056c0498dcb03e100762fb800d002a0064004801b000a027c0d9816880330794003401793ee03e40348956802b0054003801b001e000c0028505137e4a4409689f7016e009a00ac0070036000c002850508a2487c0ba40138036003c0038005002600a486e85052521004e00d800508e611d4638810b1a5a010c027810719d21a74071865d08124aba007c00f001a001c0018139032a03e4060813d027206544df8327006a046401c4007800600340038017002626fc00e818f0026037416880c10032) (q (ReplayFast.packedGroup 2 0x2c10d8e25223d002e0728450800b003400180070012000400587090272065406e89bf001e27dc22f86152372142c002932308a1002e09c819501fa070408c826508a1001609c819501ba086c7129099002e0052000c00f001a04e400481950006037400380050002002c008801304ca053400a81770076) (ReplayFast.packedGroup 1 0xd027200240ca800102460012000c00d0006001c00480010272003c0ca802109b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36461 : (runProg 6 (evenMask 217) (s36461,get4 s36461 0) p36461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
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
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h52 h56 h63 h64 h68 h76 h84 h87 h90 h93 h99 h100 h106 h107 h110 h111 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36461 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7197,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z4876 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1953,(R Z5474 u107 107),Z1953,Z1953⟩,⟨(R (R u121 Z2964 121) u122 122),Z6700,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4164 u84 84),(R Z7357 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u88 88),(R Z5008 u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2200,(R (R Z5678 u100 100) u107 107),Z2200,Z2200⟩,⟨Z3326,(R (R Z6796 u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4480 u100 100) u107 107),(R Z7544 u52 52),(R u1 Z404 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5158 u84 84) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6008 u68 68),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3546,Z6900,Z3546,Z3546⟩⟩,⟨⟨Z684,(R (R (R Z4775 u12 12) u76 76) u107 107),(R Z7744 u28 28),Z684⟩,⟨Z1718,(R Z5299 u117 117),Z1718,Z1718⟩,⟨Z2735,Z6300,Z2735,Z2735⟩,⟨Z3741,Z7040,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4001 u12 12) u76 76) u100 100),(R Z7228 u28 28),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R Z4906 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1987 7),(R Z5519 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),(R Z6725 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z293,(R Z4240 u117 117),Z7419,Z293⟩,⟨(R u56 (R u24 Z1189 24) 56),(R Z5060 u84 84),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨Z2297,Z5726,Z2297,Z2297⟩,⟨Z3376,(R (R Z6827 u52 52) u68 68),Z3376,Z3376⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4607 u107 107) u117 117),(R Z7566 u52 52),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5200 u90 90),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2560,(R Z6064 u28 28),Z2560,Z2560⟩,⟨Z3594,Z6924,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R (R Z7763 u28 28) u111 111),(R u7 Z716 7)⟩,⟨Z1779,(R (R Z5352 u90 90) u100 100),Z1779,Z1779⟩,⟨(R u62 Z2792 62),Z6404,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3789,(R Z7079 u111 111),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4031 u12 12) u76 76),(R Z7273 u99 99),(R u1 Z39 1)⟩,⟨(R u24 Z971 24),(R Z4941 u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u56 Z2042 56),(R Z5561 u93 93),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3118 u122 122),(R Z6748 u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4291 u90 90),Z7475,(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z5081 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u111 111),Z5817,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3427,(R Z6859 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z609,(R Z4679 u117 117),Z7608,Z609⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5231 u93 93) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2610 u122 122),Z6152,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3641,(R Z6964 u99 99),Z3641,Z3641⟩⟩,⟨⟨Z774,(R (R (R Z4820 u12 12) u76 76) u93 93),(R Z7799 u99 99),Z774⟩,⟨(R Z1839 u52 52),(R Z5395 u90 90),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u63 Z2839 63),(R Z6484 u111 111),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3854,(R Z7138 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4121 u84 84),(R Z7313 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u24 Z1079 24),Z4985,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5626,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u63 Z3229 63),(R Z6770 u68 68),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4397 u93 93),Z7506,(R u7 Z339 7)⟩,⟨Z1372,(R Z5116 u84 84),Z1372,Z1372⟩,⟨Z2423,(R Z5942 u111 111),Z2423,Z2423⟩,⟨Z3475,(R (R Z6883 u52 52) u68 68),Z3475,Z3475⟩⟩,⟨⟨Z652,(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z7646 u28 28),Z652⟩,⟨(R Z1657 u88 88),Z5261,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2657,Z6232,Z2657,Z2657⟩,⟨Z3675,(R (R Z6999 u28 28) u52 52),Z3675,Z3675⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4843 u12 12) u76 76) u100 100),(R (R Z7827 u99 99) u111 111),(R Z810 u76 76)⟩,⟨Z1924,Z5438,Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z6596 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3879,(R (R Z7170 u52 52) u111 111),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3983 u12 12) u76 76),Z7202,(R u1 Z11 1)⟩,⟨Z873,(R (R Z4881 u12 12) u76 76),Z873,Z873⟩,⟨Z1962,(R Z5484 u117 117),Z1962,Z1962⟩,⟨Z3018,(R Z6712 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z247,(R Z4192 u90 90),(R Z7375 u52 52),Z247⟩,⟨(R u24 (R u7 Z1132 7) 24),(R (R Z5025 u107 107) u117 117),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2209,(R (R Z5683 u100 100) u117 117),Z2209,Z2209⟩,⟨Z3337,(R Z6802 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),Z4526,(R (R Z7549 u99 99) u111 111),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5168 u84 84) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2506 u110 110),(R (R Z6020 u68 68) u111 111),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3563,(R Z6907 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z692,(R (R Z4779 u12 12) u76 76),(R (R Z7748 u28 28) u99 99),Z692⟩,⟨Z1744,(R (R Z5318 u90 90) u107 107),Z1744,Z1744⟩,⟨(R Z2743 u61 61),Z6328,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3759,Z7049,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4006 u12 12) u76 76),(R Z7252 u28 28),(R u65 Z27 65)⟩,⟨Z926,(R Z4914 u84 84),Z926,Z926⟩,⟨(R u7 Z1995 7),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6729 u52 52) u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z297,(R (R Z4260 u90 90) u93 93),(R (R Z7446 u28 28) u99 99),Z297⟩,⟨(R u56 (R u24 Z1195 24) 56),(R Z5065 u84 84),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨Z2308,Z5732,Z2308,Z2308⟩,⟨Z3384,(R (R Z6842 u28 28) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z514 u12 12),Z4623,(R (R Z7590 u28 28) u99 99),(R Z514 u12 12)⟩,⟨(R u63 Z1560 63),(R Z5210 u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2585,Z6084,Z2585,Z2585⟩,⟨Z3609,Z6931,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4801 u12 12) u76 76) u100 100),(R (R Z7768 u28 28) u52 52),(R u7 Z723 7)⟩,⟨Z1790,(R (R Z5357 u90 90) u100 100),Z1790,Z1790⟩,⟨(R (R Z2821 u117 117) u120 120),Z6420,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3806,(R Z7093 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4042 u12 12) u76 76),Z7278,(R u1 Z43 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z4955,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u56 Z2049 56),(R (R Z5568 u93 93) u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3123 u122 122),(R Z6752 u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4336 u107 107),(R Z7481 u52 52),(R u71 Z322 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5090 u84 84) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),Z5826,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,(R (R Z6864 u68 68) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z620,(R (R Z4734 u12 12) u76 76),(R Z7614 u99 99),Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5240,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6176,Z2629,Z2629⟩,⟨Z3649,(R Z6972 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4827 u12 12) u76 76),Z7808,(R Z783 u12 12)⟩,⟨Z1879,(R (R Z5404 u90 90) u117 117),Z1879,Z1879⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z6544 u28 28) u99 99),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3861,(R Z7152 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4127 u84 84) u90 90),(R Z7325 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R (R Z4993 u100 100) u107 107),Z1086,Z1086⟩,⟨(R u121 Z2128 121),(R Z5639 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6779 u68 68),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4426,(R Z7523 u28 28),(R u7 Z343 7)⟩,⟨Z1376,(R Z5121 u84 84),Z1376,Z1376⟩,⟨Z2461,(R Z5961 u68 68),Z2461,Z2461⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩,⟨⟨Z657,(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R Z7651 u28 28),Z657⟩,⟨(R u1 Z1666 1),(R Z5278 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2663 u99 99),Z6245,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3691,(R Z7016 u99 99),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4850 u12 12) u76 76) u107 107),(R Z7835 u52 52),(R u1 Z823 1)⟩,⟨Z1929,(R (R Z5445 u100 100) u107 107),Z1929,Z1929⟩,⟨(R u57 Z2947 57),(R Z6632 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3883,(R Z7178 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3990 u12 12) u76 76),(R Z7212 u111 111),(R u1 Z15 1)⟩,⟨Z882,(R (R Z4887 u12 12) u76 76),Z882,Z882⟩,⟨(R Z1971 u110 110),(R Z5495 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3022 57),(R Z6716 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z269,Z4210,(R Z7389 u111 111),Z269⟩,⟨(R u7 Z1141 7),(R Z5032 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z5696 u100 100),Z2248,Z2248⟩,⟨Z3352,(R Z6810 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R Z4590 u107 107),(R Z7555 u52 52),(R u65 Z428 65)⟩,⟨Z1464,(R (R Z5174 u84 84) u117 117),Z1464,Z1464⟩,⟨(R u57 Z2515 57),Z6029,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,Z6912,Z3570,Z3570⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4786 u12 12) u76 76) u90 90),(R (R (R Z7752 u28 28) u52 52) u99 99),(R Z702 u110 110)⟩,⟨Z1757,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1757,Z1757⟩,⟨(R u62 Z2777 62),Z6352,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3775,(R Z7058 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4017 u12 12) u76 76),(R Z7256 u28 28),(R u65 Z31 65)⟩,⟨Z942,(R Z4921 u90 90),Z942,Z942⟩,⟨(R u71 Z2013 71),(R Z5536 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3104,(R Z6735 u68 68),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z305 7),(R Z4271 u90 90),(R (R Z7451 u28 28) u52 52),(R u7 Z305 7)⟩,⟨(R u56 (R u24 Z1201 24) 56),(R (R Z5069 u84 84) u117 117),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R Z2318 u61 61),(R Z5743 u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3390,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3390,Z3390⟩⟩,⟨⟨Z531,Z4628,(R (R Z7594 u28 28) u111 111),Z531⟩,⟨(R u63 Z1566 63),Z5216,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2592,Z6108,Z2592,Z2592⟩,⟨Z3615,(R Z6939 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4807 u12 12) u76 76),(R (R Z7780 u52 52) u99 99),(R u71 Z739 71)⟩,⟨Z1822,(R Z5366 u90 90),Z1822,Z1822⟩,⟨(R u56 Z2828 56),(R Z6440 u111 111),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3826,Z7103,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4067 u93 93),(R Z7287 u111 111),(R u65 Z67 65)⟩,⟨Z1046,(R Z4962 u117 117),Z1046,Z1046⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5589 u100 100) u107 107),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3195 126),(R Z6758 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4371 u93 93),(R Z7491 u28 28),(R u71 Z329 71)⟩,⟨Z1341,(R (R Z5098 u84 84) u117 117),Z1341,Z1341⟩,⟨(R u63 Z2404 63),(R Z5839 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3449,(R (R Z6872 u52 52) u68 68),Z3449,Z3449⟩⟩,⟨⟨Z626,(R (R (R Z4739 u12 12) u76 76) u100 100),Z7623,Z626⟩,⟨Z1639,Z5245,Z1639,Z1639⟩,⟨(R Z2635 u52 52),(R Z6196 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,(R Z6979 u111 111),Z3661,Z3661⟩⟩,⟨⟨Z798,(R (R Z4832 u12 12) u76 76),(R Z7813 u52 52),Z798⟩,⟨Z1895,(R Z5423 u93 93),Z1895,Z1895⟩,⟨(R u56 Z2881 56),(R Z6556 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3866,(R (R Z7156 u52 52) u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4138 u84 84),Z7335,(R Z163 u12 12)⟩,⟨Z1108,(R Z4997 u100 100),Z1108,Z1108⟩,⟨(R u106 Z2177 106),(R Z5658 u100 100),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3306 126),(R (R Z6786 u68 68) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4437,(R Z7527 u28 28),(R u71 Z369 71)⟩,⟨Z1384,(R (R Z5127 u84 84) u100 100),Z1384,Z1384⟩,⟨(R Z2477 u64 64),(R Z5976 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3512,Z6892,Z3512,Z3512⟩⟩,⟨⟨Z665,(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z7736 u28 28),Z665⟩,⟨(R u1 Z1677 1),(R Z5283 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6264,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3727,Z7023,Z3727,Z3727⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4855 u12 12) u76 76) u117 117),(R Z7844 u52 52),(R u1 Z830 1)⟩,⟨Z1937,(R (R Z5450 u100 100) u117 117),Z1937,Z1937⟩,⟨(R u121 Z2956 121),(R Z6652 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z3895 u12 12) u76 76),Z7183,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R Z7220 u99 99),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4896 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,(R Z5513 u93 93),Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R (R Z6721 u28 28) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z289,Z4224,(R Z7409 u52 52),Z289⟩,⟨(R u7 Z1148 7),(R Z5047 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z5718 u107 107),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3359,(R (R Z6815 u68 68) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z440,(R Z4596 u107 107),(R Z7561 u111 111),Z440⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5195 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6044,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,Z6919,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4791 u12 12) u76 76) u90 90),(R (R Z7757 u28 28) u52 52),(R u7 Z707 7)⟩,⟨Z1768,(R Z5344 u90 90),Z1768,Z1768⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6380,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3782,Z7069,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4022 u12 12) u76 76),Z7268,Z35⟩,⟨(R (R Z966 u84 84) u87 87),Z4931,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2031,(R (R Z5552 u93 93) u107 107),Z2031,Z2031⟩,⟨Z3114,(R Z6743 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z311 7),(R Z4282 u90 90),(R Z7466 u52 52),(R u7 Z311 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,(R Z5794 u107 107),Z2339,Z2339⟩,⟨Z3417,(R (R Z6854 u52 52) u68 68),Z3417,Z3417⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4644,Z7601,(R (R Z544 u76 76) u107 107)⟩,⟨Z1585,(R Z5224 u93 93),Z1585,Z1585⟩,⟨Z2602,Z6124,Z2602,Z2602⟩,⟨Z3620,Z6953,Z3620,Z3620⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z7792 u52 52),(R Z754 u111 111)⟩,⟨Z1829,(R (R Z5382 u90 90) u107 107),Z1829,Z1829⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6460,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3830,(R Z7129 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4105 u117 117),(R Z7297 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4973 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5600,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3203 126),(R (R Z6762 u52 52) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4390 u93 93),(R Z7499 u52 52),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R (R Z5107 u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2413 63),Z5886,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3469,(R Z6877 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z647,(R (R Z4745 u12 12) u76 76),(R Z7628 u52 52),Z647⟩,⟨(R Z1653 u88 88),(R Z5253 u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2644,Z6212,Z2644,Z2644⟩,⟨Z3668,(R (R Z6994 u28 28) u99 99),Z3668,Z3668⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4838 u12 12) u76 76) u100 100),(R (R Z7821 u52 52) u99 99),(R Z806 u76 76)⟩,⟨(R Z1920 u117 117),(R Z5429 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2933 57),Z6580,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3875,Z7163,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4147 u84 84),(R Z7353 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,Z5004,Z1119,Z1119⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R Z5673 u100 100) u107 107),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3320,(R (R Z6790 u68 68) u111 111),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z395 1),(R Z4456 u117 117),(R Z7532 u99 99),(R u1 Z395 1)⟩,⟨Z1391,(R Z5141 u84 84),Z1391,Z1391⟩,⟨Z2497,(R Z5996 u68 68),Z2497,Z2497⟩,⟨Z3522,Z6896,Z3522,Z3522⟩⟩,⟨⟨Z679,(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z7740 u28 28),Z679⟩,⟨(R u65 Z1695 65),Z5290,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6284 u111 111),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3735,(R Z7031 u111 111),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1948,Z5457,Z1948,Z1948⟩,⟨(R u121 Z2960 121),(R Z6677 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3947,Z7189,Z3947,Z3947⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7198,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z4877 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R (R Z5477 u107 107) u117 117),Z1954,Z1954⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6704 u52 52) u111 111),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4171 u84 84),(R (R Z7359 u28 28) u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u88 88),(R Z5021 u107 107),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2204,(R Z5680 u100 100),Z2204,Z2204⟩,⟨Z3328,(R Z6798 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z405 1),(R Z4518 u107 107),(R Z7546 u99 99),(R u1 Z405 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5160 u84 84) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6012 u68 68),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3547,Z6902,Z3547,Z3547⟩⟩,⟨⟨Z686,(R (R Z4776 u12 12) u76 76),(R (R Z7745 u28 28) u111 111),Z686⟩,⟨Z1724,(R Z5303 u117 117),Z1724,Z1724⟩,⟨Z2738,Z6304,Z2738,Z2738⟩,⟨Z3756,(R Z7043 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7248 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4908 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z5521 u93 93) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z6726 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z294,Z4248,(R Z7421 u52 52),Z294⟩,⟨(R u56 (R u24 Z1191 24) 56),(R (R Z5061 u84 84) u100 100),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2299,Z5727,Z2299,Z2299⟩,⟨Z3378,(R (R Z6839 u28 28) u68 68),Z3378,Z3378⟩⟩,⟨⟨Z493,(R (R Z4608 u107 107) u117 117),(R Z7568 u28 28),Z493⟩,⟨Z1553,(R Z5201 u90 90),Z1553,Z1553⟩,⟨(R Z2581 u52 52),Z6068,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3595,(R Z6925 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4797 u12 12) u76 76) u90 90),(R (R Z7764 u28 28) u52 52),(R u7 Z719 7)⟩,⟨Z1787,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1787,Z1787⟩,⟨(R u126 Z2815 126),(R Z6409 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3801,Z7082,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4032 u12 12) u76 76),(R Z7274 u99 99),(R u1 Z40 1)⟩,⟨Z973,(R Z4944 u90 90),Z973,Z973⟩,⟨(R u56 Z2044 56),(R (R Z5562 u93 93) u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3119 u122 122),(R Z6749 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4299 u90 90) u117 117),(R Z7476 u111 111),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R (R Z5082 u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),(R Z5819 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3428,(R (R Z6860 u68 68) u111 111),Z3428,Z3428⟩⟩,⟨⟨Z612,(R Z4715 u117 117),(R Z7609 u111 111),Z612⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5236,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2611 u122 122),(R Z6160 u111 111),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3642,Z6965,Z3642,Z3642⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R (R Z7800 u99 99) u111 111),(R Z779 u12 12)⟩,⟨(R Z1842 u52 52),(R Z5397 u90 90),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u63 Z2842 63),(R Z6488 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3858,(R Z7145 u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4122 u84 84),Z7316,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 Z1080 24),Z4986,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5628 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u63 Z3230 63),(R Z6773 u68 68),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z4407 u93 93) u117 117),Z7508,(R u24 (R u7 Z340 7) 24)⟩,⟨Z1373,(R (R Z5118 u84 84) u107 107),Z1373,Z1373⟩,⟨Z2454,(R Z5953 u68 68),Z2454,Z2454⟩,⟨Z3489,Z6884,Z3489,Z3489⟩⟩,⟨⟨Z653,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z7647 u28 28),Z653⟩,⟨(R Z1658 u88 88),Z5262,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R Z2660 u99 99),Z6236,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3677,(R Z7000 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z811,(R (R (R Z4844 u12 12) u76 76) u100 100),(R (R Z7828 u52 52) u99 99),Z811⟩,⟨Z1925,(R Z5439 u117 117),Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z6600,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3880,Z7173,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3984 u12 12) u76 76),(R Z7208 u99 99),(R u1 Z12 1)⟩,⟨Z875,(R (R Z4883 u12 12) u76 76),Z875,Z875⟩,⟨Z1963,Z5488,Z1963,Z1963⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6713 u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z261,(R Z4200 u93 93),(R Z7377 u99 99),Z261⟩,⟨(R u24 (R u7 Z1135 7) 24),Z5029,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2210,(R Z5685 u100 100),Z2210,Z2210⟩,⟨Z3339,(R (R Z6803 u68 68) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),Z4528,(R (R Z7550 u52 52) u99 99),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5170 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2507,(R (R Z6021 u52 52) u68 68),Z2507,Z2507⟩,⟨Z3564,Z6909,Z3564,Z3564⟩⟩,⟨⟨Z695,(R (R (R Z4780 u12 12) u76 76) u117 117),(R (R Z7749 u28 28) u99 99),Z695⟩,⟨(R u106 Z1746 106),(R Z5319 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2744 u61 61),Z6332,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3760,(R Z7050 u111 111),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7253 u28 28),(R u65 Z28 65)⟩,⟨Z928,(R Z4915 u84 84),Z928,Z928⟩,⟨(R u7 Z1996 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6731 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z298,(R Z4263 u90 90),(R Z7448 u28 28),Z298⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z5066 u84 84),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2310,(R Z5734 u117 117),Z2310,Z2310⟩,⟨Z3385,(R (R Z6843 u28 28) u68 68),Z3385,Z3385⟩⟩,⟨⟨(R Z515 u12 12),Z4624,(R Z7591 u28 28),(R Z515 u12 12)⟩,⟨(R u63 Z1562 63),Z5211,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2586 u52 52),(R Z6092 u111 111),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3610,Z6933,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4804 u12 12) u76 76) u107 107),Z7772,(R u7 Z725 7)⟩,⟨Z1791,(R (R Z5361 u90 90) u100 100),Z1791,Z1791⟩,⟨Z2825,(R Z6424 u99 99),Z2825,Z2825⟩,⟨Z3808,(R Z7097 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4052 u84 84),Z7283,(R u1 Z44 1)⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨Z2052,(R (R Z5573 u93 93) u117 117),Z2052,Z2052⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6754 u28 28) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4340,(R Z7483 u111 111),(R u71 Z324 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5091 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),(R Z5828 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3445,(R (R Z6865 u68 68) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z621,(R (R Z4736 u12 12) u76 76),(R (R Z7615 u99 99) u111 111),Z621⟩,⟨Z1633,Z5241,Z1633,Z1633⟩,⟨Z2632,Z6180,Z2632,Z2632⟩,⟨Z3651,Z6973,Z3651,Z3651⟩⟩,⟨⟨Z787,(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z7809 u111 111),Z787⟩,⟨Z1888,(R (R Z5419 u93 93) u100 100),Z1888,Z1888⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6548 u28 28),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3862,(R Z7153 u99 99),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4128 u84 84) u90 90),Z7328,Z157⟩,⟨(R u24 Z1088 24),(R Z4994 u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u106 Z2164 106),(R (R Z5654 u100 100) u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6780 u68 68),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4427,(R (R Z7524 u28 28) u99 99),(R u24 (R u7 Z344 7) 24)⟩,⟨Z1378,(R Z5122 u84 84),Z1378,Z1378⟩,⟨Z2463,(R Z5964 u68 68),Z2463,Z2463⟩,⟨Z3501,Z6888,Z3501,Z3501⟩⟩,⟨⟨Z659,(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z7660 u99 99),Z659⟩,⟨(R u1 Z1672 1),(R Z5279 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u99 99),Z6248,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3696,(R Z7017 u99 99),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4851 u12 12) u76 76),(R Z7837 u111 111),(R u1 Z825 1)⟩,⟨Z1931,(R Z5446 u100 100),Z1931,Z1931⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6636 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3884,Z7179,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3992 u12 12) u76 76),(R Z7213 u52 52),(R u1 Z16 1)⟩,⟨Z887,(R (R Z4889 u12 12) u76 76),Z887,Z887⟩,⟨(R Z1974 u110 110),(R (R Z5509 u93 93) u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6717 u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z270,(R Z4218 u107 107),(R Z7390 u52 52),Z270⟩,⟨(R u7 Z1143 7),Z5036,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,(R (R Z5698 u100 100) u117 117),Z2250,Z2250⟩,⟨Z3353,(R (R Z6811 u68 68) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R Z4592 u107 107),Z7557,(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5183 u84 84) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z6032,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z6913,Z3572,Z3572⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R (R Z7753 u28 28) u99 99),(R Z703 u110 110)⟩,⟨(R u106 Z1758 106),(R (R Z5332 u90 90) u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 Z2780 62),Z6356,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3776,Z7060,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4018 u12 12) u76 76),(R Z7262 u111 111),(R u65 Z32 65)⟩,⟨Z943,Z4926,Z943,Z943⟩,⟨(R u71 Z2019 71),(R Z5537 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3105,(R (R Z6738 u28 28) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z308 7),(R Z4272 u90 90),(R Z7461 u99 99),(R u7 Z308 7)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R Z5071 u84 84),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R Z2319 u61 61),(R Z5790 u107 107),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3412,(R (R Z6847 u28 28) u68 68),Z3412,Z3412⟩⟩,⟨⟨(R Z540 u76 76),(R Z4635 u117 117),(R (R Z7595 u28 28) u52 52),(R Z540 u76 76)⟩,⟨(R u63 Z1568 63),(R Z5218 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2596,Z6112,Z2596,Z2596⟩,⟨Z3616,Z6942,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4809 u12 12) u76 76) u117 117),Z7787,(R u71 Z742 71)⟩,⟨Z1823,(R Z5367 u90 90),Z1823,Z1823⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6444 u52 52),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3827,(R Z7104 u111 111),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R Z7288 u52 52),(R u65 Z68 65)⟩,⟨Z1047,(R Z4968 u93 93),Z1047,Z1047⟩,⟨(R Z2078 u100 100),(R Z5592 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3197 126),(R Z6759 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4375 u93 93) u100 100),(R Z7494 u99 99),(R u71 Z331 71)⟩,⟨Z1355,(R (R Z5102 u84 84) u93 93),Z1355,Z1355⟩,⟨Z2406,(R Z5843 u117 117),Z2406,Z2406⟩,⟨Z3451,(R Z6874 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z629,(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z7624 u111 111),Z629⟩,⟨Z1642,(R Z5247 u100 100),Z1642,Z1642⟩,⟨(R Z2638 u52 52),Z6200,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3663,(R Z6980 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z799,(R (R Z4833 u12 12) u76 76),(R (R Z7815 u52 52) u111 111),Z799⟩,⟨Z1897,(R Z5424 u93 93),Z1897,Z1897⟩,⟨(R u56 (R u24 Z2888 24) 56),(R (R Z6560 u28 28) u111 111),(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,⟨Z3868,Z7158,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z164,(R Z4139 u84 84),(R Z7336 u99 99),Z164⟩,⟨Z1109,(R (R Z4998 u100 100) u117 117),Z1109,Z1109⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z5659 u100 100) u117 117),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3317,(R Z6787 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z387,Z4439,(R (R Z7528 u28 28) u111 111),Z387⟩,⟨Z1388,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1388,Z1388⟩,⟨(R Z2478 u64 64),(R Z5980 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩,⟨⟨Z667,(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z7737 u28 28),Z667⟩,⟨(R u1 Z1678 1),Z5285,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6268 u99 99),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3729,(R Z7024 u111 111),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4857 u12 12) u76 76),(R (R Z7846 u52 52) u111 111),(R u65 Z840 65)⟩,⟨Z1939,(R Z5452 u100 100),Z1939,Z1939⟩,⟨(R u121 Z2957 121),Z6656,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3903 u84 84),(R Z7185 u111 111),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3996 u12 12) u76 76) u93 93),Z7222,(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4899 u12 12) u76 76) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5515 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R Z6722 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z290,Z4226,(R Z7413 u28 28),Z290⟩,⟨(R u7 Z1149 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u106 Z2280 106),(R Z5720 u107 107),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3372,(R (R Z6816 u52 52) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4598 u107 107),(R Z7562 u52 52),(R (R Z462 u12 12) u42 42)⟩,⟨(R u126 Z1541 126),(R (R Z5196 u90 90) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),Z6048,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z6920,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z7759 u28 28),(R u7 Z710 7)⟩,⟨Z1770,(R Z5345 u90 90),Z1770,Z1770⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6384,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3783,(R Z7072 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4026 u12 12) u76 76),(R Z7269 u111 111),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z4933 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2035,(R (R Z5553 u93 93) u107 107),Z2035,Z2035⟩,⟨Z3115,(R Z6744 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z314 7),(R Z4285 u90 90),(R Z7469 u99 99),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R (R Z5077 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5796 u107 107),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3422,(R (R Z6856 u68 68) u99 99),Z3422,Z3422⟩⟩,⟨⟨(R Z545 u107 107),(R Z4659 u117 117),(R Z7603 u52 52),(R Z545 u107 107)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5227 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2605,Z6136,Z2605,Z2605⟩,⟨Z3632,Z6955,Z3632,Z3632⟩⟩,⟨⟨Z758,(R (R (R (R Z4817 u12 12) u76 76) u93 93) u107 107),(R (R Z7794 u52 52) u111 111),Z758⟩,⟨Z1831,(R (R Z5383 u90 90) u107 107),Z1831,Z1831⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6468 u99 99),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3833,(R (R Z7130 u28 28) u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4107 u117 117),Z7299,(R Z87 u68 68)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z4975 u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5602,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3208 126),(R Z6764 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4391 u93 93),(R Z7502 u28 28),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R (R Z5108 u84 84) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2417 63),Z5902,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3470,(R (R Z6878 u68 68) u111 111),Z3470,Z3470⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4746 u12 12) u76 76),(R (R Z7630 u52 52) u111 111),(R Z649 u93 93)⟩,⟨(R Z1654 u88 88),(R (R Z5254 u100 100) u117 117),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2646,Z6216,Z2646,Z2646⟩,⟨Z3670,(R Z6995 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R Z7823 u99 99),(R Z807 u76 76)⟩,⟨(R Z1921 u117 117),(R Z5431 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2935 57),Z6584,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3876,(R Z7164 u111 111),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4154 u84 84) u107 107),(R Z7354 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z5005,Z1121,Z1121⟩,⟨Z2194,(R (R Z5674 u100 100) u107 107),Z2194,Z2194⟩,⟨Z3321,(R (R Z6791 u52 52) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4477 u100 100) u107 107),Z7535,(R u1 Z398 1)⟩,⟨Z1392,(R Z5142 u84 84),Z1392,Z1392⟩,⟨Z2498,(R Z6000 u68 68),Z2498,Z2498⟩,⟨Z3524,Z6897,Z3524,Z3524⟩⟩,⟨⟨Z680,(R (R (R Z4768 u12 12) u76 76) u90 90),(R (R Z7741 u28 28) u99 99),Z680⟩,⟨(R u65 Z1704 65),Z5292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2722,(R Z6288 u52 52),Z2722,Z2722⟩,⟨Z3737,Z7037,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1949,Z5458,Z1949,Z1949⟩,⟨(R u121 Z2961 121),(R Z6680 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7192 u28 28),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7199 u111 111),(R u1 Z6 1)⟩,⟨Z859,(R (R Z4878 u12 12) u76 76),Z859,Z859⟩,⟨Z1956,Z5481,Z1956,Z1956⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6705 u111 111),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4182 u84 84),(R Z7367 u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z5022 u107 107),Z1127,Z1127⟩,⟨Z2206,(R Z5681 u100 100),Z2206,Z2206⟩,⟨Z3331,(R (R Z6799 u68 68) u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z415 65),Z4521,(R Z7547 u99 99),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5165 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6013 u68 68),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3548,Z6904,Z3548,Z3548⟩⟩,⟨⟨Z689,(R (R Z4777 u12 12) u76 76),(R (R Z7746 u28 28) u52 52),Z689⟩,⟨(R Z1734 u42 42),(R (R Z5315 u90 90) u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2740 u61 61),Z6316,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3757,(R Z7046 u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4003 u12 12) u76 76) u100 100),(R Z7249 u28 28),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4909 u84 84) u100 100),Z917,Z917⟩,⟨(R u7 Z1992 7),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z6727 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z295,(R Z4256 u90 90),(R Z7444 u28 28),Z295⟩,⟨(R u24 Z1193 24),(R Z5062 u84 84),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2304,(R Z5728 u117 117),Z2304,Z2304⟩,⟨Z3380,(R (R Z6840 u28 28) u68 68),Z3380,Z3380⟩⟩,⟨⟨Z509,(R Z4614 u107 107),(R Z7588 u28 28),Z509⟩,⟨Z1554,(R Z5203 u90 90),Z1554,Z1554⟩,⟨(R Z2582 u52 52),(R Z6076 u99 99),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3596,Z6926,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z7765 u28 28),(R u7 Z720 7)⟩,⟨Z1788,(R (R Z5355 u90 90) u100 100),Z1788,Z1788⟩,⟨(R u126 Z2816 126),(R Z6412 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3803,(R Z7088 u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R Z7275 u99 99) u111 111),(R u1 Z41 1)⟩,⟨(R u24 Z976 24),(R Z4945 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u56 Z2047 56),(R Z5564 u93 93),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3120 u122 122),(R Z6750 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4307 u90 90),Z7479,(R u71 Z319 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5088 u84 84) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2356 62),Z5821,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3430,(R (R Z6861 u52 52) u68 68),Z3430,Z3430⟩⟩,⟨⟨Z615,(R Z4716 u117 117),(R Z7612 u99 99),Z615⟩,⟨Z1606,(R Z5238 u107 107),Z1606,Z1606⟩,⟨(R Z2612 u122 122),Z6168,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3645,Z6967,Z3645,Z3645⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4824 u12 12) u76 76) u93 93),(R (R Z7801 u52 52) u99 99),(R Z780 u12 12)⟩,⟨(R Z1844 u52 52),(R Z5398 u90 90),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6492,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3859,Z7147,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4123 u84 84),(R Z7318 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z4987 u117 117),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5630,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u63 Z3231 63),(R (R Z6776 u68 68) u111 111),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4408 u93 93) u117 117),(R Z7510 u52 52),(R u7 Z341 7)⟩,⟨Z1374,(R Z5119 u84 84),Z1374,Z1374⟩,⟨Z2456,(R Z5956 u68 68),Z2456,Z2456⟩,⟨Z3495,Z6885,Z3495,Z3495⟩⟩,⟨⟨Z654,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R (R Z7649 u28 28) u111 111),Z654⟩,⟨Z1659,Z5263,Z1659,Z1659⟩,⟨Z2661,Z6240,Z2661,Z2661⟩,⟨Z3689,Z7003,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R (R (R Z7830 u52 52) u99 99) u111 111),(R u1 Z814 1)⟩,⟨Z1926,Z5441,Z1926,Z1926⟩,⟨(R u57 Z2945 57),(R Z6620 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3881,Z7174,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z3986 u12 12) u76 76) u90 90),Z7210,(R u1 Z13 1)⟩,⟨Z877,(R (R Z4884 u12 12) u76 76),Z877,Z877⟩,⟨Z1966,Z5489,Z1966,Z1966⟩,⟨(R u57 Z3020 57),(R Z6714 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z267,Z4203,(R Z7378 u99 99),Z267⟩,⟨(R u24 (R u7 Z1137 7) 24),Z5030,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2242,(R Z5687 u100 100),Z2242,Z2242⟩,⟨Z3341,(R (R Z6804 u52 52) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R Z4539 u117 117),(R Z7551 u99 99),(R u65 Z424 65)⟩,⟨Z1458,(R Z5172 u84 84),Z1458,Z1458⟩,⟨(R u57 Z2509 57),(R (R Z6024 u52 52) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z6910 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4782 u12 12) u76 76),(R (R Z7750 u28 28) u99 99),(R Z700 u110 110)⟩,⟨(R u106 Z1755 106),(R Z5320 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2772,(R Z6340 u111 111),Z2772,Z2772⟩,⟨Z3762,(R Z7051 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R Z7254 u28 28) u111 111),(R u65 Z29 65)⟩,⟨Z938,(R Z4916 u84 84),Z938,Z938⟩,⟨(R u7 Z1997 7),(R Z5534 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6732 u68 68),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4264 u90 90),(R Z7449 u28 28),(R u7 Z302 7)⟩,⟨(R u24 Z1199 24),(R Z5067 u84 84),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2313,Z5736,Z2313,Z2313⟩,⟨Z3386,(R (R Z6844 u28 28) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R Z518 u12 12),Z4625,(R Z7592 u28 28),(R Z518 u12 12)⟩,⟨Z1564,Z5214,Z1564,Z1564⟩,⟨Z2589,Z6100,Z2589,Z2589⟩,⟨Z3611,(R Z6936 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4805 u12 12) u76 76),(R Z7778 u99 99),(R u71 Z733 71)⟩,⟨Z1819,(R (R Z5364 u90 90) u107 107),Z1819,Z1819⟩,⟨(R u56 Z2826 56),Z6428,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3809,(R Z7100 u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4059 u90 90),(R Z7284 u111 111),(R u1 Z45 1)⟩,⟨Z1032,Z4959,Z1032,Z1032⟩,⟨Z2058,(R (R Z5577 u93 93) u117 117),Z2058,Z2058⟩,⟨(R u62 Z3191 62),(R Z6756 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4344,(R Z7484 u52 52),(R u71 Z326 71)⟩,⟨(R Z1312 u28 28),(R Z5094 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2368 62),(R Z5833 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3446,(R (R (R Z6866 u68 68) u99 99) u111 111),Z3446,Z3446⟩⟩,⟨⟨Z623,(R (R (R Z4737 u12 12) u76 76) u93 93),(R (R Z7616 u52 52) u99 99),Z623⟩,⟨Z1635,Z5242,Z1635,Z1635⟩,⟨Z2633,Z6184,Z2633,Z2633⟩,⟨Z3656,(R Z6975 u99 99),Z3656,Z3656⟩⟩,⟨⟨Z788,(R (R Z4830 u12 12) u76 76),(R Z7810 u52 52),Z788⟩,⟨Z1893,(R Z5420 u93 93),Z1893,Z1893⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6549 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3863,(R Z7154 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z160,(R Z4129 u84 84),(R Z7329 u111 111),Z160⟩,⟨(R Z1101 u30 30),(R Z4995 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u106 Z2166 106),(R Z5655 u100 100),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 Z3302 126),(R (R Z6783 u28 28) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4434 u107 107),(R Z7525 u28 28),(R u71 Z362 71)⟩,⟨Z1379,(R (R Z5123 u84 84) u117 117),Z1379,Z1379⟩,⟨Z2472,(R Z5968 u68 68),Z2472,Z2472⟩,⟨Z3503,Z6889,Z3503,Z3503⟩⟩,⟨⟨Z661,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R (R Z7734 u28 28) u99 99),Z661⟩,⟨(R u1 Z1674 1),(R Z5280 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2665 u99 99),(R Z6256 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3716,(R Z7018 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4852 u12 12) u76 76),(R Z7838 u52 52),(R u1 Z827 1)⟩,⟨Z1935,(R Z5447 u100 100),Z1935,Z1935⟩,⟨(R u121 Z2954 121),(R (R Z6644 u99 99) u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3885,Z7180,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3993 u12 12) u76 76) u93 93),(R Z7217 u28 28),(R u1 Z17 1)⟩,⟨Z897,(R (R (R Z4890 u12 12) u76 76) u117 117),Z897,Z897⟩,⟨(R Z1975 u110 110),(R Z5510 u93 93),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6718 u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z271,(R Z4220 u107 107),(R Z7393 u52 52),Z271⟩,⟨(R u7 Z1145 7),(R Z5038 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2259,(R (R Z5703 u100 100) u117 117),Z2259,Z2259⟩,⟨Z3355,(R Z6813 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R Z4594 u107 107),(R Z7558 u111 111),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5193 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2525 57),Z6036,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3574,(R Z6914 u111 111),Z3574,Z3574⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z7754 u28 28),(R Z704 u110 110)⟩,⟨(R Z1761 u100 100),(R Z5341 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 Z2781 62),(R Z6364 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3778,(R Z7061 u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4019 u12 12) u76 76),(R Z7265 u99 99),(R u65 Z33 65)⟩,⟨Z958,Z4929,Z958,Z958⟩,⟨(R (R Z2024 u99 99) u111 111),(R (R Z5538 u93 93) u117 117),(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨Z3106,(R Z6740 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4278 u90 90) u107 107),Z7464,(R u7 Z309 7)⟩,⟨(R u24 Z1203 24),(R (R Z5073 u84 84) u90 90),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2320 u61 61),(R Z5791 u107 107),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3413,(R Z6852 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4636 u117 117),(R Z7596 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 Z1569 63),(R Z5222 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2598,Z6116,Z2598,Z2598⟩,⟨Z3618,(R Z6949 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4813 u12 12) u76 76) u93 93),(R Z7789 u52 52),(R u71 Z745 71)⟩,⟨Z1825,(R Z5368 u90 90),Z1825,Z1825⟩,⟨(R u56 Z2831 56),Z6448,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3828,(R Z7105 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R (R Z7290 u52 52) u111 111),(R u65 Z69 65)⟩,⟨Z1049,(R Z4971 u93 93),Z1049,Z1049⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5596 u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3199 126),(R Z6760 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4379 u93 93),Z7496,(R (R u71 Z333 71) u87 87)⟩,⟨Z1358,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1358,Z1358⟩,⟨(R u63 Z2407 63),(R Z5858 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3455,(R (R Z6875 u68 68) u111 111),Z3455,Z3455⟩⟩,⟨⟨Z632,(R (R Z4743 u12 12) u76 76),(R Z7625 u52 52),Z632⟩,⟨Z1644,(R (R Z5249 u100 100) u107 107),Z1644,Z1644⟩,⟨Z2640,Z6204,Z2640,Z2640⟩,⟨Z3665,(R Z6992 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z800,(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z7818 u99 99),Z800⟩,⟨Z1902,(R Z5425 u93 93),Z1902,Z1902⟩,⟨(R u56 (R u24 Z2894 24) 56),(R Z6568 u28 28),(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩,⟨Z3873,(R Z7160 u111 111),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4145 u84 84),Z7337,(R Z166 u12 12)⟩,⟨Z1110,(R Z5000 u100 100),Z1110,Z1110⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5661 u100 100),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3318,(R Z6788 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),Z4443,(R (R Z7529 u28 28) u52 52),(R u1 Z389 1)⟩,⟨Z1389,(R (R Z5136 u84 84) u100 100),Z1389,Z1389⟩,⟨(R Z2479 u64 64),(R Z5984 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3519,(R Z6894 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z7738 u28 28) u111 111),(R Z676 u30 30)⟩,⟨(R u65 Z1692 65),Z5286,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6272,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3732,Z7026,Z3732,Z3732⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R Z7849 u52 52) u111 111),(R u65 Z843 65)⟩,⟨Z1945,(R Z5455 u107 107),Z1945,Z1945⟩,⟨(R u121 Z2958 121),(R Z6664 u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3907,(R Z7186 u52 52),Z3907,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3998 u12 12) u76 76),Z7223,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R Z4904 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5516 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),(R Z6723 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z291,Z4228,Z7415,Z291⟩,⟨(R u24 Z1183 24),(R Z5058 u84 84),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z5721 u107 107) u117 117),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3373,(R Z6821 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u106 Z473 106),(R Z4599 u107 107),Z7563,(R u106 Z473 106)⟩,⟨(R u126 Z1542 126),(R Z5197 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),Z6052,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R Z6922 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4793 u12 12) u76 76) u90 90),(R (R Z7760 u28 28) u111 111),(R u7 Z713 7)⟩,⟨Z1771,(R Z5346 u90 90),Z1771,Z1771⟩,⟨(R u62 Z2789 62),(R Z6392 u111 111),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3786,Z7074,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4028 u12 12) u76 76),(R Z7270 u52 52),(R u1 Z37 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z4939 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u56 Z2036 56),(R Z5559 u93 93),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3116,(R (R Z6745 u68 68) u111 111),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z315 7),(R Z4287 u90 90),(R Z7470 u99 99),(R u7 Z315 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z5798 u107 107) u117 117),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3424,(R Z6857 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4660 u117 117),(R Z7605 u99 99),Z599⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5228 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2607 u122 122),(R Z6144 u99 99),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3633,(R Z6957 u52 52),Z3633,Z3633⟩⟩,⟨⟨Z762,(R (R (R Z4818 u12 12) u76 76) u93 93),(R Z7796 u52 52),Z762⟩,⟨Z1833,(R Z5390 u90 90),Z1833,Z1833⟩,⟨(R u63 Z2836 63),Z6472,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3835,(R Z7132 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z88,(R Z4108 u117 117),(R Z7300 u99 99),Z88⟩,⟨Z1076,(R Z4979 u100 100),Z1076,Z1076⟩,⟨Z2083,Z5603,Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6766 u68 68),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4392 u93 93),Z7503,(R u24 (R u7 Z337 7) 24)⟩,⟨Z1368,(R (R Z5110 u84 84) u93 93),Z1368,Z1368⟩,⟨(R u63 Z2418 63),Z5918,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3471,(R (R Z6879 u52 52) u68 68),Z3471,Z3471⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7632 u52 52),(R Z650 u93 93)⟩,⟨Z1655,(R Z5259 u107 107),Z1655,Z1655⟩,⟨Z2648,(R Z6224 u111 111),Z2648,Z2648⟩,⟨Z3671,(R Z6996 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z808,(R (R (R Z4841 u12 12) u76 76) u100 100),(R (R Z7824 u99 99) u111 111),Z808⟩,⟨(R Z1922 u117 117),(R Z5434 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2936 57),(R Z6589 u111 111),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3877,(R Z7165 u52 52),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4160 u84 84),(R (R Z7355 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u88 88),Z5006,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2196,(R (R Z5675 u100 100) u107 107),Z2196,Z2196⟩,⟨Z3322,(R Z6793 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4478 u100 100) u107 107),(R Z7539 u99 99),(R u1 Z401 1)⟩,⟨Z1393,(R Z5143 u84 84),Z1393,Z1393⟩,⟨Z2499,(R (R Z6004 u68 68) u99 99),Z2499,Z2499⟩,⟨Z3531,(R Z6898 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z681,(R (R Z4771 u12 12) u76 76),(R Z7742 u28 28),Z681⟩,⟨Z1712,Z5293,Z1712,Z1712⟩,⟨Z2729,Z6292,Z2729,Z2729⟩,⟨Z3738,Z7038,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1950,(R Z5460 u117 117),Z1950,Z1950⟩,⟨(R u121 Z2962 121),(R Z6684 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z3976 u12 12) u76 76),Z7194,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3982 u12 12) u76 76),(R Z7200 u52 52),(R u1 Z7 1)⟩,⟨Z864,(R (R (R Z4879 u12 12) u76 76) u117 117),Z864,Z864⟩,⟨Z1957,Z5482,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6708 u111 111),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4191 u90 90),(R Z7370 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u88 88),(R Z5023 u107 107),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2207,(R Z5682 u100 100),Z2207,Z2207⟩,⟨Z3335,(R Z6801 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z418 65),Z4524,(R Z7548 u99 99),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5166 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6016 u68 68),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3550,Z6905,Z3550,Z3550⟩⟩,⟨⟨Z690,(R (R Z4778 u12 12) u76 76),(R Z7747 u28 28),Z690⟩,⟨(R u106 Z1743 106),(R Z5316 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2741 u61 61),(R Z6324 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3758,Z7048,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R Z7250 u28 28) u99 99),(R u65 Z26 65)⟩,⟨Z922,(R Z4910 u84 84),Z922,Z922⟩,⟨(R u7 Z1993 7),(R (R Z5526 u93 93) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6728 u68 68) u111 111),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4259 u90 90) u93 93),(R Z7445 u28 28),Z296⟩,⟨(R u24 Z1194 24),(R (R Z5064 u84 84) u107 107),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2306,Z5730,Z2306,Z2306⟩,⟨Z3382,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z512,Z4621,(R Z7589 u28 28),Z512⟩,⟨(R u63 Z1557 63),(R (R Z5204 u90 90) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2584 u52 52),Z6080,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3608,(R Z6929 u111 111),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4800 u12 12) u76 76),(R (R Z7767 u28 28) u111 111),(R u7 Z722 7)⟩,⟨Z1789,(R (R Z5356 u90 90) u100 100),Z1789,Z1789⟩,⟨(R u126 Z2818 126),Z6416,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3805,Z7090,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4041 u12 12) u76 76),(R (R Z7276 u52 52) u99 99),(R u1 Z42 1)⟩,⟨(R u24 Z982 24),(R Z4946 u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2048,(R Z5566 u93 93),Z2048,Z2048⟩,⟨(R Z3121 u122 122),(R Z6751 u68 68),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4316 u93 93),(R Z7480 u111 111),(R u71 Z320 71)⟩,⟨Z1296,(R Z5089 u84 84),Z1296,Z1296⟩,⟨(R u62 Z2358 62),(R Z5824 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,(R (R Z6863 u68 68) u99 99),Z3441,Z3441⟩⟩,⟨⟨Z618,(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z7613 u99 99),Z618⟩,⟨(R u24 Z1614 24),Z5239,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2613,Z6172,Z2613,Z2613⟩,⟨Z3647,(R Z6968 u111 111),Z3647,Z3647⟩⟩,⟨⟨Z782,(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z7806 u52 52),Z782⟩,⟨Z1871,(R Z5401 u90 90),Z1871,Z1871⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6536 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3860,(R Z7149 u111 111),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4125 u84 84) u90 90),(R Z7322 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1083,(R Z4991 u100 100),Z1083,Z1083⟩,⟨(R u121 Z2126 121),Z5632,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6777 u52 52) u68 68),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4415 u93 93),(R Z7522 u28 28),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1375,(R Z5120 u84 84),Z1375,Z1375⟩,⟨Z2459,(R Z5960 u68 68),Z2459,Z2459⟩,⟨Z3498,Z6886,Z3498,Z3498⟩⟩,⟨⟨Z656,(R (R (R Z4755 u12 12) u76 76) u84 84),(R (R Z7650 u28 28) u52 52),Z656⟩,⟨(R u1 Z1663 1),(R Z5264 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u99 99),Z6244,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3690,(R Z7009 u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z7834 u111 111),(R u1 Z817 1)⟩,⟨Z1928,(R Z5443 u100 100),Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z6628,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3882,Z7175,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7211,(R u1 Z14 1)⟩,⟨Z879,(R (R (R Z4885 u12 12) u76 76) u117 117),Z879,Z879⟩,⟨Z1969,(R Z5490 u117 117),Z1969,Z1969⟩,⟨(R u57 Z3021 57),(R Z6715 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z268,Z4204,(R (R Z7381 u52 52) u99 99),Z268⟩,⟨(R u24 (R u7 Z1139 7) 24),Z5031,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2247,(R (R Z5689 u100 100) u117 117),Z2247,Z2247⟩,⟨Z3351,(R (R Z6808 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R Z4540 u117 117),Z7553,(R u65 Z427 65)⟩,⟨Z1461,(R Z5173 u84 84),Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z6028 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,Z6911,Z3568,Z3568⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R (R (R Z7751 u28 28) u99 99) u111 111),(R Z701 u110 110)⟩,⟨(R u106 Z1756 106),(R Z5321 u90 90),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6348,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3763,Z7055,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R Z7255 u28 28) u52 52),(R u65 Z30 65)⟩,⟨Z940,(R (R Z4917 u84 84) u117 117),Z940,Z940⟩,⟨(R u71 Z2007 71),(R Z5535 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3102,(R Z6733 u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4267 u90 90) u100 100),(R (R Z7450 u28 28) u111 111),(R u7 Z304 7)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R Z5068 u84 84),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R Z2316 u61 61),(R Z5739 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3388,(R (R (R Z6845 u28 28) u68 68) u111 111),Z3388,Z3388⟩⟩,⟨⟨Z519,Z4627,(R Z7593 u28 28),Z519⟩,⟨Z1565,Z5215,Z1565,Z1565⟩,⟨Z2590,Z6104,Z2590,Z2590⟩,⟨Z3613,Z6938,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4806 u12 12) u76 76),(R (R Z7779 u99 99) u111 111),(R u71 Z736 71)⟩,⟨Z1820,(R Z5365 u90 90),Z1820,Z1820⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6432,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3823,Z7102,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R Z7285 u52 52),(R u65 Z66 65)⟩,⟨Z1044,Z4960,Z1044,Z1044⟩,⟨Z2071,(R Z5587 u100 100),Z2071,Z2071⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z6757 u68 68) u99 99),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4356 u117 117),(R (R Z7486 u52 52) u111 111),(R u71 Z327 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5095 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2402,Z5838,Z2402,Z2402⟩,⟨Z3447,(R (R (R Z6867 u52 52) u68 68) u99 99),Z3447,Z3447⟩⟩,⟨⟨Z625,(R (R Z4738 u12 12) u76 76),(R Z7620 u111 111),Z625⟩,⟨Z1638,(R Z5243 u117 117),Z1638,Z1638⟩,⟨(R Z2634 u52 52),Z6188,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3658,Z6976,Z3658,Z3658⟩⟩,⟨⟨Z794,(R (R Z4831 u12 12) u76 76),(R Z7812 u111 111),Z794⟩,⟨Z1894,(R (R Z5422 u93 93) u107 107),Z1894,Z1894⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6552 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3864,(R (R Z7155 u99 99) u111 111),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4131 u84 84),(R Z7333 u28 28),(R Z162 u12 12)⟩,⟨Z1107,(R Z4996 u100 100),Z1107,Z1107⟩,⟨(R u106 Z2171 106),(R Z5656 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3303 126),(R Z6785 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4435 u107 107),(R Z7526 u28 28),(R u71 Z364 71)⟩,⟨Z1381,(R Z5125 u84 84),Z1381,Z1381⟩,⟨(R Z2475 u64 64),(R Z5972 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3505,(R Z6891 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z663,(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z7735 u28 28),Z663⟩,⟨(R u1 Z1675 1),(R (R Z5281 u107 107) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2694,Z6260,Z2694,Z2694⟩,⟨Z3725,(R (R Z7019 u99 99) u111 111),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4853 u12 12) u76 76),(R Z7843 u111 111),(R u1 Z828 1)⟩,⟨Z1936,(R Z5448 u100 100),Z1936,Z1936⟩,⟨(R u121 Z2955 121),(R (R Z6648 u52 52) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3886,(R Z7181 u99 99),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3994 u12 12) u76 76) u93 93),Z7219,(R u1 Z18 1)⟩,⟨Z909,(R (R Z4892 u12 12) u76 76),Z909,Z909⟩,⟨(R Z1976 u110 110),(R (R Z5512 u93 93) u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6719 u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z287,Z4221,Z7407,Z287⟩,⟨(R u7 Z1146 7),(R Z5043 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5717 u107 107),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3357,(R Z6814 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z436,(R Z4595 u107 107),(R Z7559 u52 52),Z436⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5194 u90 90) u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6040,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z6918,Z3575,Z3575⟩⟩,⟨⟨Z705,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R Z7755 u28 28),Z705⟩,⟨Z1767,(R (R Z5343 u90 90) u107 107),Z1767,Z1767⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6368,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3780,(R Z7065 u111 111),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4020 u12 12) u76 76),Z7267,(R u65 Z34 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4930,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2030,(R (R Z5551 u93 93) u107 107),Z2030,Z2030⟩,⟨Z3107,(R (R Z6741 u68 68) u99 99),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4279 u90 90) u107 107),(R Z7465 u111 111),(R u7 Z310 7)⟩,⟨Z1235,(R (R Z5075 u84 84) u90 90),Z1235,Z1235⟩,⟨(R Z2321 u61 61),(R (R Z5792 u107 107) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3415,(R (R Z6853 u68 68) u111 111),Z3415,Z3415⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4643,(R Z7598 u99 99),(R (R Z543 u76 76) u107 107)⟩,⟨Z1574,(R (R Z5223 u93 93) u100 100),Z1574,Z1574⟩,⟨Z2599,Z6120,Z2599,Z2599⟩,⟨Z3619,Z6950,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R Z7791 u111 111),(R u71 Z748 71)⟩,⟨Z1827,(R (R Z5369 u90 90) u117 117),Z1827,Z1827⟩,⟨(R u56 Z2832 56),(R Z6456 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3829,(R Z7128 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,Z7294,(R u65 Z70 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z4972 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2080 u120 120),(R Z5599 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3201 126),(R (R Z6761 u68 68) u111 111),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z334,(R (R Z4387 u93 93) u107 107),Z7497,Z334⟩,⟨Z1361,(R (R Z5104 u84 84) u93 93),Z1361,Z1361⟩,⟨Z2408,(R Z5874 u68 68),Z2408,Z2408⟩,⟨Z3458,(R (R Z6876 u52 52) u68 68),Z3458,Z3458⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4744 u12 12) u76 76),(R Z7627 u111 111),(R Z646 u93 93)⟩,⟨Z1651,(R Z5252 u100 100),Z1651,Z1651⟩,⟨Z2643,(R Z6208 u99 99),Z2643,Z2643⟩,⟨Z3666,(R Z6993 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4836 u12 12) u76 76),(R (R Z7820 u99 99) u111 111),(R Z805 u76 76)⟩,⟨Z1919,(R Z5426 u93 93),Z1919,Z1919⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6576 u99 99),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3874,(R Z7161 u52 52),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z194,(R Z4146 u84 84),Z7338,Z194⟩,⟨Z1112,(R Z5003 u107 107),Z1112,Z1112⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5672 u100 100) u107 107),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3319,(R Z6789 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z4455 u117 117),(R Z7530 u28 28),(R u1 Z392 1)⟩,⟨Z1390,(R Z5140 u84 84),Z1390,Z1390⟩,⟨(R Z2480 u64 64),(R (R Z5992 u28 28) u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3521,Z6895,Z3521,Z3521⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R (R Z7739 u28 28) u52 52),(R Z677 u30 30)⟩,⟨(R u65 Z1694 65),(R Z5288 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6276,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3733,Z7027,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1947,Z5456,Z1947,Z1947⟩,⟨(R u121 Z2959 121),Z6672,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z3939 u107 107),Z7188,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3999 u12 12) u76 76),(R Z7224 u111 111),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R (R Z6724 u68 68) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z292,Z4236,(R Z7416 u99 99),Z292⟩,⟨(R u24 Z1187 24),(R (R Z5059 u84 84) u93 93),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2295,Z5725,Z2295,Z2295⟩,⟨Z3375,(R (R Z6822 u68 68) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u106 Z484 106),(R Z4603 u107 107),(R (R Z7564 u52 52) u111 111),(R u106 Z484 106)⟩,⟨(R u126 Z1546 126),(R (R Z5199 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),Z6056,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z6923,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4794 u12 12) u76 76) u90 90),(R (R Z7761 u28 28) u52 52),(R u7 Z714 7)⟩,⟨Z1773,(R Z5347 u90 90),Z1773,Z1773⟩,⟨(R u62 Z2790 62),Z6400,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3787,(R Z7075 u99 99),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4030 u12 12) u76 76),(R Z7272 u99 99),(R u1 Z38 1)⟩,⟨(R Z969 u87 87),(R (R Z4940 u90 90) u100 100),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2041,(R Z5560 u93 93),Z2041,Z2041⟩,⟨Z3117,(R (R Z6746 u52 52) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z316 7),(R Z4288 u90 90),(R (R Z7472 u52 52) u99 99),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R (R Z5080 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5805 u107 107),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3425,(R Z6858 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z605,Z4666,Z7607,Z605⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5229 u93 93),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2608 u122 122),Z6148,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3635,(R Z6961 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z773,(R (R (R Z4819 u12 12) u76 76) u93 93),(R Z7798 u99 99),Z773⟩,⟨Z1836,(R Z5391 u90 90),Z1836,Z1836⟩,⟨Z2838,Z6476,Z2838,Z2838⟩,⟨Z3839,(R (R Z7135 u28 28) u52 52),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,Z7308,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u24 Z1077 24),(R Z4982 u107 107),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u57 Z2095 57),(R Z5604 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z3228 63),(R (R Z6769 u28 28) u68 68),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4396 u93 93),(R Z7505 u99 99),(R u7 Z338 7)⟩,⟨Z1369,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1369,Z1369⟩,⟨(R u63 Z2420 63),(R Z5926 u99 99),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3472,(R (R (R Z6881 u52 52) u68 68) u111 111),Z3472,Z3472⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4749 u12 12) u76 76),(R Z7643 u28 28),(R Z651 u93 93)⟩,⟨(R Z1656 u88 88),Z5260,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2652,(R Z6228 u52 52),Z2652,Z2652⟩,⟨Z3672,(R (R Z6998 u28 28) u111 111),Z3672,Z3672⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4842 u12 12) u76 76) u100 100),(R (R Z7825 u52 52) u99 99),(R Z809 u76 76)⟩,⟨(R Z1923 u117 117),Z5435,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),(R Z6592 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3878,(R Z7167 u111 111),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4162 u84 84),(R Z7356 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u88 88),Z5007,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2198,(R (R (R Z5676 u100 100) u107 107) u117 117),Z2198,Z2198⟩,⟨Z3324,(R Z6794 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4479 u100 100) u107 107),Z7542,(R u1 Z402 1)⟩,⟨Z1427,(R (R Z5144 u84 84) u117 117),Z1427,Z1427⟩,⟨Z2500,(R Z6005 u68 68),Z2500,Z2500⟩,⟨Z3545,(R Z6899 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z683,(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z7743 u28 28),Z683⟩,⟨Z1715,(R Z5294 u117 117),Z1715,Z1715⟩,⟨Z2732,Z6296,Z2732,Z2732⟩,⟨Z3739,Z7039,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,(R Z5473 u107 107),Z1951,Z1951⟩,⟨(R u121 Z2963 121),Z6688,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z3977 u12 12) u76 76) u84 84),(R Z7195 u99 99),(R (R (R Z3977 u12 12) u76 76) u84 84),(R (R (R Z3977 u12 12) u76 76) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36461 ok36461)
