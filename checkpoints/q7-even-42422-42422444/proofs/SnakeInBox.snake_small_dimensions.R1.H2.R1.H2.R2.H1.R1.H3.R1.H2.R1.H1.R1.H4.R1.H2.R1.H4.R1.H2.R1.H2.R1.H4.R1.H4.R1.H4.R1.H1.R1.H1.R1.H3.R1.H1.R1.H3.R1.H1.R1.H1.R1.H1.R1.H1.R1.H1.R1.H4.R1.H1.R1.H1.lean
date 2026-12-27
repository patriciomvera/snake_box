import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36179 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353386246244) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 1008905279691817012) (lf 10671579287) (lf 10671579287)) (node (lf 1017928978064244931) (lf 1130491477332590612) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 58830516477995) (lf 1071933684510949388) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293082253) (lf 1008889886529028120) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148056197) (lf 131948912394294) (lf 12148056197) (lf 12148056197)) (node (lf 130305886871749) (lf 138001058660388) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859795) (lf 6272631663363885400096) (lf 1859795) (lf 1859795))) (node (node (lf 29139004497941) (lf 954848890023739420) (lf 29139004497941) (lf 29139004497941)) (node (lf 792728653582860428) (lf 125352379449408) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967054487) (lf 138004682096710) (lf 14967054487) (lf 14967054487)) (node (lf 3277077) (lf 855785095679164458) (lf 3277077) (lf 3277077))) (node (node (lf 119309428007061) (lf 8855392013067104190508) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557064724) (lf 8486529217773582450784) (lf 3557064724) (lf 3557064724)) (node (lf 53332622835744) (lf 855758701360300040) (lf 53332622835744) (lf 53332622835744)) (node (lf 1026906486007955484) (lf 8781532989073698357310) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1597603) (lf 702645112806801432) (lf 1597603) (lf 1597603)) (node (lf 53330676293649) (lf 981886979388424246) (lf 53330676293649) (lf 53330676293649)) (node (lf 1026932878448541828) (lf 137998642249748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960551) (lf 738671707447132180) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302673) (lf 8264916049926136627228) (lf 1302673) (lf 1302673)) (node (lf 1035923583015338118) (lf 918836586618650682) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 1130534359494672422) (lf 6375989319) (lf 6375989319)) (node (lf 8121139304) (lf 855771897110446112) (lf 8121139304) (lf 8121139304))) (node (node (lf 99516071190661) (lf 8855473069064303984668) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702699) (lf 981896877006602316) (lf 11879702699) (lf 11879702699)) (node (lf 8120967257) (lf 5682227753418909384712) (lf 8120967257) (lf 8120967257)) (node (lf 3178789) (lf 855785096081817648) (lf 3178789) (lf 3178789))) (node (node (lf 85232590957989897410068490) (lf 1035922480349102124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 531454995955236886) (lf 1080990361923174502) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 7181459523) (lf 74773770665992) (lf 7181459523) (lf 7181459523)) (node (lf 1026919677798285323) (lf 107759119417412) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 10000375941) (lf 83567179120664) (lf 10000375941) (lf 10000375941)) (node (lf 1335331) (lf 954875276826345526) (lf 1335331) (lf 1335331)) (node (lf 7047094341) (lf 1130534358420930582) (lf 7047094341) (lf 7047094341)) (node (lf 62129856716849) (lf 7010528442413815775254) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 85766202376220) (lf 3288473609) (lf 3288473609)) (node (lf 101166882259080) (lf 8855464078357723643962) (lf 101166882259080) (lf 101166882259080)) (node (lf 1728595) (lf 1130525564072607792) (lf 1728595) (lf 1728595)) (node (lf 7919747134) (lf 8781650066171335786528) (lf 7919747134) (lf 7919747134))) (node (node (lf 10256632915856673923090) (lf 94562295398444) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11215908654132681342992) (lf 981901274113589332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 50033282596890) (lf 675614716265152520) (lf 50033282596890) (lf 50033282596890)) (node (lf 3309873) (lf 909831590682116158) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 837768493851426868) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998078634) (lf 1130507969201946632) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1099008066820260036) (lf 828750301761896460) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 125351036977163) (lf 122052770775110) (lf 125351036977163) (lf 125351036977163)))) (node (node (node (lf 9731907717) (lf 8412634115505134338072) (lf 9731907717) (lf 9731907717)) (node (lf 1351717) (lf 1035947767908483126) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 1130500274231050272) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 7010483408616565243930) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 837755300651417628) (lf 1812127763) (lf 1812127763)) (node (lf 102266259726498) (lf 1035944469373550656) (lf 102266259726498) (lf 102266259726498)) (node (lf 48933972254741) (lf 138004682702958) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 1071946878650482724) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233353) (lf 1008900880973955116) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557187603) (lf 1080980466855444564) (lf 3557187603) (lf 3557187603)) (node (lf 12913153249393756454942) (lf 7010528434717234380808) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3285391) (lf 130854232637510) (lf 3285391) (lf 3285391))) (node (node (lf 87971467526284) (lf 918833287144243252) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015844126878) (lf 1130493675819008012) (lf 105015844126878) (lf 105015844126878)) (node (lf 130857387704486) (lf 972878683977744396) (lf 130857387704486) (lf 130857387704486)) (lf 116556286296075)))) (node (node (node (node (lf 286739) (lf 131950455947370) (lf 286739) (lf 286739)) (node (lf 14966579351) (lf 1026919678201331764) (lf 14966579351) (lf 14966579351)) (node (lf 6778626117) (lf 1103478675661520916) (lf 6778626117) (lf 6778626117)) (node (lf 58830449360938) (lf 7010456383720266088468) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 112710479093893) (lf 1026904285038542872) (lf 112710479093893) (lf 112710479093893)) (node (lf 125906229502117) (lf 981886979388473402) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713499443340) (lf 1130534359360454692) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007269) (lf 855785095008075808) (lf 2007269) (lf 2007269))) (node (node (lf 46732801187861) (lf 981870487788011548) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062946280693858444) (lf 131948912394304) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122060287918230) (lf 1130534361910591562) (lf 122060287918230) (lf 122060287918230)) (node (lf 3277079) (lf 855777393057972266) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007049) (lf 981879283881033772) (lf 119309428007049) (lf 119309428007049)) (node (lf 1098979476296319140) (lf 1035951066711900256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 141302345490593) (lf 882780299124572168) (lf 141302345490593) (lf 141302345490593)) (node (lf 85770967646236) (lf 999903577189695550) (lf 85770967646236) (lf 85770967646236)))) (node (node (node (lf 1409359877) (lf 8043555118842196099096) (lf 1409359877) (lf 1409359877)) (node (lf 87046201075363972919787536) (lf 102261695397942) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736546106338197510) (lf 1130493676490096662) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927727) (lf 101165002522644) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433735) (lf 8855211860285916020764) (lf 1433735) (lf 1433735)) (node (lf 12416589991) (lf 954865382698156090) (lf 12416589991) (lf 12416589991)) (node (lf 16040714443) (lf 1130507971483648042) (lf 16040714443) (lf 16040714443)) (node (lf 2056379) (lf 7969876233336327274528) (lf 2056379) (lf 2056379))) (node (node (lf 117108525670533) (lf 1080949680529866780) (lf 117108525670533) (lf 117108525670533)) (node (lf 11745452199) (lf 1008918474770874444) (lf 11745452199) (lf 11745452199)) (node (lf 15101272277) (lf 7453115184498247565320) (lf 15101272277) (lf 15101272277)) (node (lf 3211559) (lf 855780690921766960) (lf 3211559) (lf 3211559))) (node (node (lf 102814874558611) (lf 98960341909556) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 1130480481410842632) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 1071931485487693832) (lf 15369789603) (lf 15369789603)) (node (lf 98964099989511) (lf 107759119499332) (lf 98964099989511) (lf 98964099989511)))) (node (node (node (lf 13221666949) (lf 1080947480969265176) (lf 13221666949) (lf 13221666949)) (node (lf 3422904355) (lf 1035940071326974006) (lf 3422904355) (lf 3422904355)) (node (lf 7046995977) (lf 1130496975293464602) (lf 7046995977) (lf 7046995977)) (node (lf 62129386946608) (lf 101165136936982) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 5436219409) (lf 1026906483658768412) (lf 5436219409) (lf 5436219409)) (node (lf 58827831877675) (lf 1035930176930496570) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586579) (lf 134702926594110) (lf 6107586579) (lf 6107586579)) (node (lf 17248944352) (lf 855785095276511268) (lf 17248944352) (lf 17248944352))) (node (node (lf 10671562903) (lf 1026915279751790636) (lf 10671562903) (lf 10671562903)) (node (lf 11879702701) (lf 1008922871877861460) (lf 11879702701) (lf 11879702701)) (node (lf 1126021967331868874) (lf 693629114103578632) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227975) (lf 104465953521726) (lf 3227975) (lf 3227975))) (node (node (lf 17594132414484) (lf 954862082686713908) (lf 17594132414484) (lf 17594132414484)) (node (lf 9224227823600260169882) (lf 134699301863432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008066820014244) (lf 7453205258689818394636) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1026932871938015243) (lf 122052770775120) (lf 1026932871938015243) (lf 1026932871938015243)))) (node (node (node (lf 221195) (lf 8043735262827291246616) (lf 221195) (lf 221195)) (node (lf 55528894275589) (lf 1026943867054456886) (lf 55528894275589) (lf 55528894275589)) (node (lf 981897982156300482) (lf 137999447277600) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023669) (lf 7231889373497756303386) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 1026906483658850332) (lf 10134659219) (lf 10134659219)) (node (lf 24741897609229) (lf 1026940568519524416) (lf 24741897609229) (lf 24741897609229)) (node (lf 48384216432660) (lf 138001460625470) (lf 48384216432660) (lf 48384216432660)) (node (lf 3244301) (lf 101166210678822) (lf 3244301) (lf 3244301))) (node (node (lf 119307280507029) (lf 94566053576748) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840787) (lf 8855446081551400173658) (lf 3959840787) (lf 3959840787)) (node (lf 15101321423) (lf 792708305905909768) (lf 15101321423) (lf 15101321423)) (node (lf 3219847) (lf 122058139484240) (lf 3219847) (lf 3219847))) (node (node (lf 4228128799) (lf 8412670159695316156468) (lf 4228128799) (lf 4228128799)) (node (lf 4362584112) (lf 1103478675124649996) (lf 4362584112) (lf 4362584112)) (node (lf 62129454243941) (lf 855760900383555596) (lf 62129454243941) (lf 62129454243941)) (lf 119855828107354)))) (node (node (node (node (lf 1204357) (lf 131950456012912) (lf 1204357) (lf 1204357)) (node (lf 35736342749209) (lf 8855473082258443518004) (lf 35736342749209) (lf 35736342749209)) (node (lf 125907840311491) (lf 1103486372243030036) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 7010483405318030360596) (lf 15906676941) (lf 15906676941))) (node (node (lf 918820095555379332) (lf 1035911485232824344) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1368103) (lf 102261695447098) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1130507971215212582) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 101165807829024) (lf 991351) (lf 991351))) (node (node (lf 99516071190675) (lf 1008892085552283676) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 8412670172889455689804) (lf 4228259887) (lf 4228259887)) (node (lf 135254830104726) (lf 138004682096720) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244315) (lf 909820588183830570) (lf 3244315) (lf 3244315))) (node (node (lf 7969822190145161576584) (lf 1008900881645305900) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1098979476296204436) (lf 123153356243040) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1153045214564909216) (lf 74772159971336) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 954857684640038923) (lf 104460584615998) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 4630618117) (lf 8855211858086892765208) (lf 4630618117) (lf 4630618117)) (node (lf 88521223381137) (lf 116553870213174) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294601) (lf 134702523662358) (lf 4765294601) (lf 4765294601)) (node (lf 131957436235982) (lf 81369229738004) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695919) (lf 7822230220953321111580) (lf 1695919) (lf 1695919)) (node (lf 11879620745) (lf 8412697184591615311930) (lf 11879620745) (lf 11879620745)) (node (lf 6510223439) (lf 1130522265135022122) (lf 6510223439) (lf 6510223439)) (node (lf 2105581) (lf 999887084515278880) (lf 2105581) (lf 2105581))) (node (node (lf 7822122132367603810436) (lf 7822230229749414133804) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 8855473095452583051340) (lf 16040452263) (lf 16040452263)) (node (lf 123159866671256) (lf 5903624711100845686792) (lf 123159866671256) (lf 123159866671256)) (node (lf 3162411) (lf 8781560002974881234992) (lf 3162411) (lf 3162411))) (node (node (lf 120409073901723) (lf 1008905279020384308) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820293674) (lf 1130488177992351752) (lf 34088820293674) (lf 34088820293674)) (node (lf 57731139264549) (lf 666609716033650700) (lf 57731139264549) (lf 57731139264549)) (node (lf 126450682740747) (lf 1071964470836527172) (lf 126450682740747) (lf 126450682740747)))) (node (node (node (lf 188423) (lf 8855274908481676066840) (lf 188423) (lf 188423)) (node (lf 12013838499) (lf 981901273039798326) (lf 12013838499) (lf 12013838499)) (node (lf 7047159817) (lf 1130514567479771162) (lf 7047159817) (lf 7047159817)) (node (lf 1153054011731837104) (lf 882787995705966614) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805715081) (lf 85769960472604) (lf 10805715081) (lf 10805715081)) (node (lf 96218878664867) (lf 954875276826345536) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916691) (lf 16845832262) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 8781505953182282924068) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 94566053494828) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686381) (lf 1026937270387376212) (lf 16174686381) (lf 16174686381)) (node (lf 9224371956382669815962) (lf 720650712538939400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293515) (lf 107764488208452) (lf 3293515) (lf 3293515))) (node (node (lf 88521223397525) (lf 98963160563764) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 134699302060040) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731273252903) (lf 7231889365801174908940) (lf 57731273252903) (lf 57731273252903)) (lf 1008922873824018516))) (node (node (node (lf 24740152582149) (lf 954846691000483864) (lf 24740152582149) (lf 24740152582149)) (node (lf 12148056227) (lf 123153356161078) (lf 12148056227) (lf 12148056227)) (node (lf 119860593516738) (lf 134700912672800) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007219) (lf 792718203792261146) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 8265060165114212745244) (lf 10403111059) (lf 10403111059)) (node (lf 24741830492172) (lf 119854821228608) (lf 24741830492172) (lf 24741830492172)) (node (lf 119311307415701) (lf 134703328313412) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 91264834388006) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462601) (lf 8412634126500250615852) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824099) (lf 8855464095949909688410) (lf 12550824099) (lf 12550824099)) (node (lf 1008928926708908190) (lf 882806691161735176) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 918817895927611416) (lf 118759604682840) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 6375596059) (lf 954862085102796852) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1130507969470382092) (lf 1597507) (lf 1597507)) (node (lf 8121032807) (lf 909804095509413900) (lf 8121032807) (lf 8121032807)) (lf 1035951068658057312)))) (node (node (node (node (lf 1335431) (lf 7822122132363240767512) (lf 1335431) (lf 1335431)) (node (lf 53330676293661) (lf 1080962874669400116) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 137998642053140) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 7969714097152671875092) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 6641602571436743295004) (lf 139275) (lf 139275)) (node (lf 88859811120685952352403462) (lf 8043699252721969889338) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 1130522264866586662) (lf 7449747535) (lf 7449747535)) (node (lf 974903) (lf 1071957877122252832) (lf 974903) (lf 974903))) (node (node (lf 117110136283283) (lf 1026906484061798428) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 954875279242330188) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 1130534363252768862) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178785) (lf 8191264189316566958122) (lf 3178785) (lf 3178785))) (node (node (lf 50031738740763) (lf 1026915280154820652) (lf 50031738740763) (lf 50031738740763)) (node (lf 65425170161687) (lf 1035953266674679908) (lf 65425170161687) (lf 65425170161687)) (node (lf 6913040483) (lf 909801896888844296) (lf 6913040483) (lf 6913040483)) (node (lf 94567060668460) (lf 1071961172301643838) (lf 94567060668460) (lf 94567060668460)))) (node (node (node (lf 9463472261) (lf 8412526029114077249560) (lf 9463472261) (lf 9463472261)) (node (lf 1008894837821505688) (lf 126450682822710) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7047159879) (lf 1130514567211335702) (lf 7047159879) (lf 7047159879)) (node (lf 131407076245678) (lf 1071938082557460500) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731789) (lf 810733701947621404) (lf 2214731789) (lf 2214731789)) (node (lf 101166882275492) (lf 8412724206189379584058) (lf 101166882275492) (lf 101166882275492)) (node (lf 62128917192781) (lf 1130507971886301232) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986864191) (lf 87967910199328) (lf 7986864191) (lf 7986864191))) (node (node (lf 7822230220957885309060) (lf 8486313016404165951532) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416622125) (lf 1080976068808933452) (lf 35737416622125) (lf 35737416622125)) (node (lf 50033349713947) (lf 7969660047360073564168) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 8781623053369664536624) (lf 3309867) (lf 3309867))) (node (node (lf 981886983952629915) (lf 1080962874132054068) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911276715) (lf 1130496974085505032) (lf 105015911276715) (lf 105015911276715)) (node (lf 55531914428452) (lf 7231817308207136849932) (lf 55531914428452) (lf 55531914428452)) (node (lf 102261695397895) (lf 6979977286) (lf 102261695397895) (lf 102261695397895)))) (node (node (node (lf 1237127) (lf 1080947480969347096) (lf 1237127) (lf 1237127)) (node (lf 15235080355) (lf 116555346772022) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 1130534358689366042) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663525040) (lf 82470351978518) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1204243) (lf 8264979100320919928860) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 112157300195392) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14698569923) (lf 134704671424600) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 999889283538534436) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 837764095804915756) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466419) (lf 8855473099850629562452) (lf 1466419) (lf 1466419)) (node (lf 6510338127) (lf 738665112659066888) (lf 6510338127) (lf 6510338127)) (node (lf 3277151) (lf 12348686406) (lf 3277151) (lf 3277151))) (node (node (lf 720662262378037388) (lf 8043699249423435006004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341815) (lf 1130485979237498892) (lf 4228341815) (lf 4228341815)) (node (lf 131407143526567) (lf 7453277316283856453644) (lf 131407143526567) (lf 131407143526567)) (lf 1035944469373550603))) (node (node (node (lf 80999653353768227677749252) (lf 8855419023669752184856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229436579) (lf 125352379449398) (lf 125906229436579) (lf 125906229436579)) (node (lf 43985633099844) (lf 1130496975964553252) (lf 43985633099844) (lf 43985633099844)) (node (lf 2023603) (lf 972878684917268506) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 918820093944234012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95119232770189) (lf 123153356161088) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098995421161226388) (lf 16844980294) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326223) (lf 1071947978161913894) (lf 3326223) (lf 3326223))) (node (node (lf 101715631349909) (lf 8265096202707324796972) (lf 101715631349909) (lf 101715631349909)) (node (lf 29140480991253) (lf 1035947769116541018) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332689952801) (lf 999900281473581064) (lf 53332689952801) (lf 53332689952801)) (node (lf 83571944390680) (lf 882809985267433534) (lf 83571944390680) (lf 83571944390680))) (node (node (lf 10805829787) (lf 981883681927544884) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1130522263121756172) (lf 14161584323) (lf 14161584323)) (node (lf 8121098345) (lf 8191264172823892541452) (lf 8121098345) (lf 8121098345)) (lf 123153356161035))))) (node (node (node (node (node (lf 155653) (lf 125352379449355) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 8855446060660679245876) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1103472078591655956) (lf 1613893) (lf 1613893)) (node (lf 60480320979018) (lf 828744804740546580) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 112710479126669) (lf 8855446045267516456984) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369412773) (lf 8053932086) (lf 15369412773) (lf 15369412773)) (node (lf 112713566560397) (lf 1130507971080994852) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 828753601639006240) (lf 1859763) (lf 1859763))) (node (node (lf 46731190542357) (lf 8855392004271011168284) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062946280693907620) (lf 126450951569472) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16577667223) (lf 138002265931850) (lf 16577667223) (lf 16577667223)) (node (lf 3162391) (lf 101166478917674) (lf 3162391) (lf 3162391))) (node (node (lf 101715631349897) (lf 954857687056285740) (lf 101715631349897) (lf 101715631349897)) (node (lf 101716973740181) (lf 1026943867457142880) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332220182560) (lf 7969849198544423469064) (lf 53332220182560) (lf 53332220182560)) (node (lf 1026906483658555403) (lf 909831583300108350) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 873787397950718084) (lf 774702702415675416) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87045020344130017658339344) (lf 1008908577555300406) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026937276495052932) (lf 1103512760522489876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960527) (lf 7010528441314304147476) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433745) (lf 8412490002516081475612) (lf 1433745) (lf 1433745)) (node (lf 11879637157) (lf 8265096210403906191418) (lf 11879637157) (lf 11879637157)) (node (lf 7449731143) (lf 1103478677137915946) (lf 7449731143) (lf 7449731143)) (node (lf 8121139288) (lf 882793492593016864) (lf 8121139288) (lf 8121139288))) (node (node (lf 117108257235077) (lf 1035913684256079900) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702695) (lf 8486511192379956658252) (lf 11879702695) (lf 11879702695)) (node (lf 6510288921) (lf 5903588682303826657288) (lf 6510288921) (lf 6510288921)) (node (lf 3195173) (lf 101166881570864) (lf 3195173) (lf 3195173))) (node (node (lf 87421711769747) (lf 1080958476085968940) (lf 87421711769747) (lf 87421711769747)) (node (lf 531458844581478422) (lf 126451891126374) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 7181459491) (lf 1071931485487497224) (lf 7181459491) (lf 7181459491)) (node (lf 1035926877187244043) (lf 909834883848290372) (lf 1035926877187244043) (lf 1035926877187244043)))) (node (node (node (lf 11074117765) (lf 954846689523843096) (lf 11074117765) (lf 11074117765)) (node (lf 2617548835) (lf 981896874993221686) (lf 2617548835) (lf 2617548835)) (node (lf 5436383241) (lf 1130491477735243802) (lf 5436383241) (lf 5436383241)) (node (lf 62129454063665) (lf 855785094336987158) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957257) (lf 918820090991263772) (lf 5435957257) (lf 5435957257)) (node (lf 1400875) (lf 1026922977675739194) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 134701986414640) (lf 6107603027) (lf 6107603027)) (node (lf 7919616062) (lf 1071944679627227168) (lf 7919616062) (lf 7919616062))) (node (node (lf 10256632915856673923078) (lf 918828887084285996) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11216124826914795126800) (lf 981901275053113428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245066907) (lf 7969669054559328321544) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277119) (lf 104465953325118) (lf 3277119) (lf 3277119))) (node (node (lf 18143888236557) (lf 8855274923874838855732) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998078618) (lf 134699301781512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099008066820260004) (lf 7010483400919983849484) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 126450682822667) (lf 130849266532422) (lf 126450682822667) (lf 126450682822667)))) (node (node (node (lf 10268778629) (lf 8486421091800106762264) (lf 10268778629) (lf 10268778629)) (node (lf 29140078338083) (lf 119853881704502) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410416455883) (lf 134702523744288) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 7231844337501482516506) (lf 811059) (lf 811059))) (node (node (lf 5570224147) (lf 954848888547180572) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 116555346772032) (lf 1417261) (lf 1417261)) (node (lf 48384216547396) (lf 1130511271360757822) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293449) (lf 101166210400294) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929301) (lf 1026915279751872556) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959873587) (lf 8412724223781565628506) (lf 3959873587) (lf 3959873587)) (node (lf 15101321435) (lf 765686708141637640) (lf 15101321435) (lf 15101321435)) (node (lf 3309935) (lf 111063023091786) (lf 3309935) (lf 3309935))) (node (node (lf 1302559) (lf 918833288083767348) (lf 1302559) (lf 1302559)) (node (lf 12819218590) (lf 1130494775330652172) (lf 12819218590) (lf 12819218590)) (node (lf 135255434215590) (lf 101164465848332) (lf 135255434215590) (lf 135255434215590)) (lf 1035947770123173978)))) (node (node (node (node (lf 548899) (lf 131948912394251) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 8855464075059188760628) (lf 14966841503) (lf 14966841503)) (node (lf 6778691653) (lf 1130500273425743892) (lf 6778691653) (lf 6778691653)) (node (lf 16175177957) (lf 7231817312605183361044) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552835717) (lf 8855464059666025971736) (lf 112711552835717) (lf 112711552835717)) (node (lf 125905692565637) (lf 1008908577555349562) (lf 125905692565637) (lf 125905692565637)) (node (lf 129756131049612) (lf 1130496976098770982) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007253) (lf 882806692772347936) (lf 2007253) (lf 2007253))) (node (node (lf 46732801122309) (lf 981870488727535644) (lf 46732801122309) (lf 46732801122309)) (node (lf 1433647) (lf 8053932096) (lf 1433647) (lf 1433647)) (node (lf 1108007568621060246) (lf 138003608223824) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3293463) (lf 855777394668585002) (lf 3293463) (lf 3293463))) (node (node (lf 6789122479188201341064) (lf 981879284820557868) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098979476296319124) (lf 8855473106447699329120) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 141302345441441) (lf 7969876220142187741192) (lf 141302345441441) (lf 141302345441441)) (node (lf 85769960259595) (lf 104460584534078) (lf 85769960259595) (lf 85769960259595)))) (node (node (node (lf 2483101701) (lf 8264916047727113371672) (lf 2483101701) (lf 2483101701)) (node (lf 88521357631641) (lf 1080966172666970166) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436399685) (lf 1130494776001740822) (lf 5436399685) (lf 5436399685)) (node (lf 110620845065368920025317422) (lf 999900282278887444) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695879) (lf 774704905868115996) (lf 1695879) (lf 1695879)) (node (lf 11879637129) (lf 8855392020763685584954) (lf 11879637129) (lf 11879637129)) (node (lf 16040845519) (lf 138000118366250) (lf 16040845519) (lf 16040845519)) (node (lf 2105595) (lf 8191237162221244547104) (lf 2105595) (lf 2105595))) (node (node (lf 117110136348821) (lf 810742494550982700) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 8486529206778466173004) (lf 12819226795) (lf 12819226795)) (node (lf 14564368537) (lf 630578719991365640) (lf 14564368537) (lf 14564368537)) (node (lf 3227943) (lf 855780693203468336) (lf 3227943) (lf 3227943))) (node (node (lf 120407060603027) (lf 918833285130797108) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115755) (lf 1103463281693196296) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007363) (lf 6124985642184786214924) (lf 15504007363) (lf 15504007363)) (node (lf 98965107179572) (lf 8191327254005001420868) (lf 98965107179572) (lf 98965107179572)))) (node (node (node (lf 13221798021) (lf 83570937217048) (lf 13221798021) (lf 13221798021)) (node (lf 6644129827) (lf 112157300195382) (lf 6644129827) (lf 6644129827)) (node (lf 7047159889) (lf 1130500273828397082) (lf 7047159889) (lf 7047159889)) (node (lf 132507192107185) (lf 1071957876451164182) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9731940489) (lf 1035913683047727132) (lf 9731940489) (lf 9731940489)) (node (lf 90067113590792198824411146) (lf 1080966172667363386) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1745107) (lf 138001461477438) (lf 1745107) (lf 1745107)) (node (lf 3162371) (lf 972878685588357156) (lf 3162371) (lf 3162371))) (node (node (lf 711652314142883974) (lf 1035922479140749356) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030849709) (lf 8855446078252865290324) (lf 132503030849709) (lf 132503030849709)) (node (lf 1126021967331868826) (lf 693629116385280008) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3342663) (lf 1071961177267748926) (lf 3342663) (lf 3342663))) (node (node (lf 17594132414476) (lf 1008905279020466228) (lf 17594132414476) (lf 17594132414476)) (node (lf 1564735) (lf 137997836746760) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7453223273088327909388) (lf 1892455) (lf 1892455)) (node (lf 112157300195339) (lf 130849266532432) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 352267) (lf 8265096191712208519192) (lf 352267) (lf 352267)) (node (lf 10773132750418740527108) (lf 1035951066443415606) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113263389532354) (lf 1130514567882424352) (lf 113263389532354) (lf 113263389532354)) (node (lf 2056437) (lf 765696603746287642) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 1035913683047809052) (lf 10403094675) (lf 10403094675)) (node (lf 26941055082509) (lf 1035947767908483136) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 1130525565012131902) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260685) (lf 1071957877524906022) (lf 3260685) (lf 3260685))) (node (node (lf 88520954929289) (lf 7822338316140471222316) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550840499) (lf 1008926171352268890) (lf 12550840499) (lf 12550840499)) (node (lf 15101321375) (lf 792708306576998408) (lf 15101321375) (lf 15101321375)) (node (lf 83571943604235) (lf 12348883024) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 6375612447) (lf 8486457135990288580660) (lf 6375612447) (lf 6375612447)) (node (lf 4362584096) (lf 1130500272888872972) (lf 4362584096) (lf 4362584096)) (node (lf 66527500755045) (lf 855760901994168332) (lf 66527500755045) (lf 66527500755045)) (lf 119854821228555)))) (node (node (node (node (lf 1335429) (lf 131949449314315) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 1035926878395613236) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182403) (lf 1130507970007253012) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676909) (lf 7231844334202947633172) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 1080947480969691160) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10846928735012479320070) (lf 1080966172667019322) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 137999849930790) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 972878685319921696) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235091) (lf 8855446047466539712540) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 8486457149184428113996) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 134704670769240) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 93463857643562) (lf 3277083) (lf 3277083))) (node (node (lf 7969822190145161560200) (lf 8855446056262632734764) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307680295) (lf 1080987063925211232) (lf 34638307680295) (lf 34638307680295)) (node (lf 140752589668512) (lf 972852292208869384) (lf 140752589668512) (lf 140752589668512)) (node (lf 94565113888779) (lf 972881980096708670) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 2483200005) (lf 774702706844860440) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938201) (lf 119852807749686) (lf 123705863938201) (lf 123705863938201)) (node (lf 5973352519) (lf 138001058545686) (lf 5973352519) (lf 5973352519)) (node (lf 131957436235950) (lf 81370840350740) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 927837191354318982) (lf 8264952078723155656732) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12416491657) (lf 8486484160886587736122) (lf 12416491657) (lf 12416491657)) (node (lf 7583965263) (lf 1130525563669954602) (lf 7583965263) (lf 7583965263)) (node (lf 2007277) (lf 87967910117408) (lf 2007277) (lf 2007277))) (node (node (lf 7822230220957885309074) (lf 8043591158634331406380) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040583343) (lf 1035940072535146572) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 828743704423596040) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 972874282441506864) (lf 3195179) (lf 3195179))) (node (node (lf 120409073868947) (lf 1026919677798301748) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820293658) (lf 1130491476527284232) (lf 34088820293658) (lf 34088820293658)) (node (lf 57731139018789) (lf 666609717644263436) (lf 57731139018789) (lf 57731139018789)) (node (lf 8053506055) (lf 111057654333510) (lf 8053506055) (lf 8053506055)))) (node (node (node (lf 319495) (lf 837753101628162072) (lf 319495) (lf 319495)) (node (lf 15235063971) (lf 1008922871206674486) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 137999044706330) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 82468741365782) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456905) (lf 837755296893321244) (lf 11879456905) (lf 11879456905)) (node (lf 102816082665643) (lf 1008918473160097856) (lf 102816082665643) (lf 102816082665643)) (node (lf 1794259) (lf 138002266783818) (lf 1794259) (lf 1794259)) (node (lf 3252619) (lf 882795691616272420) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346069) (lf 837764092986343468) (lf 48929945346069) (lf 48929945346069)) (node (lf 132503030833297) (lf 8855464092651374805076) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826911) (lf 7969714090555602108424) (lf 1826911) (lf 1826911)) (node (lf 3342667) (lf 972885284000301124) (lf 3342667) (lf 3342667))) (node (node (lf 88521223397517) (lf 1080962874132135988) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211743) (lf 137997836943368) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029808365607) (lf 765688907164893196) (lf 61029808365607) (lf 61029808365607)) (lf 1008922871206674443))) (node (node (node (lf 42334217707533) (lf 8855392002071987912728) (lf 42334217707533) (lf 42334217707533)) (node (lf 15369281699) (lf 1035953265466703926) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 1130534359092019232) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 855785094605422618) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 8412634117704157593628) (lf 12013723795) (lf 12013723795)) (node (lf 26391299260428) (lf 1026943867054456896) (lf 26391299260428) (lf 26391299260428)) (node (lf 1098997070630109380) (lf 134703328591940) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244303) (lf 91266445000742) (lf 3244303) (lf 3244303))) (node (node (lf 119307280507017) (lf 8486421102795223040044) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 1026940569861783642) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 101164197134344) (lf 1843297) (lf 1843297)) (node (lf 1008889888475185176) (lf 1071975470918910040) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 4228112407) (lf 8265123228703135580212) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 137998105100300) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642341) (lf 76971183226892) (lf 66528037642341) (lf 66528037642341)) (lf 1080987063388209163)))) (node (node (node (node (lf 1597575) (lf 8412417942723020161048) (lf 1597575) (lf 1597575)) (node (lf 35736342700049) (lf 102258876825654) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377182341) (lf 1103503964429336596) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584211051) (lf 8191075026037589147668) (lf 7584211051) (lf 7584211051))) (node (node (lf 253963) (lf 774704902110019612) (lf 253963) (lf 253963)) (node (lf 11745419427) (lf 8486421110491804434490) (lf 11745419427) (lf 11745419427)) (node (lf 5302214727) (lf 1130525563401519142) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 7231979448788838760480) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657349) (lf 8855464061865049227292) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228243495) (lf 8265123241897275113548) (lf 4228243495) (lf 4228243495)) (node (lf 8120901717) (lf 134706147213416) (lf 8120901717) (lf 8120901717)) (node (lf 3211553) (lf 8781559999676346351658) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 8855464070661142249516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 279253416822489110) (lf 1080989262411546724) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 7181475939) (lf 909801898499457032) (lf 7181475939) (lf 7181475939)) (node (lf 94566053412875) (lf 107757508804676) (lf 94566053412875) (lf 94566053412875)))) (node (node (node (lf 10000343173) (lf 8855247886883911794712) (lf 10000343173) (lf 10000343173)) (node (lf 1008894837821505680) (lf 7114063926) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973270537) (lf 137998776270870) (lf 5973270537) (lf 5973270537)) (node (lf 1974385) (lf 828750302432985110) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 8855247889082935050268) (lf 3288473613) (lf 3288473613)) (node (lf 96768164659336) (lf 1008908578226700346) (lf 96768164659336) (lf 96768164659336)) (node (lf 7584096337) (lf 138000521019440) (lf 7584096337) (lf 7584096337)) (node (lf 7986733119) (lf 1071944679627030560) (lf 7986733119) (lf 7986733119))) (node (node (lf 1237015) (lf 810742498040643628) (lf 1237015) (lf 1237015)) (node (lf 35737416605713) (lf 8265123246295321624660) (lf 35737416605713) (lf 35737416605713)) (node (lf 51683154083914) (lf 666607518621007880) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178801) (lf 1071953475720249392) (lf 3178801) (lf 3178801))) (node (node (lf 981886983818403986) (lf 98964100005940) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911276699) (lf 1130500272620437512) (lf 105015911276699) (lf 105015911276699)) (node (lf 57181383196708) (lf 693631313126834188) (lf 57181383196708) (lf 57181383196708)) (node (lf 102261695397899) (lf 130849266335814) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 1368199) (lf 83570937298968) (lf 1368199) (lf 1368199)) (node (lf 12013887651) (lf 1080980466318344246) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1130493677161185312) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 82470352060438) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 8412553052910864777244) (lf 1543675923) (lf 1543675923)) (node (lf 95669055742114) (lf 112158239719488) (lf 95669055742114) (lf 95669055742114)) (node (lf 14698569875) (lf 138003206307928) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 90166933372964) (lf 3178761) (lf 3178761))) (node (node (lf 18143619751945) (lf 837764096744439852) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691421747) (lf 1035944470581657684) (lf 3691421747) (lf 3691421747)) (node (lf 6510338079) (lf 747672309632122888) (lf 6510338079) (lf 6510338079)) (node (lf 3318163) (lf 118759604551750) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575444) (lf 8265060178308352278580) (lf 87971467575444) (lf 87971467575444)) (node (lf 96111964126363120197550110) (lf 1130488178260787212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805726941351) (lf 792710507210866700) (lf 135805726941351) (lf 135805726941351)) (lf 116557293109332))) (node (node (node (lf 81000833945388945089052676) (lf 981868289704280088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148121765) (lf 126450951569462) (lf 12148121765) (lf 12148121765)) (node (lf 43985633099788) (lf 1103478676735262756) (lf 43985633099788) (lf 43985633099788)) (node (lf 2056419) (lf 882790196339834906) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 8265096193911231774748) (lf 1220629) (lf 1220629)) (node (lf 130303739125901) (lf 1035953265466703936) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098997070629994644) (lf 138003608223814) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178773) (lf 972868785957175334) (lf 3178773) (lf 3178773))) (node (node (lf 119307817394325) (lf 8412670155297269645356) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557179428) (lf 1080983764853407834) (lf 3557179428) (lf 3557179428)) (node (lf 53332287299617) (lf 101164197412872) (lf 53332287299617) (lf 53332287299617)) (node (lf 83570936971275) (lf 882809985938522174) (lf 83570936971275) (lf 83570936971275))) (node (node (lf 10805829783) (lf 981883682867068980) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1130525561656688652) (lf 15235326147) (lf 15235326147)) (node (lf 13282196226605860044900) (lf 909804097522712588) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 125351439925259))))) (node (node (node (node (node (lf 286725) (lf 126452897759334) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 1008905280631341108) (lf 14966579355) (lf 14966579355)) (node (lf 55530505150531) (lf 1130493676355878932) (lf 55530505150531) (lf 55530505150531)) (node (lf 60480320978986) (lf 7969669061156398088212) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 112711552868493) (lf 1008889887468552216) (lf 112711552868493) (lf 112711552868493)) (node (lf 15369281669) (lf 131949449314358) (lf 15369281669) (lf 15369281669)) (node (lf 130305886822541) (lf 1130514568150859812) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 7453250305681208459296) (lf 1728691) (lf 1728691))) (node (node (lf 46732801155093) (lf 954848890963263516) (lf 46732801155093) (lf 46732801155093)) (node (lf 1062946280693907596) (lf 1080990361923141696) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16577716375) (lf 1130525565817438282) (lf 16577716375) (lf 16577716375)) (node (lf 3211543) (lf 972878685991010346) (lf 3211543) (lf 3211543))) (node (node (lf 119307817394313) (lf 8265123224305089069100) (lf 119307817394313) (lf 119307817394313)) (node (lf 99517816152213) (lf 8855464099248444571744) (lf 99517816152213) (lf 99517816152213)) (node (lf 141302345490649) (lf 855758702970912776) (lf 141302345490649) (lf 141302345490649)) (node (lf 1035913683047514123) (lf 104458973921342) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 1089541) (lf 6862963498122637312024) (lf 1089541) (lf 1089541)) (node (lf 87046200935750735069642768) (lf 1026922976333217846) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172895966150788) (lf 1130534358286712852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960495) (lf 7453250299084138692628) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695889) (lf 8486276978811053899804) (lf 1695889) (lf 1695889)) (node (lf 12416508069) (lf 8412670162993851039802) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 1130500274902138922) (lf 7449862223) (lf 7449862223)) (node (lf 8121024600) (lf 7453367399271520305184) (lf 8121024600) (lf 8121024600))) (node (node (lf 117110136316053) (lf 1080949679992946716) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 1008918473831350348) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769369) (lf 6272523563778688778248) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227941) (lf 972878686393663536) (lf 3227941) (lf 3227941))) (node (node (lf 102815008792731) (lf 94566053920812) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 1080990362460094566) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 972852293282758664) (lf 15504023779) (lf 15504023779)) (node (lf 98963160465419) (lf 972885277557784644) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 13221601413) (lf 1026904284635512856) (lf 13221601413) (lf 13221601413)) (node (lf 2885984291) (lf 1008918473160097846) (lf 2885984291) (lf 2885984291)) (node (lf 7047159877) (lf 1130493676758532122) (lf 7047159877) (lf 7047159877)) (node (lf 62129789796400) (lf 101165136740374) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 3288604689) (lf 954848888547098652) (lf 3288604689) (lf 3288604689)) (node (lf 32438747504683) (lf 1035930175990972474) (lf 32438747504683) (lf 32438747504683)) (node (lf 5704933443) (lf 138000521297968) (lf 5704933443) (lf 5704933443)) (node (lf 7382745150) (lf 765702101975515172) (lf 7382745150) (lf 7382745150))) (node (node (lf 10256632915856606773254) (lf 954857684640120876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 91882494649641645491191824) (lf 8412724220483030745172) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610245001371) (lf 675614717875765256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 972881985465417790) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 837768494790950964) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998013082) (lf 137997836664840) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1099004218327990436) (lf 7231844329804901122060) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 9060679744) (lf 118754235842640) (lf 9060679744) (lf 9060679744)))) (node (node (node (lf 684626317392527492) (lf 8855355973274968883224) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 55528894275619) (lf 1080983764853276726) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410282221763) (lf 138001058627616) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 720660607472500762) (lf 679987) (lf 679987))) (node (node (lf 3422773267) (lf 981870486714056732) (lf 3422773267) (lf 3422773267)) (node (lf 26941055131685) (lf 116556286296128) (lf 26941055131685) (lf 26941055131685)) (node (lf 48384216547348) (lf 138001460543550) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178765) (lf 101166210482214) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 1035922479140831276) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691405347) (lf 8486511200076538052698) (lf 3691405347) (lf 3691405347)) (node (lf 123710025195727) (lf 7453250292487068925960) (lf 123710025195727) (lf 123710025195727)) (node (lf 3252619) (lf 972888582535184458) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 8043735278220454035508) (lf 2214846491) (lf 2214846491)) (node (lf 105015844126878) (lf 1103475376589717516) (lf 105015844126878) (lf 105015844126878)) (node (lf 135255904018598) (lf 7231979437793722482700) (lf 135255904018598) (lf 135255904018598)) (lf 1035947767908483083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053932039) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 1026919679140855860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 134702523645972) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177933) (lf 693635711173345300) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552966797) (lf 1026904285978066968) (lf 112711552966797) (lf 112711552966797)) (node (lf 125906229436549) (lf 1026922976333267002) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062962225558880396) (lf 1130500274633703462) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 101165807747104) (lf 2007221) (lf 2007221))) (node (node (lf 83417800140907063963435012) (lf 8412724189696705167388) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 131949449314368) (lf 3288719403) (lf 3288719403)) (node (lf 135254427451542) (lf 16442523728) (lf 135254427451542) (lf 135254427451542)) (node (lf 3326231) (lf 8781505956480817807402) (lf 3326231) (lf 3326231))) (node (node (lf 7969714099905612644488) (lf 8412724198492798189612) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9002839869819446395028) (lf 1035951067651424352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140752589668568) (lf 882780300735184904) (lf 140752589668568) (lf 140752589668568)) (node (lf 94562295316491) (lf 909831585313407038) (lf 94562295316491) (lf 94562295316491)))) (node (node (node (lf 1409392645) (lf 8412490000317058220056) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954589) (lf 102262634922038) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973270597) (lf 1130496975025029142) (lf 5973270597) (lf 5973270597)) (node (lf 132507192058063) (lf 1071957876316946452) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433759) (lf 810733698457960476) (lf 1433759) (lf 1433759)) (node (lf 12416508041) (lf 954865383637680186) (lf 12416508041) (lf 12416508041)) (node (lf 130856783569098) (lf 1130514568553513002) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056429) (lf 87966299504672) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283269) (lf 810742495222071340) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040452267) (lf 1026932872340865100) (lf 16040452267) (lf 16040452267)) (node (lf 15101272217) (lf 630578721601978376) (lf 15101272217) (lf 15101272217)) (node (lf 3260711) (lf 96762392526896) (lf 3260711) (lf 3260711))) (node (node (lf 120409073885339) (lf 954862082686631988) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115739) (lf 1130484879457419272) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007331) (lf 7010429357724455305228) (lf 15504007331) (lf 15504007331)) (node (lf 98964099989515) (lf 972885278631592004) (lf 98964099989515) (lf 98964099989515)))) (node (node (node (lf 1105927) (lf 837753097870065688) (lf 1105927) (lf 1105927)) (node (lf 11208532131) (lf 1080976068271767606) (lf 11208532131) (lf 11208532131)) (node (lf 5973352457) (lf 138001058578458) (lf 5973352457) (lf 5973352457)) (node (lf 141303419363505) (lf 855766399552307222) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805715085) (lf 85769020948508) (lf 10805715085) (lf 10805715085)) (node (lf 90068884478223274941366282) (lf 102262635315258) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 134703329247300) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 7231979450987862016036) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 94565113970732) (lf 1253401) (lf 1253401)) (node (lf 16174686383) (lf 1008922872817385556) (lf 16174686383) (lf 16174686383)) (node (lf 1126021967331803290) (lf 828750301493461000) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162443) (lf 107764488126532) (lf 3162443) (lf 3162443))) (node (node (lf 15944663597068) (lf 1026919677798383668) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244535) (lf 1130522262853320712) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616135) (lf 7453232280287582666764) (lf 61029942616135) (lf 61029942616135)) (node (lf 1080976068271767563) (lf 999917871512141912) (lf 1080976068271767563) (lf 1080976068271767563)))) (node (node (node (lf 614411) (lf 8412670144302153367576) (lf 614411) (lf 614411)) (node (lf 10773348923200854310916) (lf 123152416636982) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860593524939) (lf 137999447359520) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007267) (lf 7453250302382673575962) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 85769021030428) (lf 12013707411) (lf 12013707411)) (node (lf 26391299309604) (lf 119853881704512) (lf 26391299309604) (lf 26391299309604)) (node (lf 119311307530389) (lf 138001460822078) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293453) (lf 7231979452087373643814) (lf 3293453) (lf 3293453))) (node (node (lf 101715631349911) (lf 8043699245025388494892) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 8486529214475047567450) (lf 12148170915) (lf 12148170915)) (node (lf 14967070927) (lf 792708308187611144) (lf 14967070927) (lf 14967070927)) (node (lf 123154362793995) (lf 130854232637520) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 2080595991) (lf 954862084163272756) (lf 2080595991) (lf 2080595991)) (node (lf 35738289045536) (lf 134702523580428) (lf 35738289045536) (lf 35738289045536)) (node (lf 7047274597) (lf 8781505939988143390732) (lf 7047274597) (lf 7047274597)) (lf 1026943869403299936)))) (node (node (node (node (lf 1597573) (lf 6641530511643681980440) (lf 1597573) (lf 1597573)) (node (lf 35736342732825) (lf 1080962874132480052) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 1103489670777962516) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906480301) (lf 720657308937617428) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828892453732493) (lf 83570937643032) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10847144907794593103878) (lf 102262634971194) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 1130514568285077542) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 999900283084193824) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 1008892086491807772) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 954875278302806092) (lf 3154468903) (lf 3154468903)) (node (lf 6510288981) (lf 1130534362850115672) (lf 6510288981) (lf 6510288981)) (node (lf 3293467) (lf 93465468256298) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 1008900882584829996) (lf 1269787) (lf 1269787)) (node (lf 34638307680279) (lf 1035953265735155812) (lf 34638307680279) (lf 34638307680279)) (node (lf 140752589619360) (lf 999873890375745544) (lf 140752589619360) (lf 140752589619360)) (node (lf 1080958476085461003) (lf 8781623061066245931070) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 4630683653) (lf 7822230218754297856024) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938193) (lf 123151745286198) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047094343) (lf 1130507970141470742) (lf 7047094343) (lf 7047094343)) (node (lf 131957436039342) (lf 999880487445594132) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187857) (lf 8412526031313100505116) (lf 1187857) (lf 1187857)) (node (lf 12416589961) (lf 981886980462428218) (lf 12416589961) (lf 12416589961)) (node (lf 6510223437) (lf 1130534359763107882) (lf 6510223437) (lf 6510223437)) (node (lf 140754267570412) (lf 972865486348484640) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 7822230218758660702340) (lf 8264952087519248678956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959783715651750) (lf 1080976068272013388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909905995) (lf 666607516339306504) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244331) (lf 96764003221552) (lf 3244331) (lf 3244331))) (node (node (lf 837756402579759250) (lf 1035926877187260468) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34088820228122) (lf 1130493675550572552) (lf 34088820228122) (lf 34088820228122)) (node (lf 57181383442500) (lf 6125012663782550487052) (lf 57181383442500) (lf 57181383442500)) (node (lf 8053506059) (lf 118753162035270) (lf 8053506059) (lf 8053506059)))) (node (node (node (lf 581639) (lf 954846689523925016) (lf 581639) (lf 581639)) (node (lf 11476983971) (lf 1026937269984591926) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 1130525562596212762) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153054011731837104) (lf 972859988790263830) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879587985) (lf 7527109337371195686940) (lf 11879587985) (lf 11879587985)) (node (lf 102815948431523) (lf 1026932871938015296) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728707) (lf 16443179088) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 882795692287361060) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768329) (lf 7527109346167288709164) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686353) (lf 1026937271326900308) (lf 16174686353) (lf 16174686353)) (node (lf 53332690034767) (lf 720650714149552136) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178833) (lf 999906881764573252) (lf 3178833) (lf 3178833))) (node (node (lf 86322065875085) (lf 98964100087860) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592311) (lf 1130534357481406472) (lf 4362592311) (lf 4362592311)) (node (lf 65428391780391) (lf 7453250294686092181516) (lf 65428391780391) (lf 65428391780391)) (lf 1026937272333533268))) (node (node (node (lf 42333143932933) (lf 954846691940007960) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517413499043) (lf 125351439925302) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 1130494776941264932) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 882806692369694746) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 8486421093999130017820) (lf 12013756563) (lf 12013756563)) (node (lf 97318390292645) (lf 123152416636992) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098997070630109332) (lf 138002265882694) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260687) (lf 8781559997477323096102) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007063) (lf 8855355984270085161004) (lf 119309428007063) (lf 119309428007063)) (node (lf 837768498751226002) (lf 1035947768177016922) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332690018385) (lf 101164197216264) (lf 53332690018385) (lf 53332690018385)) (node (lf 1026904286984699928) (lf 122058139566174) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 6375596055) (lf 8412697181293080428596) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1130514566540247052) (lf 5033746499) (lf 5033746499)) (node (lf 7584161893) (lf 76972793839628) (lf 7584161893) (lf 7584161893)) (lf 123153356161031)))) (node (node (node (node (lf 1335443) (lf 8486204919017992585240) (lf 1335443) (lf 1335443)) (node (lf 53328528744465) (lf 918836583665713206) (lf 53328528744465) (lf 53328528744465)) (node (lf 1026937276964839618) (lf 1130525562193559572) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584211047) (lf 720657311219318804) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723245044590002182) (lf 7527046286976412385308) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503515811) (lf 918836585679126586) (lf 15503515811) (lf 15503515811)) (node (lf 6375989323) (lf 134701315325990) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 7969849211738563002400) (lf 2023655) (lf 2023655))) (node (node (lf 99516339658901) (lf 1026906485001322524) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 8486484170782192386124) (lf 7449468967) (lf 7449468967)) (node (lf 5973385241) (lf 138004682096744) (lf 5973385241) (lf 5973385241)) (node (lf 3244321) (lf 999892582073499690) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 1026915281094344748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 531458844581576742) (lf 125352379498596) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6778806339) (lf 972852292208951304) (lf 6778806339) (lf 6778806339)) (node (lf 918833285130780683) (lf 972885277557702724) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 11074084997) (lf 810731503863889944) (lf 11074084997) (lf 11074084997)) (node (lf 1008894837821472912) (lf 131948912050230) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7047012361) (lf 1130525562327777302) (lf 7047012361) (lf 7047012361)) (node (lf 62129856913489) (lf 7969714098252183502870) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 810733702887145500) (lf 5435957261) (lf 5435957261)) (node (lf 101166211170440) (lf 1008908579166224442) (lf 101166211170440) (lf 101166211170440)) (node (lf 6510223377) (lf 1130514568956166192) (lf 6510223377) (lf 6510223377)) (node (lf 7449862207) (lf 972865487422292000) (lf 7449862207) (lf 7449862207))) (node (node (lf 84022336846697872777953286) (lf 810742498980167724) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446957) (lf 8412697198885266473044) (lf 62126769446957) (lf 62126769446957)) (node (lf 51683154083866) (lf 828744803935240200) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211569) (lf 882809992917844030) (lf 3211569) (lf 3211569))) (node (node (lf 981886983952621714) (lf 8264979113515059462196) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015911211163) (lf 134702523547656) (lf 105015911211163) (lf 105015911211163)) (node (lf 125909316706469) (lf 7453178237092054122508) (lf 125909316706469) (lf 125909316706469)) (node (lf 102262634921991) (lf 999917870841004102) (lf 102262634921991) (lf 102262634921991)))) (node (node (node (lf 1122313) (lf 8043699234030272217112) (lf 1122313) (lf 1122313)) (node (lf 15235113123) (lf 116556286296118) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 1130494776672829472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 999881587628425238) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 837755299711893532) (lf 1812111379) (lf 1812111379)) (node (lf 102266259734699) (lf 1008922871206674496) (lf 102266259734699) (lf 102266259734699)) (node (lf 48933972369429) (lf 138003608961118) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211529) (lf 90166933454884) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233365) (lf 954857684640202796) (lf 48930482233365) (lf 48930482233365)) (node (lf 3959857203) (lf 1080980466318524500) (lf 3959857203) (lf 3959857203)) (node (lf 6376087631) (lf 747672310303211528) (lf 6376087631) (lf 6376087631)) (node (lf 3342687) (lf 122058139484230) (lf 3342687) (lf 3342687))) (node (node (lf 87971467575436) (lf 8412634130898297126964) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819316910) (lf 1130491476795719692) (lf 12819316910) (lf 12819316910)) (node (lf 135255904018658) (lf 855785093665898508) (lf 135255904018658) (lf 135255904018658)) (lf 116556286296071))) (node (node (node (lf 81000834017446539126980612) (lf 8412724187497681911832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611185285) (lf 1080990361923141686) (lf 11611185285) (lf 11611185285)) (node (lf 42336164282380) (lf 1130500274499485732) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056403) (lf 84667764621338) (lf 2056403) (lf 2056403))) (node (node (lf 29139004465171) (lf 8412670146501176623132) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390243469) (lf 125351439925312) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564352151) (lf 16442523718) (lf 14564352151) (lf 14564352151)) (node (lf 3195157) (lf 1071947978162110502) (lf 3195157) (lf 3195157))) (node (node (lf 101715094446217) (lf 8486457131592242069548) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557179412) (lf 119854821359706) (lf 3557179412) (lf 3557179412)) (node (lf 53332622901328) (lf 7231979435594699227144) (lf 53332622901328) (lf 53332622901328)) (node (lf 85766202163207) (lf 7969876249829001691198) (lf 85766202163207) (lf 85766202163207))) (node (node (lf 12819112095) (lf 8412724202890844700724) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 1130534357749841932) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801099) (lf 8781559983183671934988) (lf 61030076801099) (lf 61030076801099)) (lf 1080989263955099748))))) (node (node (node (node (node (lf 548869) (lf 126451891093515) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 8486529193584326639668) (lf 12819095703) (lf 12819095703)) (node (lf 5704884293) (lf 1130496974890811412) (lf 5704884293) (lf 5704884293)) (node (lf 60480320782378) (lf 675621314945531924) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 95118293049477) (lf 8486529178191163850776) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517413499013) (lf 954865381221597242) (lf 99517413499013) (lf 99517413499013)) (node (lf 129756131049668) (lf 1130525563267301412) (lf 129756131049668) (lf 129756131049668)) (node (lf 9224480056518695862450) (lf 792721502327144480) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004465157) (lf 8412697168098940895260) (lf 29139004465157) (lf 29139004465157)) (node (lf 1062944631225090188) (lf 126451891093568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135254830153938) (lf 134703731245130) (lf 135254830153938) (lf 135254830153938)) (node (lf 3227927) (lf 7231979454286396899370) (lf 3227927) (lf 3227927))) (node (node (lf 119309428072601) (lf 8486484153190006341676) (lf 119309428072601) (lf 119309428072601)) (node (lf 101716973625493) (lf 1026943868396666976) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025179297) (lf 882780298453483528) (lf 123710025179297) (lf 123710025179297)) (node (lf 85770967531548) (lf 972881979022819390) (lf 85770967531548) (lf 85770967531548)))) (node (node (node (lf 872488965) (lf 7527046284777389129752) (lf 872488965) (lf 872488965)) (node (lf 87046201075363972919820304) (lf 1035930175722176566) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276964839556) (lf 1130491477466808342) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449927759) (lf 855785094202769428) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302663) (lf 774704904928591900) (lf 1302663) (lf 1302663)) (node (lf 11208532105) (lf 8486457139288823463994) (lf 11208532105) (lf 11208532105)) (node (lf 14966972619) (lf 138001058709546) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 882793493264105504) (lf 2056411) (lf 2056411))) (node (node (lf 99516339626117) (lf 85769960898588) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040468655) (lf 8855446073854818779212) (lf 16040468655) (lf 16040468655)) (node (lf 8120901657) (lf 630578719320277000) (lf 8120901657) (lf 8120901657)) (node (lf 3162407) (lf 101166881767472) (lf 3162407) (lf 3162407))) (node (node (lf 120407194837147) (lf 1080958476622889004) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416614552) (lf 131949449314410) (lf 12416614552) (lf 12416614552)) (node (lf 15369789635) (lf 999873891047030792) (lf 15369789635) (lf 15369789635)) (node (lf 1080962874132037643) (lf 999906875724660804) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 11074183301) (lf 1035911484024471576) (lf 11074183301) (lf 11074183301)) (node (lf 2886000675) (lf 1026932871938015286) (lf 2886000675) (lf 2886000675)) (node (lf 5973254153) (lf 1130494776270176282) (lf 5973254153) (lf 5973254153)) (node (lf 62129789599792) (lf 972878684648833046) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 5436088337) (lf 1008892084880850972) (lf 5436088337) (lf 5436088337)) (node (lf 58827026571307) (lf 8855473085556978401338) (lf 58827026571307) (lf 58827026571307)) (node (lf 5704933395) (lf 1130534360165761072) (lf 5704933395) (lf 5704933395)) (node (lf 17248952545) (lf 8191120070829955956772) (lf 17248952545) (lf 17248952545))) (node (node (lf 10268893331) (lf 1008900880973873196) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333678096) (lf 8486511196778003169364) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 120410684874907) (lf 5903651732698609958920) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211591) (lf 999903583229689918) (lf 3211591) (lf 3211591))) (node (node (lf 18143888187405) (lf 918833285130879028) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126002723126591642) (lf 1130514566271811592) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074083391570215076) (lf 720652910891106316) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 8053587979) (lf 1071975465952673872) (lf 8053587979) (lf 8053587979)))) (node (node (node (lf 106507) (lf 918817894920978456) (lf 106507) (lf 106507)) (node (lf 55528894341157) (lf 119854821228598) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 1130507970812559392) (lf 120410416439491) (lf 120410416439491)) (node (lf 64877763379250) (lf 6272631660065350516762) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 5570256915) (lf 1008892084880932892) (lf 5570256915) (lf 5570256915)) (node (lf 26941055131661) (lf 1008926169741606976) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734747664404) (lf 1130514569895690302) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195149) (lf 972878685722574886) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462613) (lf 94565114052652) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691405331) (lf 1008926170412744794) (lf 3691405331) (lf 3691405331)) (node (lf 123710025195679) (lf 765686708812726280) (lf 123710025195679) (lf 123710025195679)) (node (lf 3187075) (lf 118759604551760) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 8265096207105371308084) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 1130496974353940492) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 7453340366678639755276) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 119854821228551)))) (node (node (node (node (lf 1106053) (lf 8053932043) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 1035926877456089140) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 138001058529300) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177901) (lf 828750302298767380) (lf 16175177901) (lf 16175177901))) (node (node (lf 774704907479523460) (lf 8855473066865280729112) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8412526040113556504708) (lf 1035930175722225722) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129756131000460) (lf 138001058676774) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023543) (lf 909828290536620064) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 8486511165991677591580) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 8265096220299510841420) (lf 3288719399) (lf 3288719399)) (node (lf 135254830153878) (lf 16845176912) (lf 135254830153878) (lf 135254830153878)) (node (lf 3195163) (lf 7453367404769078444074) (lf 3195163) (lf 3195163))) (node (node (lf 7969822190145161576596) (lf 8486511174787770613804) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1098977826827436180) (lf 1080987063388291168) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709958062240) (lf 909801896486158344) (lf 123709958062240) (lf 123709958062240)) (node (lf 918828891043889196) (lf 972881979022901310) (lf 918828891043889196) (lf 918828891043889196)))) (node (node (node (lf 2483134469) (lf 8486276976612030644248) (lf 2483134469) (lf 2483134469)) (node (lf 123705863954585) (lf 112155286831158) (lf 123705863954585) (lf 123705863954585)) (node (lf 7047012421) (lf 1130500273559961622) (lf 7047012421) (lf 7047012421)) (node (lf 132507192058031) (lf 855765300040679444) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695903) (lf 7527082315773431414812) (lf 1695903) (lf 1695903)) (node (lf 12416589989) (lf 8265123232001670463546) (lf 12416589989) (lf 12416589989)) (node (lf 5436465229) (lf 138000118448170) (lf 5436465229) (lf 5436465229)) (node (lf 2105589) (lf 972865486348402720) (lf 2105589) (lf 2105589))) (node (node (lf 6641530511650192507012) (lf 7527082324569524437036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 1026932873280389196) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493337) (lf 5682263782215928414216) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309863) (lf 96764003139632) (lf 3309863) (lf 3309863))) (node (node (lf 120407194820755) (lf 981883680853508148) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576050203) (lf 1130485978969063432) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 666609715362562060) (lf 1876069) (lf 1876069)) (node (lf 102258474139655) (lf 999906876395864132) (lf 102258474139655) (lf 102258474139655)))) (node (node (node (lf 73735) (lf 8043618169236979400728) (lf 73735) (lf 73735)) (node (lf 11476967587) (lf 112158239719478) (lf 11476967587) (lf 11476967587)) (node (lf 7047094281) (lf 1130507970409906202) (lf 7047094281) (lf 7047094281)) (node (lf 140753663541484) (lf 882787995034877974) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11879456909) (lf 1080949679992520732) (lf 11879456909) (lf 11879456909)) (node (lf 90068884532267569981440010) (lf 1080966173204283450) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 16443179078) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 855774094523088932) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768341) (lf 1080958476085542956) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686289) (lf 8486529211176512684116) (lf 11879686289) (lf 11879686289)) (node (lf 1126020317460381850) (lf 720650711867850760) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195211) (lf 909834889216999492) (lf 3195211) (lf 3195211))) (node (node (lf 17594132365324) (lf 1035926877187342388) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362592315) (lf 1130525561388253192) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616103) (lf 828755799320117260) (lf 61029942616103) (lf 61029942616103)) (node (lf 112158239719435) (lf 1071975465952804952) (lf 112158239719435) (lf 112158239719435)))) (node (node (node (lf 1155085) (lf 8486457120597125791768) (lf 1155085) (lf 1155085)) (node (lf 11611185315) (lf 1080987063388209206) (lf 11611185315) (lf 11611185315)) (node (lf 119860459299010) (lf 1130525562998865952) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007251) (lf 765696604417376282) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 85769960554524) (lf 14161191059) (lf 14161191059)) (node (lf 26391299309580) (lf 1080983764853276736) (lf 26391299309580) (lf 26391299309580)) (node (lf 117112149942421) (lf 1130534361105285182) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 855775195645329446) (lf 3162383) (lf 3162383))) (node (node (lf 119307817394327) (lf 8265060173910305767468) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 1026940568922259546) (lf 12148170899) (lf 12148170899)) (node (lf 14967070879) (lf 855785093397463048) (lf 14967070879) (lf 14967070879)) (node (lf 83571943931928) (lf 999917876880851032) (lf 83571943931928) (lf 83571943931928))) (node (node (lf 4228112411) (lf 8855392017465150701620) (lf 4228112411) (lf 4228112411)) (node (lf 4362469408) (lf 138001058463756) (lf 4362469408) (lf 4362469408)) (node (lf 7584161895) (lf 7453367388276404027404) (lf 7584161895) (lf 7584161895)) (lf 1026943867054456843)))) (node (node (node (node (lf 1204359) (lf 702645109048705048) (lf 1204359) (lf 1204359)) (node (lf 53328528777241) (lf 98964100431924) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 134700107087892) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080994217999302828) (lf 720657309608706068) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 918828892453707908) (lf 1080947481506611224) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10847144912193109417990) (lf 7822338323837052616762) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6376005711) (lf 137999850012710) (lf 6376005711) (lf 6376005711)) (node (lf 974951) (lf 101165808025632) (lf 974951) (lf 974951))) (node (node (lf 117108525670547) (lf 8486529180390187106332) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 8855392030659290234956) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 138003608305758) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326235) (lf 909820588586516522) (lf 3326235) (lf 3326235))) (node (node (lf 50031738724379) (lf 8486529189186280128556) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 8855473108646722584676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 74773770584072) (lf 1859683) (lf 1859683)) (node (lf 94566053412871) (lf 8781650082664010203198) (lf 94566053412871) (lf 94566053412871)))) (node (node (node (lf 4630814725) (lf 8264952076524132401176) (lf 4630814725) (lf 4630814725)) (node (lf 725166411895472272) (lf 125351036977206) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5436399625) (lf 137998776188950) (lf 5436399625) (lf 5436399625)) (node (lf 1080995317645164718) (lf 81370840432660) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 8486313007608072929308) (lf 1140957193) (lf 1140957193)) (node (lf 828759099600830600) (lf 981886981401952314) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7583965261) (lf 138001058758704) (lf 7583965261) (lf 7583965261)) (node (lf 7986864223) (lf 999887084515360800) (lf 7986864223) (lf 7986864223))) (node (node (lf 7822230220957683957892) (lf 8412526040109193527340) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 112158239965260) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 666607517010395144) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 972874283515314224) (lf 3260715) (lf 3260715))) (node (node (lf 981871590655615122) (lf 98963160481844) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 32438948806682) (lf 1130494775062216712) (lf 32438948806682) (lf 32438948806682)) (node (lf 57181383442468) (lf 7010456379322219577356) (lf 57181383442468) (lf 57181383442468)) (node (lf 1035930175722176523) (lf 122052099571782) (lf 1035930175722176523) (lf 1035930175722176523)))) (node (node (node (lf 1122439) (lf 1026904284635594776) (lf 1122439) (lf 1122439)) (node (lf 12013854883) (lf 1035944469373550646) (lf 12013854883) (lf 12013854883)) (node (lf 58829174300739) (lf 137999044902938) (lf 58829174300739) (lf 58829174300739)) (node (lf 140753663541424) (lf 999881586957139990) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 792721505079361672) (lf 8043618171436002656284) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 102816082649251) (lf 1035940071326974016) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728659) (lf 16845832272) (lf 1728659) (lf 1728659)) (node (lf 3293443) (lf 90165322760228) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233367) (lf 8043618180232095678508) (lf 48930482233367) (lf 48930482233367)) (node (lf 1080961229026328720) (lf 1035944469642133588) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510338139) (lf 738665111048454152) (lf 6510338139) (lf 6510338139)) (node (lf 3211615) (lf 107764488405060) (lf 3211615) (lf 3211615))) (node (node (lf 88521223348365) (lf 7822338320538517733428) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592303) (lf 1130484879725854732) (lf 4362592303) (lf 4362592303)) (node (lf 61029808136231) (lf 765688907835981836) (lf 61029808136231) (lf 61029808136231)) (lf 1026937269984591883))) (node (node (node (lf 42334217805837) (lf 981868288764755992) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565667) (lf 1080989262411497526) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1103475378200330276) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 101165405175834) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 918820093004709916) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292621) (lf 1080987063388209216) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 16442327110) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293455) (lf 91266445082662) (lf 3293455) (lf 3293455))) (node (node (lf 88520954912905) (lf 918828890037256236) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 8855473103149164445786) (lf 1482805) (lf 1482805)) (node (lf 53332690018337) (lf 972878683709308936) (lf 53332690018337) (lf 53332690018337)) (node (lf 1035911486239457304) (lf 130854232637544) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 6375858207) (lf 8486484157588052852788) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 137998105182220) (lf 13624713411) (lf 13624713411)) (node (lf 8121032805) (lf 909804095912099852) (lf 8121032805) (lf 8121032805)) (lf 123154362990688)))) (node (node (node (node (lf 1597587) (lf 8855139800492854706200) (lf 1597587) (lf 1597587)) (node (lf 53330676293657) (lf 954865381221548086) (lf 53330676293657) (lf 53330676293657)) (node (lf 954875284410613892) (lf 134700107366420) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584211023) (lf 7231862348601457147924) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187975) (lf 7822194192156302082076) (lf 1187975) (lf 1187975)) (node (lf 15503581351) (lf 8855355991966666555450) (lf 15503581351) (lf 15503581351)) (node (lf 7449731147) (lf 137999850209318) (lf 7449731147) (lf 7449731147)) (node (lf 66528373178456) (lf 8191210140623480274976) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 117108525703317) (lf 1035913683316555804) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 981896876067078220) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 5460866824533992112136) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277089) (lf 93465468338218) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897477251082) (lf 8855473077860397006892) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 531458844581576726) (lf 1080989262948466788) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 7181492323) (lf 999873890375827464) (lf 7181492323) (lf 7181492323)) (node (lf 1008905281637974068) (lf 999906875724578884) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 13221568645) (lf 837753097467379736) (lf 13221568645) (lf 13221568645)) (node (lf 1008894837687255184) (lf 8053588022) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5973352517) (lf 134700241584150) (lf 5973352517) (lf 5973352517)) (node (lf 62129856913457) (lf 720658410730946582) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731785) (lf 837755296490635292) (lf 2214731785) (lf 2214731785)) (node (lf 101166882275464) (lf 1026922976736215098) (lf 101166882275464) (lf 101166882275464)) (node (lf 101553901350691461298487312) (lf 138000521101360) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7919747166) (lf 999887085186564128) (lf 7919747166) (lf 7919747166))) (node (node (lf 10256524826167014998022) (lf 837764092583657516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62126769446929) (lf 8486484175180238897236) (lf 62126769446929) (lf 62126769446929)) (node (lf 51683154018330) (lf 675614715594063880) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260721) (lf 104465953243198) (lf 3260721) (lf 3260721))) (node (node (lf 1286173) (lf 8412553066105004310580) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 138001058430984) (lf 102816351084699) (lf 102816351084699)) (node (lf 130307497435301) (lf 8781343810401557757964) (lf 130307497435301) (lf 130307497435301)) (node (lf 102262634921995) (lf 118754235842630) (lf 102262634921995) (lf 102262634921995)))) (node (node (node (lf 9739988966106397196292) (lf 8265060162915189489688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8338730055520019054755) (lf 1008926169741606966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 1130496975696117792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 1071939182069088278) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 8855274910680699322396) (lf 5570207763) (lf 5570207763)) (node (lf 102266125508770) (lf 1026937269984591936) (lf 102266125508770) (lf 102266125508770)) (node (lf 46734814781461) (lf 16443179112) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 972867686445547556) (lf 3227913) (lf 3227913))) (node (node (lf 48929945329673) (lf 981879282807078956) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557187619) (lf 116556286476372) (lf 3557187619) (lf 3557187619)) (node (lf 6376087583) (lf 747672311913824264) (lf 6376087583) (lf 6376087583)) (node (lf 3178857) (lf 12348883014) (lf 3178857) (lf 3178857))) (node (node (lf 86321998758028) (lf 8486421107193269551156) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819316894) (lf 1103472078054785036) (lf 12819316894) (lf 12819316894)) (node (lf 1108016365720846502) (lf 101164465651724) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 116557293224020))) (node (node (node (lf 112709673787525) (lf 8486511163792654336024) (lf 112709673787525) (lf 112709673787525)) (node (lf 15369347237) (lf 126451891093558) (lf 15369347237) (lf 15369347237)) (node (lf 43985633050636) (lf 134702523777060) (lf 43985633050636) (lf 43985633050636)) (node (lf 2056371) (lf 84669375234074) (lf 2056371) (lf 2056371))) (node (node (lf 46732801122323) (lf 8486457122796149047324) (lf 46732801122323) (lf 46732801122323)) (node (lf 130304007577741) (lf 1080989262411497536) (lf 130304007577741) (lf 130304007577741)) (node (lf 16577716441) (lf 16845176902) (lf 16577716441) (lf 16577716441)) (node (lf 3227925) (lf 792726997603581994) (lf 3227925) (lf 3227925))) (node (node (lf 119307280490633) (lf 954857686116761644) (lf 119307280490633) (lf 119307280490633)) (node (lf 29140413874196) (lf 1080983765390327898) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332622901280) (lf 855758700689211400) (lf 53332622901280) (lf 53332622901280)) (node (lf 1008892087498440732) (lf 882809987549134910) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 14966595743) (lf 8486511179185817124916) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 1130488178797658132) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 972854492306014220) (lf 61030076604459) (lf 61030076604459)) (lf 1080989262411497483))))))
set_option maxRecDepth 524288 in
private def p36179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7e19d833905c6448483086a90f761ee461a8ca9224e0b941738c9119062fc412382b322360b3c5e08c130e6a44740a887650dbe017a895c6a9152244a651483d51995447e6268c4b058a417c62786a9223e44a462282e518920cb48508acb067a2a42894c2c520be313c625911f0d520b8c15282b3176203048918c470162313c62583110d521eec3dc8c49066a091c16787350e661d943b4872b0e7a417485d83d50b960d1c31d8630a23f0c4435482c50f761ee417182dd18920b9488f8c4517620a940608c4718ae091c16787350e661d943b4872b0e7a417485d83d50b96173c1a38c590c7618ca893c2a50552320c1728cb8a24b339c24f8ceea2431aa48905123849e0b7a890c2df05ba00740569048858b0b14381c3d9079e28ea37ec5eb0d410b161d983b506d20d8c1ae82c50dfa417c381511f856a0acc62582e518891c0e1718c4f1782418461a912117e2032c866911b03a6304c633814f20c230d406590cd03a6319c0f3911b1826014409e87030e121d9c3b086fb0e5a447c82e803319220a9c641512185d20b9c64182b119711bf635386a920be313c8308c352242319c0fc81bd211e03ac5f88c13016e054437e5121a0c230d405f81550df9418610090608dfb447402782e300be1b6c36e87670ed21c9c37e905d1922447c5f882e905ce320c1518cb8a23f1a9c354911b182604340df81b903760284008808ea2371a9c354911aa23b1a9c354802700522fc4609911b81d607540dd51198942125c67c511784060f8288ac33307c9444e1b183d907654276066909ca2231bf43b486dca21f0d741d9510d989217fc628510b8986199a7facff51761442635586ad0956440a883c5e30c7144162558570a207196431a507381964332827c0eb20e52ffe050904e97af440c5ff8bd703822f6a5ffc1c703862ffa881cc01188607145ee4c05980a053c614510180b2081c0a550ff81a208da87dc7670e612f8687d8be117cd43f606080bb175143ee17582e718f143e638e90f78eca1b7a875c05321d51b4e02886d2a1eb032404e50f386ba0dea878c3f7091d43be0578470a1db03140608bb28da7027437986d30e0e0512852d0a506852f861728be0a01700ec80550eb8052017a874cc950bae33d2873c7690dcd415e82b8342a1cb324c2e68c9ea1c7175c2e78cfea1c3010c04750dfa192433286ec06b00a6091c85d82cd0e52436e3b48732a1b3014c85d50d78c3642b286ac09d00f6434e37787670dc943460228092a19f02ec1758342a19b00e404748a5914a22dc1338916a1971aa430d8ac4a1930164863806502d605940ed50c7807200ec0ef50c5893e128c67a50c38de60272860c7650e9142fe0298055192542f612082e0a177091c14a50b9997642de2eb90b2a16b0b2456350b387ea10a2858c4a3197542be320863f1a1d42b64cf8621134542ae02f800302790d161a2809ca15301e41a090a78dce42963b4873ca1471d943834b059612188458250a18d5a1aac32847418e0e1d9437943458dee0d1436cc6d90e81427e034806b1891426e84d8c80a13b075c827509b85ca329a84cc7670e05425e028802b017e0554829c05f013a414c36d47138ec21c4a84ac6a904aa0b82849c32f07c942460f6813ca11f074c83d508d8ece1c9a845c7690e1d42261849087849e0b82842c19d21070274840c70f0ed21bc283fc32507c141f604e90530e3141ee35486a7037141e635481fd07c141de04e86f320eb1b4c383813ea0e7080c824507181d2052a837c29320db1c243b0872ca0d704f402f87030ece1b6a834c223021a1c6c833c7690df941962cd8602a0c71cbc04e86d90ded418635486a720b5417e35483dca0bb091c149505b81e206f282cc34120af027482ac73b20a71d9c37746cd81920d0439d86cd0dde027424a8d00a0a306fc0e081c3184a2ff4827c041011d413605080a307c9412e34b86c0a0931aa435381bc87bf1a4435043dd87be02b41ee50478d520ccc31c80af07c1411629090438bf21a7a12cc25704b21a1a820c6650a7940fe34985f10d3d40f634886c2a0770cdc1f4503984a6008a81bc4c30a7940d634c86c2a067087c1f550318d16132c295811f09e940be10c83eaa05b1a2c1b58125071540ae35483c3078a0dc416d5029810608d40ee502784ba409619682daa0470cac16c502186520b6a80fc611082a121a80ec69907aa0e7280dc011003e107a80cc3c3078e093c80bc32b05b540561c280ed025d404e074812e9d6b404c75784351d69404e22584391d5940468088d9d086a364a808d00d1b4210e46c843c78d520f1a807c0a1014a15c2806c44b0866365a805c05701a205dc03250098ec21c22803c36b07114016055802284a709441298686a007129c238500181a207ec0b582369fff193c32c83271ffb12ac0594ffb8cea1a0428544bf892612fa11fc0d100ae06140324239847e028411c4ff9815a08ea7fbc3270c6d143e28786770a113fd65e38537179d3fce34682830b913fc626a84d70d0a19bc1c48fef851a09e40114fed8d2a14943514feb8cde1ad27f4c4550a753f9e19682dc9fcb095416c4fe388aa181a7f0c6150d693f7e22a85409fbb03dc0db4fdb8d2a1a8a7ecc4cf09a2008a7ebc6a30cbe0dea324c33d0c913f561b183cd07613f4e12a832905413f4625b84bb1651) (ReplayFast.packedGroup 6 0x14dc2bc85608e031d8438051a38956468a8ebc471094e14428e8d1d11881475665e8ca50bfe331a8e9c5350ccd45a62c3850ca2b7456c8b48ca4a3a317fc61651cf996a175c64551cd8636322a61ec1f303ee30f48308c54a397324467786a70cf619cc2f38ce50bae2dd28c4d1891941457e1f38a88a12b42548af51c987ce457a858d0b1198d471e35e8cc0a38b1a9c5bd862116ed470e2558d0aa38307bc0f88ceaa37f0c5482e47e399de3244353867b0ce61aa42eb85e70fc62dd455980b30c360c845bb8ca906960b244c340e7875e2ad4072c1a10c021aec07380e50ccd46f63b4874ea3770c8405951b98d520b748dbc353016546d60228090a367322c8a38be2a363174467651af97e2451c65451a38d561ab48d150cb8d4e11c2563c6a921962b1a54ec64120ad2a6e356806f08ea122c3548a9d0c422a6a8d6c397235717fc514432380b60c8c059518f9a0634442ff918ea35332d48a38bfc84931ccc124518f8cf619cc354918f192d469e3818a90a33307bc034919884930ebc18b80690491469635c8666a3470cc488151a189563442371c3970dc5467e8cf8cf5092633e28cfc49b092a340a8cec311063632328cdc4ab220f19ec3398327220d466607083970da5465e12391958bae418a8c9c5cd1589464664d8d190cf619cc3548cfb231f179c8c6c5d71589451e1909146863f0c7c31f8d168bab17f433343938eca1d2485b431f863e027437987650e561aa482b82e305be090483182930baa174c1c9518b8c8634728c4c5d11a3933be82f8ceea30f009c03e51858d7a342287bd0f70e69460e5fa830522db0b9c8b65181819e19628bfc32d05c145f66398cef20a20ebc17181a100120b2a37cc6f9013945ee35e8d04849317fc1245179987a14dc61c51778926344267fc7650da1092e1258cff089e33e28bac0af01421a9c356808f012a00540228471090d45ce27881690a6145c6022808ea21b013c0aa813e9a1f0fdc23843998372443462c424b887a10dc6874249859e1ae429c824b0492199a1cac399072a199a862d0c51a02126c684516f8dde02724a0c95307b225028b6c3e7075e254a8b5c6ad0cb145a68ad83111951458e84f8c49048e418a82ac0ad0d5209041239162868f02741f39055068d0c768b4831d063e32428b4cca1063633ba1c9c3930ccd418e8318294a2cf128c634516585c60b728b1c2e118bd4586397875b0e16051284ac3d52129457e35386a914660f64544515d809e45721edc3af07b541d60df822320ea1c728aec02b00bd322665a91411911456e18b830d197145665ee911b180142f61f38346a15719cc33e8510a0d702b4354905d052642f462f46e3809e1b8c3ad872f05260024002906a8dc7013c371870b2155425635386a9079e2882250d06103f2309c1018c3507ce081461e84a103c602b404e86ef0ece1cec1a3863b212912862508c36a2af127404e515599720e5c6175153a1461c428a8c75b0e71453e1938638a29b453462c5141849e45028a6c3af1969452e1278304a29303a4880474b8e8a1d2a8a3c6a905ee0b72869d0d3013942061d7809d2102066a8a2c3270c9d450e65283af1971450635482f505bd44fe33d86730bc544f687b86e8a2770ebc1654b6d96da1154595513980d60b2a39ec73d013944de31686ab0d5a193a89ac1f903c144ce1e783e8a2630c84170512f8d5244a2896c5130b2144ae39c875b0dd941163489044a1c3033c17e90e0a253095419482e0a14b1d6c36b5095a0c202bc1028635187a1af4620507d802200e40f081ba8f7341f4113473d8ec21bd2398c4c30a3e13922f4c6f701390c2e627906118690b360a7837c858b0d741be41b98d4e1aa416285e920be1ee48309129197230d4028873118ce03140f381b9015a02bc1028ceb059a32a4170909500423244238830f19ce01b424e90570c7618d489742cd818a01ac18682cd19de18d431d905709423392166c4a50e7906e68309129186a1cc463381e700a232e435386a9037a06e400e801f01d607841858ca9059a4294677873d0922127c2388ce68e7b0c3403580c50e794296339867d214a12ac28850a58d561ab488142cd997232a4186806b018a1a9c058847119ce44ac1988c9121ba091c2e582cd0c621ccc31d90a4a25732e4654830d00d603148958cee8617418461a81e7018a014435386a922420b8404680b106160cb42368cef19ce01b4895c49f0e7b44b482b4731a25232e435386a903f206f40dc908f003a03ac0df8bf11826019c05d802d00f21b9c37287690ece1cf4398912b05c20c2c1968343225f33bc896c64119d144ae5f88067197232a418682cd048e09146488c83054a332a894c6df0e071aa438147b9a0be1aa462791290e071c0c3dc5129a0be1b7c627512786ba0eda36fc6a90dbd447e3208aca96071aa458189588dbf1c0c54845e9858a417c36f87030bd12c0e1ec894c8bd3447c19b8ced07d219ec33582af0d5a170c154867312ce2bf41a88b090bd2178c581511f8dbe447c51d83d91995447e36f83cf19951b7e354895906a22a4482f91290d522b2c335867b0ce61ab415482af0b8628a455f83d519da17a42f18ac4858b1b7c16283370d5228a4548911d87aa0fa236fc2c50d52417c88f86df19721eee3dc8a908dbf1aa4548912b0d521b7c3dcc3d51451)) (q (ReplayFast.packedGroup 6 0x2e483148f58332439487181998d4e1aa45138a61032e232a073c6730cf6179c35480e70332324c6458c9f075e17fc8c948d38ce619ec2f386a70d5232846208d01072e34742e88a2714c245340cb914703ba232a427d0ab0e8f009405791070412234c15a91db2129175661c8397144e0f3c51c4199872e30941d78c2c81cf1aa42ea8071875e46aa012c02504964772012c0250586039c8d79141190600bc648805300e244946778ce700d21aa419082e1048233941fa85d7033230d4070800d0d9e1da43a390b2833332440388cef19ca175c339867b0bce092c5e08025058646bc67386a906420b8400e8019228e1ab40a5848b19d205940b5847503be2f5c47a40e783de01a4038831d004a451c862819901ce325461c8d0317ea02f48cc40e78d5a451c245914106421aa416e82e305c201a40f780e70ce619ec2f390bf04820b0c4278a4315360ad46474a9b872e30ec5ec83d91535290e8a382c31486321c8d98c79192d290e3538a4314c1321e2eb8cf917e631e623a86211495290e53d84551491213e0348c411a2246a46448d0101c2213a478c3ad2349039e86290bf01cd066633980710cf6179c86290bf0d52009419082e1003a006416e82e3228e450416186ad0332122c07380d3056a02cc0a5816502e605ac2b481df17ae338452191b31932325c62e857b11e211d46694a4399a2319466b8cdb0bae15ec487419980e21aa4012832105c20664469c24b17aa1ebe35e8bce80e31aa4012832105c2092c339867d0f5e12ac03888d3176101c601287af09561aa419082e1049619cc33e80711782234e0cc85108f5f1aa419082e1003246e431a407180d201c401283210d520b7417182e1228e450485f919b233e039c0cc87af192a30e46818bf506360e5c07086d3817a1b4a3d7d19b217e01a48a386a906420b8412082dd05c645043d780e1227e342c67d8c8717f6213e1fa802f08ea02f403e800d0fc733fc37447af8d5a122c35386a922f230ec5ec873788ea2a641ec8a4281cf092c0738bc68333007400c86730cfa052c0b9850681cf092c5db8bcb176a2ea418d802f08ea02f4072d0d300f9009633d86730d520094038839903de339c6488ca919de17fc2f38ce52396175c0cc8ac480e301c4627919b187901c68cd91c0804b427c12580e501ce0e643f1875723621aa41d78025192a30e46848053048e03841cb8a290c42458414c4025a3620ebc42780d3004a1aa463c8397056a30ca012c3af0d4e1aa43d78a21145211648e885ff08b6038465082472332051438487070ec21d9436a87370e220034165819b004a01c417181bf011e2ff23abc757178122fe45f83d511a531e665085ff234d30963548397186e31048e8918c909f092c3548bb7175e46b45ea47e381ce0e6407291b104962ee46548c8b185a014c0708397028a1c243b0872d05621aee63c82430525175665a86a70cf619cc3548cab0bce473c5138a6114f60eb429c86b90ba90eae35d83ab23a5039e07280e68eaf0ad466540e78ce619f48cd851081cb47340728399109e039a10ecd190d561d5a073c6730cf6179c07380d30d5208746738c9119ca33bc3f185d70bfe309210ec6730cf6179c0698059075e087464a8cf51a12175c5638ab3869a02ca10ec3af0ce619ec2f386a9043a140455985ff158a438c8724ab39a02345421c8d1c843b0ebc10e85ff0d7a464210ec6730cf6179c6808d190a6e08723abc5930eae3442427c0e5239a213c073816b014a12b42b4823c909f473407284912362427c85f8ab3192a33d442791971a112ace33980e50cf6427c8e680e70bce02948d886a9156632446728cef0bae17fc8e58c25958a065c864891e956742fc24880a50d4e1aa41d78bf115662ad42ff8c73018e027437887690e1e1ccc8be819e97e3463c67c4ab3875e19cc33d85e7217e12443548ab30bfe092456287690de202740638c5d0bae31a2559c491014a01646508c73048e031c04e86f10ed21c3c39982cb05c641440cd80d901ba30940b2814a8eb3461468247578d4e1aa41d786bd155e15e4639421d8d4e1aa41d786bd23122aca073c24b0cf619cc3548bb717822f1c5ea83af0bfe179c8c68bc481cb0164193821d01aa02cc10e80d5049603940738bb081cb12ac10e80d504961d5c07280e7179d1d5e06a824b178e039e864900081cb42fc248821d01aa47348d8909f0a6e03943b486f10eae0274073816b0ac215cc11e474f8bc618ca073c5370922092c5e584bd0ac1039629b84ab09220354355874f01ca05ac0738ce919ca0fd422e847517e200e411f858d0479039e38785370d4e1aa407340e58e661c3c29b824b176e2f0412383af01c9087619380592362092c10e8bb118a6310c06980c70eb202ca10ed107239a46c4255875923c2213c10e8c6f018e470a427cd03018e31aa10ec3af23be1aac2c986a70ce61aa433e8537155e141c0b9884f043a12f463651e199d2031c63340e581ca0b3a8efc24b1766031c5e551cd84962ee415a8ca6a36346c418b8315192146c68e68ca88eb342fc2558491213e092c04e8759236247765d882b5189946c624890bf013a1bcc3b2872b095647746488ce5236242ea8eec24b212a3fd415a8cd323b714dc66e51d9993644fe29b9094989344fc31947598dea1d843ac8491195a31246578cb318be) (q (ReplayFast.packedGroup 6 0x3141f381ef00d2092c3538bd5072615c4114871f0ec21bd48bb809c845315cc065803900ae08a41ccc14d00c90e4e02986a90162468416e82e30d99089e8ce81ef00d21a9c0ee82cb016215c42b9822718ba31cc8b38bdd00a602ec04e86f30eca1d2485b8c68844f07bc03483e7018a0e4c5f181c30efa089a1c9c1ef00d2014c11381c317fa127c04e86f307262fca113c6a7044d0c7e01280e707320c7c8ec439998e61af4637431f8d4e0f9c1cc831f15da186c8508aee863f031489f8539093e014c0f78069063d0e6668c853723910b3e355919d03de01a412586a71776323463090b1198e44fc66082cf0072032c1cc85710fc61652387c05305290e660298c610d5202c41708cbf197609040639194859f014c0f7806917d602e404e86f30eca1d2485c42cb8d5a1aa484482dc84931aac01280e7233a07bc034867b0ce61ab43a38655217e179c16583af17e2290c37887690e1e1ccc1678009048e06841248ca0859f1aa416785ff18e60f9c8c58a92859732d462f8caf07ce08763208b04833f009407382cb0e6e0e648ce819f043a326a3a3c6a923aa450c3dd40e7804a039c196867b0ce61aac35686590e9d05062e582410032004c8ce81ef04962eec6468c2f22aa014c07082990e5e1d6c032870b029a0502073c0e7015e02b431a86ab004a45aa165c0250e8d039e012919d03de01a40738c95195a014c12383af11aa0b2c1258bc70072235c4aac18319a5235e06884af80ae0192165ccad197a1ab4354830517ea0b9c05d82cb0e661da4378809d1a06122c257895491ab32b41d78c9500a6092c5e38057197a18648ce81ef0d4e31ac1f380c511aa032c01c88d70aa612ac2b8857300ca0534114871d0eca1cac85d88f58d2e1afa3f1c0570fc5235e35386a91512092c5e380570d5634142ab8a8b0fc6164246accad197a1ab435491828e7b05c40324227844e23b4472871f08b21cf2461c6f501391ce689f8cc08e6f1ab4354830503ba1cdc1d78739118614dc637916d17f5230e35386a91512255c1f382e717b91ce635386a918c22fac66081c30a6e235a39bc6a7194a2f9c62f8cb303860f9c29b88e48733092c35386a917722eec5d98ff5075e457a073c0250d4e1ab4073873719160ebc1cc91d9095615c439c8a2906060acc6474739991a322c64b86ad0d520c142458be308ea0b9c4aa43998e6e322c1d78025191a039c02b86a70d561aa41cc8c5d019600e41f38a890a6e230c64d4737804a039c8ce81ef00d21a9c356805311aa1cdc25585710b0e256447a83af048e28a4171830314420b2c15987390eb61bdc66b8a43892643d2514c03901a2015c866823300c928863568303056632da4acc4ab0d4e15c42c3919d0d5a1aa4182848b11ea0ebc5108cbf17ee0b9c4ac895708aa2552510ca2117f210cc5f94a2189260ebc06880570d5202f423a919912aa0b9c1748c2f18fa05ac01e806491eb32bc658843319551cde029919d03de1cdc47a83af048e44fc685849301a201a466080c9013a1bc43b4870f0e660b2c17190cd213a06fc60e80dd033523d689f8cb28e6f1a9c35686a9060a122c39b83af144223d465f8d0b05ce14dc4ab4a21a27e2fea47ac6a70d5211d44aa8a9905ce14dc66047378d4e1aa45f38cb3195e14dc39b48d5804a039c02b919d0d4e1aac1cc80cb0072067c461c4ab0ae216543f1c52d00c9067e065805303de01a43a383af048e230c37887690e1e1ccc16582e3219a1f8c0df819f033603848bc48c3909e32fc6368d0b018a455a427c493013a03240638c608fc7032c86f47478d56164c3538ca518be32cc65783e70a6e15e457343998d56009435386ad091607741cc84ab0ae2165428087e287331ab418286a70d561aa42c98399075e213c29b88d715322abc544895700ee08645ee43998d56164c6528be718be32cc657847507ce15e456940e7a33a07bc034824b176e2f2c5dc8bbb00a6032424983af048e027437886f50ed21d8438787330e860b2c17182e705ca2ea45da804301ce42740668bad011e03740df819a81cf0ebc0f7824b0d4e1aac5d9874707ce12ac2b883db0b2a0e5c2808bae804b1aa401280ad03c6039c6278c51188e01b4029831b11860e6462c9141228e0b7424f8c4517b60b8c01788d501ca02f462948d588ea314a461cc470636014c628806d03c602bc05686a90c72314c2e584931186451c1708bdb04822352461cc5118a6124c05680af0c72172c623824b1762078c05080a7144202f40638bdb188600e447a88c294430c6c029916291eb08ac03248c3815e02b4461863491ab02f483148d38bfe1eea10ec5370d7a0872461c35122e91f8e35686a90916077446183af0baa234c1cb8c9718ba1f8c5f148d38d52309c61d87e317b1230e6578c5f19162f9c616847503860e5c461484f8d522fec6378d0b0fc7070c23a88d48e8f1aac2c9824b0d4e1aa47fa8bcf17962ecc2bc8aae8bab1a9c3548a291442115450e40e781ce092c3ab40e78ce6009405791070cf6179c35480e7192a342487485d5015e441c684820922f5039e01280af220e0c74339867b0bce431485f806903c602b43548747109e07fc46980e7058645048a382dd05c20774171824111ea290c6498c2b18ba46cc63a83f501c2070c01780b9001a1f8c03c4a43872e30dc6138bd90bae) (ReplayFast.packedGroup 6 0x446c0758ba9060a41241738b0312be08144a9860107562f3a167c06d109e027465f80c518d90a6606d814f0279039e12580e705520aac5df416d80660032073c02504961a9c35480e703f206f400e831d23621d5c35386a903f206f400e831d01aa423c0ca81b920c205b40cf82990d5a122c167416d856a05b218ec6a922610a6635386a9037a036400b81950372418435683270166122c24884ab187a09046568c391a062fd403586d28483090484a419f833e30ca124c24b177d05b684a824b0d5a2edc5e38baf072e1154245816c81cf092c3ab8025032a41840dc80e7056a0a648a386ad0916092214cc02501ce0ad414c82b1063a034c1a3814d19a641840a08195037247440f9819f191e050c38487610e5a417435d43938ce60c7c830867d01d6412410284af02fe142a1a3c31f095d0d160758022863f00ec18f42cf859e334a18fc6a70d5241f2167d09523a211540b68397191617fc6504299804a039c0698327056a31241a89121004a46c4669909500ae41840a0819503721ab4036845908aa329c61981f3033e05b4245911b0072323c82e872f0eb60e6437b870b013a04f406d8c01018e3062124d09519a61154619819f02d9090622a816c833f0e5c647416d872628ba0a0c05100a630aa073c1950372418412586a9176e2f1c5d98baf063607a41cb80e717aa17fc5dc832105c2007482482050f5d039e036805304961aa41938bcb23be124c04e86f30eca1cac07382990482091c1708bb881cf092c5e985d117890096125802501ce2ec41568c4c81cf0094125816d004a44bc3568249059e050415682a70606334c0cf91a301cd067e1d786a70d5232dc66e853712ae0b946404141859e0ebc1248025225e092c0cf831f02820a945df414184962eec35386ad0d522ed41818140863f092c8d18ff4833f092c5dd8bc70d561ab45ea8655033d0b3e012912f04962ee41568ca684930094155824b05522efa0b6cbc1055a332a073c34519c101c606280b917d5009603880e7004a07fc1258bb104923132012c0e700e231440368025189e31540b686bd18b105b662a9119189e30f46238053233a312c1258bb10d561ab462980c9189a060c1598c450cb2090c831816d0b9602b431940e780e231440128c4f233a312c6218c4f188e06e4073822988b24722073c06d0452039c6294229818a07a4029834681cf190c62b407180e2039a113c6990ccd0666196863881cf33a4672843519d901c61258071033207fc0738bc712aa05b606880570451039e07380250d561ab403881990caa07fc2a9820f233a07bc03482cf044e05b484a831f0e06323c66b845500a603243208a430dde1d9c3aa84bf0afe10cc668431f863e1aa454983d914790c7e3208cd682db01c40cc81ff049605b41248bb682db00948ce80e700e2066435586ad0caa07fc167849f063e089c1ca866b0cfe19ec339816d01a2060c15982370bbe42bc1d681d7071e0e9a1d6c05303de01a435686a906120b7c85682410676438c831416d84961aa45e58641075a03340b68baf072e0f3c515416d84962f2c0ff816d178a08f42c3843317990eb61258bcb0d5a1aa45d4848b08ea0f3c54f43958cf619cc2ef90af1609089e1138cb687270f3c2ea431f804a039c038819903fe0b3c3a3831f194e0d1635483af11a50c7e35586ad0caa07fc1678249033d0b3e670824b17aa09260688057030608a611b90c700c9089e35586ad0caa092c335867b0ce62eec6468cbf056631f42ef85c3198a173c31e8ac7172e47141d686b90b62087629c8666833f092c3548bb917960ebc2ff911e8333039c3ac80e7004a067c0cc86bd193619ec33986ab0d5a19442ef8d170c7e173c58283cf158d067e89f8d188333471c663414185ca255a038c0e7004a46740f780690d5208740568071192a32f46848c6b00a60f9c06291851a0a082461c86df072e286c1d786230c3632b48b2834480e3087405080ad0d56009407386ad0d52067c2a9820900e20b7417082cb028231746398c27072e089c38183cf0ca2186c515414185c6425429c919d03de01a40a083e7018a1b7c22c82290bfa06646158395044d08a6650819980a641620a0d0950a721aa46468cc722aa089c3818fe9079e2874046862102820662113d0950a721aa41c986de80e346743548747044e317462f8c73184e0e5c0384227a12a07bc03483e7018a1b7c22c91d100a2027437a87610e86089c2ff91991915089e0f78ca1196a0e5c1ed419f804a067c18f8738843b0094073919d03de01a412586a7043a2f1c64a8cbd1a1231ac02983e7018a089c8c28d0504920b3c2b882290e3e1d8437a873f013a187c85e42cf89221cca124ccbd18d6031403486a717ea077416581c3016223b42b886230ae61ee2113ccbd18d60f9c68486ab0d5a1aa465683af1522186c32a8a92843b0094073919d03de01a43538249059e0c7c113821d18ba31cc63286cd0ae2092c5d980cb00721f8c02b86730cfa1cf428646cd80a6459c35480b105ba31b417180c915390e4e2fe88f1143508768ce83e70726328433d86730d561ab432a8c970bce08721c9c0c507ce07bc03486a700a60e4c24f809d0dde1d9c38c86cd0e6608a42b8473380a61aa405882dd05c64162366c1ef00d20314029849f013a1bcc3b28749049642dc5e2439380a6)))) (q (q (ReplayFast.packedGroup 6 0x130c2a0495386560ef488b48f188da235e878847091ab372423b8ea491a737f42eb8df0909f00e404847e38ada1eee26984be8f73080407881b48f5f185424645438a863f723bec0a5014618d23b4c0f506d606d23b3c2010ecb059c0a546f38d0e094c379413d83e60e5c09e476389a6158c25f4761829614040c9475d811a07723adc32506ad1d6603583172101152e1cb80db0a9641b409e47578e06107a3aac4cb07891d1e0eb87468ea71b6c24b86008e9f016410380b28e9b059c09747498412052a3a3c163046d1d1605b802700bd1d0e1d781ef03351cee105873a8e8304c409c80ed07111c6e112807b21ce1c6a39ec70308451cee1998ffc8e7301e4086861f0dd11cde87c82248e4f1c9c08647358b7a1a1a399d0090b811cbe1ae83b08e5b0084210472b86c60eca393d0990df51c9609f915303391c8e89580788e3f094c1474719807a12ba384c0e902951b3e02f86db21321b3a383d0a3027d1c0e1fd83f90d0d1bfe19983e28def1b6c84c813e8deb09ac33e87348dcf02ec01782eb0dcd1bce14786f18b4e008a377c4c30ddb101c27146e780ce42a2072c06701c91b7e02990628daf00ec25746d583ce425a369c06b22751b4635490188d9f079c88646cd80ce461a365c31521b91aee226900c80bf013c02f419b80d2066a149c053052501f6033807c833b01a40ce41a180d2068203cc06700f1117e036845e88530154214429780a60a5a0a2c051028904fe028813e828701440a1413d80a204f222ec06d08b901ee033807a8d7312e423c45518eca154233ec7650e49187e3b286fe8c031d9c8b7454d8ece15322eac7670e9917263a2875c8b8f1d6c3b145c58ec21c7a2a7c7690a9d170e3b48722801b1b5c00645c18daa00322a8c6d10019153e367800c8a9b1b2c006454b80a646fa2a4c0e100a2424229cc047202913ee34485c2871b1a341c6438f8d1a0e3a150c05b05410f0e35483c289eb1a2c27a44f98d4e152a27bc6a70a9913ce353854e897f1a9c2a4414b80b2052a250c6890b81116e34485c888b31a242e244578d12171a1edc68b09f50f2634584f6878b1a2c27943c18d1613e21c5c68d07150e46346839087131a341c443ad8d520f221d5c6a907890e6635483c0872b1a9c2a8439388a602721a3c68d200d0d0601f823e863f016c7e9431d84962f52185c24b17990b3e1258bca8597092c5e3429984962f1214ac24b176509061258bc08447092c5e941e383f601640b1907083731b2435a419f818243aa0b5c05903f605ac0a5416d8c2a0c0a032c03900ae032c03241418b161ad2073c57109a6153a04ed05f004901c63a28752804b05b4669802502da332a012c071004a07e483d81d1211e01b40ca906102da06e40738395212a116422a809d225e456c619805103e605041538be11902303c5f78033017603920a0c0e702da32da04ec025032a41840b681b900e207e484786ad033e122c120407182da332c01280e702da092403681950372425422c8071225e0a9c8ad809d22b632dc63281f300a203141f3909b20b102760369061068e0c72038c025032a41840b681b901ce425422c824900da1aa40a0819f233a01c411180ad0142078c14a8cb70596319484386a9018a0f9c82c809d14361bcc1648765180e1c1c14c42cb8726009214ad061184e30bc06284a0844741840ca81b9233a067c0a0909508b20c7c02b86a70d5241ec0de80d901d607840658065029a30cc0f9813d0e820b3a0b6c0e7004a4184125816d178e339c65e8c39055a0acc8ce8051192a32141cb824305261cbc3ad86ed044607e4847907b17ea06fc114c06701760bac017807884470094073816d04962f1c1568c95056632141218ce7233a418461c8051072e0a4c39387670e7632f40ca81b90d5231ac06283e714360d0416482e3224232b20b6c6a70d5208a402b82ad056605b40fc80d1030606f4008806482db41840a0806d032a01c41858c9118ce32e46768c8303ce0c3c062824302da412405680af040a33ac88c90630b96173c31c8cee82db090c187806d032a06e406c80eb182600cc0b69063052a115c1d6416d8ba23392038d061028208a403681950372467484a845908b6115418e81f3075602b4050807118c2317462d839720aa41ac397875b0dee1b5c04e80bb22b2036c0b6407183e64674830814100e2446c1cc80c507ce027482c86ef05c61d9c89090cd0e3206fc111407180e20b2c1ed83e717c241621edcbeb18fa3294174802f01c90eae8308141233a0c7435386a9037a036407583ab18ba316c6008397048600cc14983ad801a429439743ab8d4e1aa40de80eb20f606fc0f9919d20c205041cc80c507ce027482c86ef05c61d9c89087190447088c0a78c0505ca301a1ccc141191a302c63e9155048641bc14c431da0c2309c6178c2903d203141f3905905c60b948908c2c845301b40ca81b920c2092c5e08bbb175e0e54188805103e643b45d9831d07ce4484171822920b10e5603681f920f607440df908f20c2092c5dd8baf21fa2ea45d6831100a207cc016839500f21b9c3b486f114862f2a1cac24b05c60b9c8908bb8868f015461b431d80da41841258bbb21da2ebc5d9805103e60f9c18e8bad01b6053c1a38205179e127483b4347849641845d7805120ea41ea18ec24b17722eec35386ad0d52) (ReplayFast.packedGroup 6 0x35243bac5450ae11dc66a38057014e027c3b8823d1a9d1dc66a380571b2614c402c8d3f096a365c2208d871a9634d40a787790ee217dc20a877497af18545eb500d848618aa6a3c437086a10cc25884b50156029c02b900d1af636948358531029a351c2b8506b886a10dc02b84331b4a10ac6c68d4b1a76403482c80ab014e027c295823d0ae241540a78d46a0c7006c007860d0c1610826a3c435086e015c2198da5085636346a58d3b20b24034053809f1a8e34c482a4d4b830213c42984d4783ce14cc06d80e1027e352c3828545237a34bc6cd4d31830e08f2697c3f508b9348e26184e28f331e643d582671001347e6908d311a3e070c6974d219a42348c0e28d469a43071c0e08d20a0c3015c6b984351af5417602b8d3b086a34d282cc05900ae351421a8d3ea0ab015c6aa84351a9d41461ea8f46a033182c2505015886e110c7a6500d80ae401c7e0844f1b29401e21b84351b4d3abe30986b49cab016421b8e5502aa3aba7fbc0ab014e01647fb8570a0030164265850c9ffb1a5c30e86be9fef134c2864d3d9aee055c69e4ff5829e34f2701cff502aa056c7014ff59c1e054471d4fd3885e362272ece5d087a395a7d5c0a7013e08f2755c3d52069396e0d681da9893444402f4be1887a396a3a8c6eb0ee91c565f083888dd7016c369c5a50bc518ae18786de8b8f1a04342825e88bf0294051863880130fdc234400588be18ac2e3875080070ebc17380050336000c0048c48800b1c5438991510dd61b4c0028078834314dc0d04c49861a3122754c0cd03a6023a752c4d507fe1a1a392c0ed00260db409746538ca61ac432b414583e605120f6c4630fc503860f680e10382053c3924e61841e0faa708c21507d5382625483ff08d5370e54d85929b6f36dc6e1881b020a23f26e1c101021221b26dbc839116a040c4f44dad80ee073a68ec6a90d693466349869e9a2f17cc1ef4d158cc60dfa688c40b1a17166c2da4d09881234162fb85b49a0707f46224d0199d233fe330860299f71a4434f44df8cc2137c2dc4cf983ba076c020809299eb16942504cef8bda33b62cc85b497cf13ec250804b17cd33ae1b78119071d33a62ab853a99cf1854046830499cb0f541f54ce18a5e2f6a66ec0fb06fd334e13d830099a309ec1c84cc78d36167c3334cc586c633061ec8c74997f03ec2724cbd866e0bca65dc26706fd32e620684e2996f182c35a4cb582120df2659c6950d4132c61ad810106f932be1ad837c995b03ec0ef4cab8a521ec2654c59b0b6d329e28b8bac994b115430145198a323132650c4550c11327e08284e4993713342794c998b4a1a1a64bc2c90c0932061b18c7487670d8c1d94c7d98fa320264ac4c31927155c7f44c918d2a0e7a63ecc7d1c2207146e14c8199023982647c68d0d693236123854c8767065c1d94c8b8aae14f2644c4d309e5321e11981dc990b145c7ed4c838be61a7a640ce09038e36da63ec1c1038636b263cc621209531d616483b098e71abc3558c6f84b609743434c6d8d0e09741e345e980d60c342f44c6b82420e42634cc690aea15ec7554c699f5615e47544c6784060ef40da4c3d81aa30f2632c4810d69318606a81ff0165317e19082f505b3093c16c4c5d83fa41fa62dc6930be21a8262cc6930d41315e2fa840b0b75315602c850e98a714a44abc4cb12ad31462938fda989f166c2dc4c4d898613921d1c33d07d10e6e1cd865f074531261738c489897011c09a4c4980f244ac89c4c47a27a01e2622c32b0165310e060805e988303d40de4c3d83fa02ca61dc05120ed30e687b9138986f091c89c4c358096008a619c24505d244e2617c07708fd30b63028c2b87960b0c1cc4c298cb61afa613c529083d309617f80cf01253076164861b1e1930662ae86230d7d304e04681e0981712ac7fb4c078b3216da602c11d0715300613d8388827303ac0da4133827200440994bfd8c361b025fdc68109412fe619583e2900f13341e247858f0a201a5fbc6a70d692fd6033806b17e7099c1784bf18cc616e25f7c60b0cb1109e036806708f9107620e8015084d2fae022848317cf0fdc20f4be386b60dea5f0c68308ad2f762ab857e97b7133427a4bd9899a0f021dac3cf07692f5e046848e97ab06b40ef4bd3882a0f025e7c5210d452f3628b86a297971a4454c4bc78a3e1a8a5e0c6c70d691f961ad83d5073d1e1634887850d451f6634084fb0942012c1fc841e8f6f09cc01147858f0a144c28d87d90f63132c27a47a3882a115a3c2c7b10fca03ec034806d00ce25542a081cd0fb219943d187848f63134c07d806900ce07343c28bc10f6e1ec40d6903d0aa613e25e2c5130b191f0e30d86068f631ec41ea87c2978301a488987b0977f145c5d74bbb88060f125dcc1ad09f12ede1ac837c976b16a40114bb38aae14fa5d8c06900da25525d7c6910d452eb6272865d0d452ea610f85828f4704ac1be87a2960b04a41e046f18b521bc2581c4cd097d2bbe0d68ad389a613e2563c34b236d2abe33486b4953f083c8964a9d8a52163254dc235045a02ca54cc5130d452a4e095838e9523047c27a4a89867a0bba521c109039928f61418388945f1a2435a4a2b8d161ad2514c24f05b52876036806714392886036806b12b1287625c847a943701a4033895f8432072a4acc59b0c11255e09584f492ab)) (q (ReplayFast.packedGroup 6 0x1c7438290db00b6356c053801700d60c541238c3b227212c41d48225036a07046a45079813e003c04782e300b6015c6ad82f71ad20c3c062834280f700b405c807aa0d7015c83b8d931a62015c83b8d930b1614a482e805717860a64835507780ae1aec6c8506b9d6e1ad238dc1c70e35418625086810781092e83a85308303092c0c0905d80ae41746c38d910882365a82ec05720ba3f4c6c6505d885e10ac02b8da0a00311046c84ff780b61a742f14fd3886a3f4a7dec42b1b1938de00b800f026e14bc097473782aa1cdc02f424b9c6e1124221824b1f713d36175807c9c6f092c0c08d359f36113c7d04c558c1633d2125c43d086e10c47d481819c6231540c08d35049638dc02b8d369a6b092c02b8437086a34ea125c057049634d26cfc6f90b921582125ce3118aa060612585530036005c00784f11b3e06042118135070e3b6676984fa9dab0b247ea4ed380b21a0433a85109ccb18741ea904a9c63015c7328ed31c6235d2769ce65086e4182732c0571ae6371e6e38f589cbb1a1472bc6790a213156125855318a9393e05480a707c533c605580a90036432c83c80248ef3015c3f887788fdb33dc2218cf084971fb4727824b0fe11b7e12386de9ca3099c1c04e4f8496363c3f64da7862a43623f8c437087a10ec7e247ed8496015c8088d9700ae1de68088da500ae40442198da08eef016c83d43938c1e1ad2167c01b001e1a2c34484228497092c3f6877900ae1ddc1678da70ef21fb41258777059e16143f8842b00ae0e4c6c68d9f89e23ada1c9c0570446015c5e886b485970e4c16547f18eee092c02b87790fda3684167c057086a10bc6c482cf1b3e35d42788eb70b0a060483b477784961fb43bc80570036003c14c8d911ae636540c085850eee11047de8d868eef092c02b8d9684971fb43bc8777049614a421884430806016400b800f1caa3edc72981810b0e04d40988ead070e06fc05f815503ce397476b424b8ef2092c0c087f11eb238c621e8f6a8fe310dc6e3424b8fda1ddc3bc8e310b0a092c00d800f0fe23ef473247f18ef21fb43bb8e310b0e161472b87f10a5202fc1258059002e003c09a81310d1a0e1c0df86b51d6e394421b8e4f1db23b4a728c0bf00b2394476a8ed983ce397275bc01b001e108c308841e9caf092c00d800f1cae3a8c2788423083e060475b4ea39d2210dc7464e579d4610dc7534e318496006c0078e571db210dc7188fa71e9a3ef627884231d6e107a7a6c18102f63a52718c58b1c613b6600d800f1f3e3d7475884f10846107c0c0858b1d6f184483b4e578fe2016400b800f017e3adc7cf8f5d1cae13c40c081e7026a04c41c381bf1cba3b6275bc437087a3f2272ec73722b91fc612580590036003c3f884f10846107c34486110d6a162c2c28e3102aa3972718ceb7086e3ac23f8c0590fe210dc7cf8e4f0b0e41aa3f8cfa71ca2161c0aa8ea68fdb1ddc3fb8e310a261fb481f87f08fdb38c43f687770ef23d343fb80571f7a41746c6842b1b413ef63fb80571a9641746bd4f4d8036003c21b8ff71e9a13c437584229c6338c43bb87f720021fc42f890869c631ddc3fb87d10a36015c71890110d4938c63bb87f70fa2146c3f6843d0d491fb63bb87f70ef2015c3f68e310fa2146c7de8d931f3a11247df4fbd80ae14c40c08e339ae640547ac4e318fda1de47188e331f7a113c7fb8f4c9f7b38cc3f68fa108863ee2719c7770fee015c82e8d969c631d543f6c7770fee1de47188fbd0fda1fdc02b87d10a36420402b8d4b1c653ef63bb87f70ef242443e8851b1f7a352c7ac4fbd8fee3efc7de85f10fe142463bb87790fee38c43f6c4150fda17dc843508f8cbe0df2843c77707be1fda718c0570036003c20f84f1210e38c46c78d90a10f006c007841f09e2015c840cd8f1b2538c602b86ba9b1f363c226844f1f7d363e7da84511f711de602b87791a6b34d46c78e30a0eb132c1e0505d8be241723bcc779086e38de21e8e36a0bb17dc3f886eb0fd91de602b905d1a6d1dde2b984bd0afa15cc05580a700b2144c29085150fbe143c2b88bdb097a1ddc29085150a4616043ef8779023e41d23bbc4bd0af91d463bc86a3207e1a9434787770bee1d4283fc5a509f541f634086750a1941ee02b82baa0ef005c0078c8f026941d63c482190f89400634e90009fef3fdc6a590719f7210c47d44ff788a2112421e90709f7b3ef434e8ff6a0e33ed46a58f9a8bcb179433a85e09a63029c04f8d309f57114421d8f5e9e9b399422484311ebd39967a6843d1ead39567ac8d4788623d4225ec0571a8e12f4719cd731b8f113c7af47718ee239940e28dc68ee3071c0e08dba897b1dc4221844d1a8e016425e814d1c663eac72a8d4b1c9e41ae0aa8ea29c6712f43b8844f1a8e016471981511cb138ce6a387711b1f113c71944bd8ee2351c25e8d8f20d6113c22680591cb23efc71981870052036c3678eb2a0d7113c226906a97a7132c5e946eb8d3a1baa837c6910d7d363e3b8844f089a351c6c7906b8d4a1de26c7c1811f7d1dc66a380570ee2144c29085150a4615ec3ef87791a9e05e43d847719a8e015c6ca8d8f096212f46c98771029a06040c38d351a9e015c02c8d3f03ce036c02d8d5b015602a40538c3b062a0c6c6b18d7f0ae20f8429983bd01c235226c7c0570156029c03680691b1e) (q (ReplayFast.packedGroup 6 0xc846fd8dfd05b6173c12e85e10f091fb6033806d00d236f410282bb00ae194c3cec4ab065a02ca3c6c06d00ce379c6ec8dc907ce1e743c647cd8c621dac2398093002600e402187cb85b60c8415d47c18eca1dbc3b587a508e601a403584a708d611b4010801507ee0ffc2a287c11cd239ac2158e6e8f93167c30447c180d2019c31882df05b6028c195832d01260f0c6df8dbb1b6a19e42eb85e70f091e9e3b587a508e61e563ca861700da019c03582f108fa182413084030b2e11623d2c6130c1e1e8651087fe8f27202c30787928edf1dbc3b24791881a1e423b7c76f0ed51e7613387c08ef319e41cc477581f60e023b9c1ad0e0d1dae036806b0ed6182c30887cb0f861f323b5c76b0f9218343ff87fb0edb01b403587c28ed72fd43b686150ed51db651087928ed728843e547658eca01b4033876b0eda1e9a3b7c06d00ce1db625b847a8d4b17cc35247658f3a18443b2476b8c161d963d28a210f411d4e34185e28ea30dac1e1474b881a313a3a3c1090a3620f239bc8190a36208238ec5f50bde17e45cc471b886e1b62386c5a50bb916162c290108d7716146d086bb1b4916163f88d8e804f009c2c24143a0da050a385c0cb109d1c1e26684f88e0b081409c40e5817a126407246d58d0e1c0c319c5ad00450f961e383e48c6309548104585816e311c02f456183f603343a344b3894e1dd21c9c6c707250b3e0148c42852b03a43b2424d8d3a17720c0c20707c5050612682a0818718c4058863280f70d6c333404d80b2013402b807b20b2350203dc0c3009a016421b8be0809b030c03d8431086e10f40268fa880f74174026c04d00f61584718818101f6015c0a084b302a20a546a88cab1a610a5614a82cf00ae3adc35a85310b16354214ac05719e20a52259c07b0ac2144c3a8414180f615842898181029e1d42026c07b0ac2060400d800f0282053c2598773184e06040a0814f00f612cc3b580c703ce030c21a84371c62016c02b84730b0a34b46af84831b361b546b6804d00660abc6ac46d5829e125414c404d81860fd402b8437086a016c6af8181029e01ec3b580db1c6201346b682af0ede356412185c1201204f41f44585805a1c6a0a0c585018610d421b82cf0ac238c402b86d519e21c14696848502811c162b08e31018610d421b82cf00ae006c00784211a5a33c404f800f0126184c0a046d5886e41522c2c5850ac2030c71884371a6241522c2c1810186158403d858501f632aa2c2c2cf086e006c055806f0b0a432c007841f0a6241542c58c648b0b006c007841f1d6e122a03dc5610a5a030c0c08e310ac2161403d86d5086a061c289905509661a943fb46d5830e053406d805b00ae36646ae8d5109360fd40f3813f0e1a1d2c21485d11b410a6606d829880f71b542b0801b001e01ec295841e80f7158436a85851c62061c0a6818101b6015c23984830e0a1c1c6a881e700f51c1e0c0802d0b0a15847188187029a02f482a81e709661c6a382c5850186015c69584351a590a6618784b080f7071c14c807a8def19bc371c6690a2112c60f384b08bd344e48a885e88dab161482e458780ce01b46e64585818606042b08e31030e05342c28437087a3ae22c2c0db0b0915863bc80c28963031461d44978a5e08da14cc7070dd107d60f380db027d030e2588dc70186363c25840c3830212c424b81870532016c2b0815101b61dac69885870186113c7788f2d1f6e067c0fa86f68187054402d804d1de63ee47978fc1061e030c0cf81f50ea5158602c85608d9f0cf41f742998daa1b3c14c46d58daa1b6669a844308923ee236ac0a9013e006c007906306ae185430984208533363c02b82990283050469846cf859e1fb224bc4b1092e3ab42278eb28ac3394c2278e58892f1b3c25984b1089e125c0c080bf0052158436a44b38ae612ca36ac0591cb11b3e258818100b2394c2e4c0db02b6161605f80290d9d125e258818102b602fc053809f00b6016400b800f037e071c0e084971de2394c6f98e7d03ce023c0da82e30752161487082f71dae3c4c8ae8243062a30e22c2c017014e06d41d480591ca6016c7788f2d0db2067c37186db1f0a43ec6338c371e25125e2588059089e3964258844f00b63bcc0c081bf0962113c2e481c71bea029c00b81b70962060404f800f0122023c36a90e105ee113c22184970e0a120c7d98edb1e2a01b42c24705889e110c7d04497892e124c7d984830a8a3e7a36ac1e7002e029c0da844f02b602fc36c870b0e0a1b542498fb28e171b6404f800f0122079c221815b017e120c3718e4f1ef11c16035806d1e220ef43718f828db3005c187831b062a3ca46338efe8dab079c0ad80bf0052013482945c9838239fa2c2c3150da915860f38736897b079c05f87368963015c0c08d7320ee364c8358d4f096236442b9805700b234fc0f380db029e04fc851871d0e1a17245e18299014e027c00b800f018e08940df81c70382349c6a48091011e06dc30a85330d6a16146ca84970ac112c602b80591a7e06046b9906b1a9e079c06d814f027e428c38e8d91018e12cc11281bf038e12c469344b38af212f2258c0c700ae016469f81e701b6053c09f870b0db2402402d8d5b013e0134007808f05c612c46b1907905ee12ec2598d690eda0c3c46144b1818e015c02c8d3f03ce036c0a7813f2146) (ReplayFast.packedGroup 6 0x1f4401180850b26123c06a8d909b2b10642474d9386a6123c6c8c04b0611363e13083809adb25643e18b849ad32e0c5c88d659a2e2e3a6b1c9590c122d144868663196926f62f88b808eef449c55c47358eee1cd44de4d5f82120e026aec2191ab70f3c1f54d359a6a13926acd127157d352613f845a9a5725643e18b528ffb25643e187fc9907145c64147878816313a39ac78718ce123c2a384650d4e34ac39a86751a8309fc27d4d358cc21822639c68f142a410c50b47358d5e31cc17080a90642008c18480f50e69236e89388da9a63085c42b4d2d865a194a695cc67084534a68938acc8af338a470785791c551e1e16a81b3091e119469487868fdb04242744787891e118c23287ec8f031e044ac87869a5310643edc04d00451f563ed89590fa91fb6211800f00961fb43e84d278bea3442692c4bb0b0530e610c81c8937b26f46338c389a030cb43284cf1821208647074c698212086470c4c678026004417080ad0369316605180a105c200740da4c398d4e28bc61c4c4781d604da621c219161930f612e84fa98731ddc24784650845230e46188ba986f0edc3d3c7a713a126f63bb854708c6119435381b305aa1ad43bf87d100462366247804b0fdb0d3c184477f8cd21fb23bbc19508c61194161806f0906022c04287770efe1f4446c89bd222626c246ccc371486236261bd1271545236689388d8984b27f44ac8a008fa30b4c0d880b28eff1e7c3bf8a430fa11dde17c806f0eee116c0ca82c308a630944ac88fd12be2b7a613d1270f862aaa612c90117eb257c5714be18656319c10180170165274e8938aa8909f27a44ac89ec8eef0be422d806f109e1dda46ec4e511a719941be48c3a24e1f0c46f48bba24e2372427c1950586114c4278a43224e23744ac88da909f0654161845305a606c4059884f148625643c0484f94861e1a405cbaf16151fb602c85108f430cb431a477785ee01bc2a381950d4e0b0c2298777003a06cc170832d0ca61e843e0895f0f8622ea3e0c7c313a51e8645c89d104321e823c6c5130f1a15d42bd8c6909c2386a3c6c78d1f4e15dc75347a1839622e21dbc6090cc6166c1db89be8eef0bdc3bb87a10ca61b223d3c3b513811e8632a82c308a61e843ca8fdb19f626cc2f989b88f43145c3ca477785ee0be419691030d5e1dda3caca190f86285a3c9ccfb13a91e362708e350aee385a3bbc6390eee008c34e8c6e8ec308642c14005893e0012001c3110005082610487608eb307bc3ac47858bd631623b7c40919dd152e0f9854a8ed700bc7a64767887a3f4a3b2c61b1a0106860f881a08d9b0c9461e44b3840a12ca32bc58b1a61192e10586fe8bc303c43b34587816e1b322a1c36b0731109e102854286530ca47f242dd812201143d340958c1e183401e82dd014a025404987d3002a11ba16ec60f0c1a00f4236846b0fa6005404b403d8f261f3404940018ede1d943b584730cae00043ca86130f410006000806900ce01b42138dbd00d637542f08df90c1e18c42c3803d01620b741de8de70c961af46fe464b80da019c3168dfb0f0a17446f8403d8002109c01e8067000201ac03684271baa183c318860b00d236f43b280a305b60b7412783bd1b960d543f6403d80ce01b46fb8df100ce01ac0368dd50c1e18c430587650c96372c127828f007a10dc694464b8b0e01b403384371a52015c32588d30bca1e12325c60b0c1e01a4033806d1b7a01ac6ea864b1fce0cb41de80b303f21e32213c7650ede195c3b584730f82109c3ca47ff88da11ac26687fb87ee0f023ebc46d08d600841fe8bb905bd109e213800100ce01ac6eb87650ed611cc3eb84a91ba610dc69287ef1b9d1fc621083c48fdf0ad432947d780ce01ac6eb846b07ee37442158dd28f9b004c00a87a585b602c423544278eca1dbc3e086310cae1e9419684268f4b18c43b5847305b6008423584a9084f01b403585e50f921e12000c7650ede178432b876b08e6109c3d2879500021ac40668593019e195c3d2806d00d6182c3e68f191e2e3a142bc8a210fdd1f36051863105b60b7412787cc813719842a040018cae1e943b584730126010401c8095037e0264000809b00d201b4033806b0fae3c647368d651c4a074c742815b00be1b842e282250af211ea3ebc4730126004c31882db064211cc049803900860aea213c7650ede178432b876b08e61f5c052846d08d6008400a83f707fa13e43d28793012e07541e087950eca1dac23980970c160a3c21347d78cae1dac23987c121a202540498013002a010c3d3846b01620b6c21387948fa706b43c8c4f90d0a0f1a213c76b0d6201a4035860b084e1e447338ec71d8a074c2c98e810af21fbc20687d28f231e4420387d68f23099c3c847c18f4a195e033806b0cad1e9e00a804117b211ba3c9c0a3014a0b6c010846a8bc31dbc3b2806700d6178432bc80b0f26182c5f987fa8bc31d943b787a70f821784036806b00ce37543b587a508e6195c0678c251e2e434401c8f0f0886359232bc06b00da1ac432b86190c0d17863e087650ede1e9c3d286310bc2028c16d82dd049e0d543e6c60b00d201b403387cd1b7a372c1de87ed8f1a034415d47cd81960aea2f0c7650ede1e9431887c10f4e182c03680670f9a17843f6824f051e37ec01e804b1a5211246f745e180ce01b431885870c96))))) (q (q (q (ReplayFast.packedGroup 6 0x2b1448c892707be17ac2f2891e958b114c6b48acd157e0f7c2f585e515892ad655a89091682385e08482c49bfb12a419687308137026c30449bf801e05d44df8df393820b84058847111af0ffc46b4d01864234024e0c25d049e13ea4dfc2c308a6213c4e08959076e26fc4fa8197116927064e089f9117235a60cb89548e630b84010847082eb0b4c0ba87310586114c6b48df31bee37ee34885f90d4137e61f583d514b137de3e18b5e9be7364c161845316ba1f246f98b589bb314b42834d699bb205d400787311baa0b5416184531ad21f0c608cc11124d37d61ea8a829be716941264d6988a62e9c5bf8929098604243e48ba509ca204628988110b4a1cd428e88970a1e051c34e8d69004537660ba82c308a637644f68df18f8627ba6ecc17508a60b0c3ca8dd58a362eba6e7cbcd121d35b633284e49ad30ff46b64d178a261392641c1090c12165c330866306fe139c130840308ad30460848dd291af0fdc25048898a2e1f567ed89b68e6305d4169800f0586114c64188890f86373c3ea8dd512b234ac5b881090e6237644454889990637c46f98d691bea345c46b8b6f18221cc433c88890a5a143c0a4814707c606dc1e14c1196de1cc4444852d0a1e141c0a48c109beb2e745be89270986042420584e69be7285c68b8a089be328545ae8b7b1b222e9c39888931bb314b42878149028e06040db83c30d0a19e42834d93895218d26b6cd9309c9320e6ec8d6d19062d746b4cb5f1a2e2d42641cd691b9637c44938c83123137c60848def0a2e31343528b6e9bdf366c5be4dd98f4237626f3c76513f5376650b8a09142a28044f68c838d22320a6ebc9590c12247432d8bcc9bab256448d45f38be61a8434a8a589ba732bc5414dd1832a30e26e7c9591415373664288ac9b7f08640e74d6d9ada36fc6954dcb9b362dea6e4c4c309cd371e1ac83c29b7f1f0c4ac8d9b16e136ee6dd8b5c9b7b0c7c15c4dbb8c3a2d5a6c8c92502122d72678c61b0c422d62648c14b0a2105d6611817499170d4432a4c4780460dcc61ec4d70d0d30463428fdd1821308e25486bb86a2194a2c2c5850d7530461f183c282eb0d440ba46e38dc62e4246bc109123105d6007847107ee0ffc250800f02ea0be446b48d996be2d44405c5f707bd1b8e2ab8b7c82eb003c2388c1107fa006c1698309010a02cc0ba8d0303f6395c1e1417588a6003c238801b07fa0ffc1fb801f002a04dc60886a906120b4c04280b311b20b0c0ba83cb07721d3c371880b1846256461e8b45121a1e9c5344c3d99e22cf452a8bab8aae3aaa405c80b1756309e5a4891118371e9c5364bab975640bc4804bab9922249c61e88cc8dc70b0c60d8d910dc61a1c5d58c27117a22b44588c3d8f1a3f6a613c2c30432256434e89f50332281c2ab86211d81306e4f689f911722744500878d15eb155c106c2190afd05d616183c3041a0d6409d8c3d15ea308c4ac8175168a2d8c4868b8702121cc40a4887c82eb05d447e8b3d183629520bac13b0f1a322c1d3817518d2309a611cd6318461e346234d9b898633a2623c959146e3f6c5804af590162bd45a4891116ce2e4408487310292220257acaf514b22d0460d890095eb04ec6238149074d202e5718b0b15ea145c4054c3d9ab230f46c84d938a26141a61ec959187936464ac89cc9ab327e445c89d11402306c4db48d98d521b1c60b86b51a062362678c78d19221f0448e4c918212086470a8e130856385a645ccf1184f247461388c8988f33c44938c27119930f650689b3184f0f546484c1186a23042611cae312b22b7a60dc55704320f5474f4c11801e11c41df83ff07fa1aa46084c178d8e164a608c6590d5e1a1c329869d03312f862618c8a975725644fe48d98ce20f0a007c8d9001d2b2e1958dc2945f093c14587fc93a725643e18ac09387256456148d988ca118c0468aef11b2077c0ee84f909b6270c184824f008e1ff24e1c8db0642035417091bb002608ac09a48d995de118c23281ab034e023446c830911b60d3c8dd48db803202a417048d9849e09f43fe48c3815a08f2007c00f15a522ee30d906e90130f3c5614805849e115a3d0c9590f411ff617080a900451f564ac87c3173d1f067ed88c88f4f042465747a18c0e186c50547358832016e1458456801f0b0c22981950e6a003c363805b0f4e1f0461387a111851f0616187c104fe1f541848321187a0b823f6ce271c5a1af471547d58906116a3e0cd290f82345c6ac47c1a24e2b2a3d3c45305861e9c3e087c30586270a02dc2d50366118c232804d00b51e8608486090eff198c1be405b8fa2008c04288d8801f1dfc0078c67188e1a9c22982c3032a118c6cd8c5917c21e8402d86b48f0324a40848b6080b71a243c0895911b6016c0848c268f0322ec02d810913a5016e60d8c110d7a308a007c77f08c6119435382c308a61ad43c087a1001e0b540d98d90801f1a2400787d5188e016a3c0c6a70d6a0b540d9877f08c611942c68781013e02146c980228f03144c34482c308a61f4402b8e370faa1e043f68109182e10c45d5405b80b619b433485e70d121ff43c08809100a042430e8c228eff065435382c308a61dfc5178c3693870ed44e14db58c3a412a6cdcc590b2607e40da801d002e0b848dd8d009b3307e4059477f8a8e118c23286a703660b5435a877f1b23) (ReplayFast.packedGroup 6 0xb447128907186e1ec4287812f02ca1612712c2d1186e37cc16a81f7011a37dc6988bd69bef3f641e284f507ee356608b80229a630fdc27880231a5306a40ef4c738c12165c2504af585aa37cc61b8fd9082a0f141698af483ef0b541688df3186e3f640fb4c67842e160a62cc023025e1fea612cd3111d128be290852710f907de16881f705aa28bc16982d5186e2bd66f9852b184a2bd2625c113004530de20b808b091d2bd60978af4984b007c1b9847107862c1605783e295eb0f041fb802306e603e40c083c29577249c5858b7d15ea2e42517cdf3078a13d420b83f7004603a428441f785aa0b446f987fd1fb20b4434586a90d6a28bc0fb4345878a13d41fb8344945f07e451781b70b1603ac27a41f783ee1a2c35486b50d9214a42c741f785a21ff41de868b0d521ad416a82d31be60b0c36387ed03ee28be0fc823b138706dc052801f08e107de34586b50d8e1ff46f981f7138603ac097802307ee14ac1e249c388a625643fe8df309ea0f041fb802301e2144c288852b0d1e0e9c4e189d3970e3f6c53449c38d462dcc53c8b010aae41423f6c2d5082a0f040758e2d004507de34586b50d8e1ff40fb83c5078203ac2bcc52b025d07de3fe81951be6114c23982e307ee120c2388023095203ac07884f51ab2144434e852b074e0a840fb8911110204043f641f79386274c10c85791d063a247488e991b823a540838053063607dc07249d3976624224e1cbb315d91ff600880150f4343bc0db43b78bea16ea168c4cd08ca118c27c8c4b11b60edc04681ab034e1ddc3fe824f05a20c2405980d501a6304c5eb879589e216123bbc41716090ede26684f91896119463383b7082a0f0407587fd145e097422b43b78eee133427c8c4b076e065416184530f2a1ddc26684f91896319c1db819508ca1a9c34582c308a606d43fe81f918de1a3c3d08d2915762a642c7479581d613d428987950f43449c4e94795975e34a23bbc3b7099a13e46258c67032a119435382c308a61e5461b8415078a0f0429787768f2b319c16184530f421ff407584f50a262ebc3ca47a18d160b0c12e824f18de1e8c61287a1142e1484639477781d604ba1dbc4cd09f2312c2318c5911b60edc00e81af05c246ec69643b78d4e1a2c26684f91896319c0ca84650586114c3fe825d049e31bc3d1868f157e1b1c1db8abb12b21ddc5e79127138534ae5c8880b17052aee694912715750ede22983b71a552afe3458bf695772afc55d8bc78bee2f1a695ca171a2f28044db8cbf8a423f6a625c46308ca01343e84bc78a4233ea55ac0fb18711f460d982d50fa2008c04289bf882e123a0bac0af0295026e0a4850e801f003c0ba808d01361cc448381bd03be07744df816302f6143a4dfcc4b026a0c240099130920f007400f82e1102302c42384731815a02bc398473581f60b122f9c01f002a04d204dc175001e37cc161845305aa26fc2f9809b0e6a34ac68b8e250f863b1c43947359baa026e1618453013637dc5b0409b8be6241c16a86a91be60b0c229809b0d12345c35a8e25156a130c3e187c9112e2e9408285a510221cd45e382350b1612bc2c24ab58f862dfa04dc5f3120e02341618453156a1824331809b032a39b25e3c4c3197e304a554c35b06fd17ce16a8df315522f1c2f98b511a2e38944388ec78d223b1629386a28be717cc5ae4bc79baa2aa243bc8770d222f1a6b2cd6517053a7e7ed8a749cfb3f6c5404c9f993e2252712c2331826046c0878e250045345e16a808d1a2d38b61ff84a09be7006c6f94aa996fa2d7c261808d08a62aa25b3c4d5004526fe007817505aa0b0c2298e1b1c5a2d9c4df8e7d1d3e3a9c75b8ac516893ade3488bce9d4f0b0c4ac4e9f8d2238b422987c91b36256435185131d023a16363858c9d032e04289869d1cff141c340824c9cfb114c73e895916a939f6716845312b2114c6cd8ac5170d39be7558a78937f38b416a8e1b0586114c73789bf12b22cf24dfc691137e0b0c2298959179a2d8a737c4531cd325645b94b67801e05d4716808d120e114c5b38e691cde2b145a44e6f976633a40ca86651cdb077c07d837c9cd338b45628e689cd706544aa4e699baa130c2298ce91721399e7558a8296cf38b45a08b7d0d222f344df8b669cb30d441844de79432379c5024e538d3238de1ea86c09c6b08ac0594e319b362812716c4a908e238961fb8bd69be308c409a490785aa0b0c22989071c3638943ca8dd51be138ae35486890371389622989f913da130c3ca8bd70806146c2714e1b8d521a2435a808d0d8e345e5eb84111a2e37ce05584709a2f104420c84710046029405781a903be0774087823c920f0b0c2298907109d2b16363864e920f114c161890709860234554c955032a077c07d84e708062f5a4dfc6c71915241e4fc895913e905d600781750586114c4df890715522b146f98d169bfb1a742834d698d3a179a68bc9590f862d4c48d8d6915812b1616184531be62ad64ac87c316e12aa60078175137e0b0c554800f02ea2ad44df49078586114c6f98ac512b2241c68b8aa51c3623f268bcdf3158a114c1618959120e37f48948d170f92179448b4d1788a60b0c4ac81091ad2130c2298d9b15722ac63638d170b19241e59e89071c2e2ac2562c2c3156a2aa65628aa91202386e0cb9126958b37cc55a8dfd2252)) (q (ReplayFast.packedGroup 6 0x27344ee893700ee41bc4af81cb13fa2e261078c16909f06544af47d79d06256430389dd126e27f430c80770d8e431417747a59fd613e22a3c5750f4a3d342a3884f0fae2bbc48047d78586114c4ac803d11fa2b7c3eb81ad03ba02c410783eb079640aa427c5470aea1e947a682c3109e2e2431882c308a6375a427c4530aea0b0c3d28f4d0a8e213a5c4c97f162a2e245a84dd792b21f243038b4f0c3217926d6cbe311992a7e0d68d1d0cde13e233bcbbf1219151e2ba87a51e9a00f431882c308a62a7c2a38677124e2cdc5ce81ad03be103427c80fb0982139a33bc9590c12181c48e85970b3e18640d6867717312abe11981348a8f2a7c2ba87a51e9a18c41618453155e2bbc2a389191fce1e1482a891e8a8f114c1618dd70a8e2eba557c453155e34d657788b8955f181c30489590c32165c45a8fdd035a19de2f3867709f12a7e2ba87a51e9a0b0c2298aaf153e2c2c4ac8b00953f15d455787a51e9a0b0c2298f83153e34d2680cd0105b534d64d28b3717122e7254fd0af02120b0c2298959170e36b43638a9f1a6942be22982c312b2042410c8dad933a36b45974b8984ce01dc1784aaf88a615d416187a51e9a3a0c0df8aaf02122eb42a3c51305861aa42298ad30a8e42bc28386690d3a1ad43638b830f0a2e22857cd630d8e1ad43348506955f114c1618e830c621aa485689590c0e18244fe8fdd0c32165c3638aaf0bcd1e9600e801f0f493a0e6538e83215b24ec50489e1081a3e9e03b847c9e9b1f3446b846b13824012741cca71f4d395e85783e291130d6c84045758aea3a0c7a68889215e42b472b90b116bd395e7418f4d0aea222485790ad1cae42c44824e579d063d342ba8889215e114c85e90c715ca424472b8b4ca18f3d3485790ad21631a4485886a2a18b0cdc32850918432414c1f78359066e42441bd50bf8432339285ec9c9217a279c83586690cda1a244f490650c3218842ee89eaa17b086467289aca177426c1bf50b986a20c0a85bc337060542ce6578a709a333f6c4d989b50bd63462858c5130ef115d67418f4d111242bc2ba8e57a0d61e4433881b11dfd15d644485748ef3395c28383e30ef115d678c8574a15f028c058834b08d60c1400a8090a15b1a142a383c6a157098422d4f1986a23c62854c621139d42963108e52a0a708641e38399032a0f2c4af83ed00de0cdc182457591123a0c7a684530aea414c5c18911164a2804850c40d2041426e33284e6a0a7414c5c3909b1651414e850890d175e144c3c29053121d4286850810907020df41308359060e0f1c0378195148542864fe909b13b515d67418f4d08a642845df8b9d142e2cdc4938b0b0212103423c84e90aea399a850c8891d063d342298bbf2142247484d88f8a1434284580909b15b5428610c90a1021230e40e7819500de0eac18283cb213d428650689e32137103423e909b189d427e19b83ec95af2b546a08ad6a137098484bc06f060d42561a8909184c20c0a81fc9dd13be3506310906498230ffc5f34bcd8952193a444ce8305aa22245e6868920d60b0c82e906d18222d7c5a48b570a4240fa608c45318221f245ad4c1188a61f243048b470cb62f3a5e6c8891d063d346a08bcd1baa3042653c109194d421e5df8910a10309841bd507b82122b645929079a0de30e25e6ca170d221a248358bcd140141de160870b061141be0ca8ad2a0db169427d84a105160fdc802846aa0d71b1c68e4d419a822222831c4a90ca9350616184530c12165c6a0505d89b606cc27c4a4b995e292a82cc919021232bc53a50558a26414e2698dfca0a301bc18450098f0a283a7eeca090f92281a444c2c308a6134c4448fdd12b22d7c34886a30d42144c2f585070d3a2d5a7eecb510f922d3c304869d0cb6141c28986a316a92226269888905863a0c7a684531fba25647f385130a0e19a468e86c72012103481089272087145c48850218212404646984e6a0132cdc28b8b249fcf25647f3840d09d204245d789269fcf2cdc7f288f69fbb134c44482c31d063d3422986ed0a26141c334869d1a3a1b1c7ee8b9d0a2e2e0a7eecfdd0f9204245cc8ca717011bb67f386ed173a3f9448c46ed8c1219843764fe7965e23cc7f2c10917593f766eb890c9fa712d423c4fb7896a160a444c45305863e0c44486c71a3a19bc33485070a263e9c5048fb38bee33ea444c45305863e0c4278fa7111228027d3c6070c12256430c85970b3e09345034f9f8d0a0f0a7c1ca0d12b2285a7a6c1ad09f21e4433784db07fa0b5468e846b0d8e02940579005010e077c0ee811b04793cbe25486389e53102c4744f1984fe0c0a788d0e108b5395e72b8f109e2f0f5436149e593ca27244d689e713e23c562ab83d520791bfe74186ff015e11c41fe800f1e2a395e10182071cae0f1a78ac0af08e20ff4788c399075619e410085108dff003c78883ab0dfe0f8c1a586529e23003c74181b7003e0dcc238839901620f8a787c203036d3b6e5638e9504ee0c0a741c00f0f2206c474180a91db63bfe1f183989de70d441824edb8f2201642a38e569d07003c2318791036206cc2328e829d2b2b1c011808b06093a0e5638303060a022c13780229c5b1b2468e49c38142270a483c1e30a1d0b461688e251c5a241c61b8df3099614ac62c812f049e41d42418e589cdb086410a887c9c5b) (q (ReplayFast.packedGroup 6 0x151c33b8d030f3e22cc83cc6c70b1a41e460b48b38aea151c68188b3177e22f2681d05d08c606b43e984f90d021a1436883c308ae0cac241841905b6077404180191a0542ae34186d08f3f1e7c60b86c70b1a06fc83ccf2915a614b40d882369e53035432c4ea784c213ea3cfc79f1e522be433b879f1d4e04247948453161614542728feb0cca2c1c85e837e9e533a9c084879f2166042483c4ea78a8e1e7c33b905d0d52285c23284531fd61a243d58a1309a6169483f869d0942094c20c80228f3f19dc3cf8109118f146c3dbc4e509d2199420190ab06fd1e7e2a3905d0cee11945df879f0a3633ec2f889ff20fe0a143db47d7a0fe128420c87b68f071a0c25046778fae19dc3c186c7153e114c48e89270d8e375a3c1c6770fae15d43c18b0b1602114c4638b01117a22ac1338f29189d1e0e33b87d70f062bbc49347838cee1f5c2ba84530f06231c753508794e243344ca4ea7917a43dc4554df197c623423c1caef0f0522b61e586c28f0722d4486878311920d6c34c83d519ca394c1cf837d07d2087c312862301b612c233bc7d70cee22b46e6c6c71a6b2f2c2c648ad95de421a450c4531bad19de45687d70aea114c33b86c70b1a144c54f8dd70f8119de22986771142231e75387d291432ebc28b88a1219a231a33bcaef0ced22b63eb8d350fae1aa42298df11b9a1b1c2c68513115a06b43d248ad9fb622b26e6c59b0c120b0c3e98dcd116537c657788b49ba3033c3294083810607746f881de8faf15d43eb8dd121be43e287dc2671abd43e608490f5973a39444d250df82122eb42898e851837329c60d4d6d9ada0dfa6e8c5750fae114c86f90f512b2419416186190c9e04246e890f784ce1e1a87ac10921e332bc53c50ef87960eb286fc5750fae437c87290ed82123ecc5e28baca1bf04243638fb3195e394465389469f6704245d68517195e29a23ebc7d7135328244d48a169d07083c1f749a98a363eca3ebc45313521f5c86f8e82a1d70cb41cc50dfa1ca2752858cfdb13693a0e22989cd0faf375c3eb4c858c42284a3ebc9b30fae394a4d4c6c71d0626a44e58c8513a92ace1aa8ab29d07114c858895920ca0b0c3c881951d0626ec49e8a0507aa437a741ce8321d60f544d850eb8a2e086435e857e9d073a0c86f89b121d3146c7ed50e58bee3442871c4030bee342a86fc21912be0b9c1f650b1941a2efc4fe505592fe373e52c90cd16a11bf652e90cd13051a6e34d86fc91c732bc4a4484f8c32180a2bdc077080e11f22a3c5470fa615ec42788b11202114c7f588ff11c623f446b846b0952431a471c45312023fac47f90650c32179414888e320aa2312427c57b0aea114c427897f162a01dc6e788d708d612a48638b5716be1a4c86f4dcf8aea15ec427897f162a01dc2298b51197b102423e484f8af6151c2ba8453197a235c23584a9218e373c7f58b1300ee2f3457086c70f22213c5a34dcf9fd625f265ec57b0aea114c6e789f108a6260c5aa826720ca186458c80771979373e6e7869121622c46588807721bf11f435184450d412c46588826721bb0dec1ad8a40a1633fac4bd897d20ca18642f2895d128b0a444a2905586b64072179d06505e61864821c3370ca5373e4eb89e9115f166c684457b8a8e1f4c2ba857b115e373c47b88a70bd6246446b846b0952431c48f89270d26249c5e686c720861a8a2f5c267081a249c2dd85eb0b72247c330905509c5373e2a387d30af6114c85888d708d612a48638dcf21b33fac4914dcf88a62f3436386911fd6373a858c5750a8e1f4c2bd88af08a642c486c88aaa1b70d6c11350d988a623e437a891ca1631f4c86290b0a19b099c5f150c591e61bd47f58baf20aa245a479c8f304ce39445d784e1189d42c63e988a3175e145c6eb86c7114122be2298899117222bc83dc8d708d612a48638feb116d22be22988b9115e22d437ac40d12b211f4174874a8af7151c2ba857b0dea42c446b846b20f62cdc86689a4a0f743145e686c70f2241ec0ca8077148543165e68ca70d8e2642858c5750af61bd42298109127642c403b8caf08fa103453a50b19ca22cb249dc109195e253237ac453127642b48588a168af7151c2ba86f50af6235c23584a9218e114c86290c9219a434e7f589a0a1933fac59950c58952431c86290c9219b01dc52181950f2143262298feb179a1b1c6538b22a18f41fc2f282a30ca543162298feb179a1b1c0848ca70702263c85ec26120fd15ee37a85470aea375485e810908a6431486380771bae290c23d81cf032a083c27c8593098213942bd8b86a18f394459750c582121b1c3c88195148601dc56d8c39165142f60848dd108a6375c4ce4dd18d8e1e444ca8dd112d1426e03b906f14853d361ef838106fa16cc84d46f58a8e15d437a88d708d63d345e686c713c624f44ea8791140a01dc4274f4d9e9a42c634486a908a61ad436390b100ee11f420184a108b638241308cbd997a194a858c9db0a2e42be7ed89aa9e9b1a247a64c998d3a32627f5c59f0c42180a7a6c6a90d6a1b1c741c9350a2e3f6c4954dd7a0ca1f5e30c864e8deb1bd42ba8453141a278c206847d00ee24f203ac07512b11bd62ba84530fae0ea46eb8e8300eb1034832831908fa1d2c03b8075048a1bd4619467d8cfa09aa741cdd708a6419430c864f0d8e276c28b8fb29baf) (ReplayFast.packedGroup 6 0x2bca35bc4c3135222742cd906512b20b0c29d89550d6e06543eb86669353130c3488d9b1392166c7a689a9175d27265d78feb1d0218644d5ce5314d1137622984dd13162274133898997c6299a26ec6911312166c7a68baf09ba26a6333899989c20de46274989977e2d8a3efc9891c62130c3488d9b13fa166c304866705860d643ef498993e62efc4fd497b9266130c4bd8d9b126a1bd44ed497b93ba324c4fe493393ea276437a893292bb25540ca894387c640aa498c359073124be00088fd184611b247ec6ff001e1e361a88ce685eb000417a878d11ae11c425490c7015e02940df8bcd0d8e08ec47e81091836374a47ec9f913a2280450782190aae3ac475f85cd1d81238e6cd8a628f1b0bd4000878d11c626a2479c2671c42387c1bf8665085a1392471c10908a6238c5be84c31bde2ac45c848e38212114c47988e31ca223ee4c48d9b132123ce46388e3975a1b1c5e248c5837e11b423780b1015e008400f82db05dd1e360df80010dfe11bc1ff8be7000206fc37f846f003e11b405782f5002a04dc1fb80a5118a1e343639063066e2c2c6fa83e88f1b08ec55d878d17212316229800105ea06fc37f846d09522314237801f016202bc17782c3158a231c28d8fe6918f2dbc6cd8b82918b27e44f08a09098610342738955038a11f2458c8d7179a11c2451c1950755181e16d839885eb0004229860705ea235c23884a9179a431c363857b9fd62e346cd8b7885eb181c0df82f50dfe15ec084800108a6228c363858d0a26375c6268b729147114c084889d12b20b0c44f826706fe0d641e3819512aa07245b5821915e1227e4c58d9b132922765c38d9b16e51bb61338ca88c0f15ec0848f4d118e43b43638fb285eb0004236846f0162008400f82f505b602bc05881bf05dd0bd6000846f07ee0ffc00f846d015e02c42bd81bf08a60bbc16186ed113a418c19b82f508ae25645978b0116e6181c2618fe90d7a0fa244ec4530d8e320c4ac81bf165e2dcc64a8d628ddb06fc23684a908de007c05780b105de2b14161845319060b0c4ac81bf0dda145c6b148998cd219b42ee467791663cba2bdc0010cee114c44c857b20ca186432786c7140a366c4fd489988a6235c23884a9218e3fac50947df9cd60f1a3ebc359078d19de87286768f9b19e434185dc8f23114c236846f016202bc00f872392b20b0c177c1b705dd19de00084530af6235c23884a9179a431c3638feb13ee366c4ff457b837e27d42618d9b13fa1b1c2c685130a5a36dc272454793ba3fac86389de85df0f8c1d540018002151c306860b0c1e2bbc177857b162a24044bf807716a2099c17882c30f2206540e5820f182e2fd45a4457b85de151c57780010af6182c47e860f113e099c3ef45eb8c32194a2bdc57b05de151c000860b08a62d542f5826705e6099c30690dc8bd7183c4c1457b85de00042a3860d0c1615ec2f542f380ee0bca2bdc4530af517ae307860b0c1a17ac2cd8d0912d517ae229897b0af71a4458842ef8a8e183c3068aef000224c44eb88b100ee182c4f4860d13ae114c65e40758a22141c296814a8003151c306860b0c1e114c577800100ea246445c88a70bd623da03ac60d0c16183c03a90ad0212394449d4075965a282484d89988003114c2bd86770dea151c305860d15de000403a857b123a114c86240018cee01d42bd85470c1e18345778095000201dc084905d08a6290c0ca847b039e13e43c881e5018e0ff416186310f9a11ac3e482ef05e204dc248900d1b5519de2bd80750a8e2bbc33b860b0c1a23cc47c467780ea15ec2a3860d0c1643ec6ea8b2e8af701d42bd86770fae0ea42298269881a41944ac86250e9611f423c8269186602f439147d78af619dc85080748cef151c307860d15de01d444e8109195e250a2bdc5470c1e2bbc03a860b1146042447140758a8e1834577860b08a601d433b857b0dea114c3eb860d0002114c4e390650c32189431185e50522278c1ea8fdb203a0fa4672839b0a3e0d9c258457b93ba15ec45a47d791321bd43eb48998c1a182c81f47d78c163fac503467780ea151c306860b08a626ac37a89b280eb2bbc2a3860f08a60ea4305860d113224dc03a892e8aeb0d5432c45478a8e15d433b87d7118a340c4828eb71b9a23ea462c6770fae2bbc47e880b12091f7e5f188c48faf06fc83c86770fae2b7475b8ae48faf151c4ae867720ba119422989c921f22d7c3ef8feb16b616943eb50f9a1f22d242908fdb14b143e62a3905d009a11945da826121f12ed622d84fb08322ed287cc45321bf0dec33183590c12180c161861920770e643298df9879640ea4e4c67713ce3adc4f8495d8cee2574363858d0a26114c87e8baf1bae2d524aec4530aea19dc6fc89c912ba437c57290f91b9d44461338be314b143e687c910784ce17dc65450f98a422d1286fcbaf15c9272622985750cee27246fcd0df21f22d2410c8df8a1f343e4883911116aa099c88ccca9088a313a888c6910d421484886c5f71689441e4c191038a4225e287cd0f921fb2ebc5af50f9a1f22ebc5aa8b4d04ce08646548c4f0882160a87ccbaf1305437e4f689e913ce27c410c90650a42427e30c857f0d7a427c3294df184320fba459d1450cb11e7e8a786588cef22cc2ba85470cee340c3cf8dd508a6249c7f5892320fe09846f848b38aea)))) (q (q (ReplayFast.packedGroup 6 0x1e4a49ac93513b6279626689e19796438c1e249db93fa271e3638a9c926b133427c819508a6086461c80fb09ea144c7ed89b3213e419246cc9c70f8a24b200dc49708d6008400d801518b214bc1a244978d8e029460b84970b191fde49a89db0f8b01dc23e81cd0f57100c3c4c0fb07811a6e4fb869b08c6119430780010d1641ac26684f9036241743b9845305a21eac3c48b010f8a27823c4c4530fee279448e878913c11fde22987f713c22e1a3d5c60f0f56275450288d9117927de34d860f00021dcc1688463099a13e40d8860f175e144c1e28483009a2b1c18249e58c1e42424f0cac70bd6419246cce9506e2414a34dc60f00021a2c83584cd09f206543b984530d3623644f08b010b3618241619095189e100c51f83c106b633724f0c4cd08a627844ec88d1123a1e2c755855b06b60f5434c901d0b3625642ac866706fa0e7c1f5831501be053c1108c3a93c32e1c538895917c60f541618261216e0fa24ecc219187203ec08084f50a2615fc4eb90650d7a0faa4ebc52b111924267f58b8c91b31a6c000877311b21a4448484cd09f206c42cd84530c1e41944ac86190586395c1cc86790d0617746848ad6921328dc1ad89090d452726254865291b3183c000868b20d6133427c81b1032a1dcc22988d912b22ebc16185131cae2f6c1cc89a981f62eda46cc9c911b226a453449c9919226a65d7835b1213144c1be80fb17b5236634886a31163144c55a8bda915f32bc7ed80fb0a2613d234dc60f00021a2c835877308a61a6c7c189d5141a281445e82c320ca414c30c87cd19091a6e0008773099a13e40d8869b139a183c229906512b2186485482c31cae1f341cc469b8d221a2c307906b0362114c45889fd13620f5434d906512b227fc30c82c3115e395c49848b183620254307845320ca256430c86210586395c1cc86790d06177445b90bf1369025645a90bf136501d6266800f8096011c1e04001801e01d45af800f00ea000448488d911622d5c30688d708e212a405780b116822b8c04a86c71692155c52c83e307aa0f7c7c485cd1f2d25ee888897e91b3003c03a88d892130004237890912c3182c46b4909801e01d4484897f1b9e27b2484c001001e01d423783f707fe183c48484a116a124264058b5e900b201416d48af873a0a442f248a7a0860fa203ac00f0002114c03a88a7121222c445749098c16114c23684a9218e22be7f58ae0914f000403a88a70d8e0252453c00100ea229c45788b18c16169486384a10952104423848af801e00042298feb168e2cfc2ab8eab14ad229e30588d708dd01d645386c7001e258403a8ae512f622bc568407592c2000445386c7001e01d44bd845308da11bc05880af09520ffc4ac9065058618844848b5a80eb229c3638001001e01d44b088b112f7183445048b18b361b1c229846d09523fac4588d091625258645386c7001e34d45aa48fd88f223d622583de914f003c000845311ea166c4538ae50d223fac57086030c3224ca453c8a711fa114c4b0496d816202bc230802307c60dcc1cc49618b3618241618961221a0f7a4b0c557176640f44a2c19512770f2c1d549338d3a1a8c2898e7e91fb3adc59d48f58002003c59e8b5515be2d142ab86910d860f5452a48f3866e3a0a458c64f21be179430782671289229e5a18b4d10ef155c17aceab14b901d643b86c7001e0004453800110ee1b1c03a860d182e22c417a86fe916318345e64075801e000443b845308da11bc057801f07fa35044f5869d00e9229e04a89e890ef003c00089e485eb183c47e42699412402450b40958c1622c2007c00f0d620004306846d10ee305c30780b108de008416d8015003e02bc04a845304d20bd4177485d9276229a17ac23311ea0bd2134c9330002003c30780950c16183443b846d182e02c4237802105b6005414783f7003e02bc229896107520bbc0df8233026a077c0ca82690dea23cc082895510b909a64aa826892c3000400786b10c1e0254305860d10ee11b460b858d0a2602c4237802105b6005400f80af08a60bbc119813503be06544aa8baf16e524ce2298001001e183c306846d08de02c401082db10ee02543058c17015e005400f82ef126608cc47ac1351cd6077a44fcb251b362c7a43bc00108a623d42298001001e183c305860d12f621dc4b0896d113e366c37a8b2892db2c8437a898a92c3166c34889610986366c4b686f50cce0d6c522496d8b3601ec4a34961977e2c6c37a898484d309a44b6490987c60e6444ec6790bb921de6ea889c85eb34d45be400f80020bd4007896110ee130c3638dcd142e249c2c9858d0466144c64f48778d8e2df44848593046621da4b0c00f0002114c47a48058b5220124aecbf106f523d647a8d9b125f37545c848f59baa2df226ec8ab0dda2472007c4dd001e1b1c0008c170dfe12a456246ff9be611c44788015019a3474754808f0ce20f1c56583c289bb003c363800109ba322c25488f1011a1bfa2bdc04b08451376363846d06a2418a007c00109ba003c46b84710952431c05780b108a615ec2298bbf12ba3fac5b247df9fd627fa3ebc62111e9003e26e8001001e304423746b7880e1454691400f8dfe000470d800f011a09dc18344dd925e000422987df09ba1adc3eb8d9b15f11f5e34887d71b3625841338f4d189e138435147d79b36) (ReplayFast.packedGroup 6 0x37cc1f28c37113a0234565848e913b00040838df30c1a0f9461b8fd91c4a276c1e2896d08e2007c2958c5887cb00040fb810713f218346f983e50f4226cc4b28fd91bee144c3bb84530b361e846f98959058625b423883f7113a34624d9c9f5139a27f478a89b2956312bc160489d8eee18346f98453091e0f0408b81d500460ffc427889d0ff9259604489be92671ddc01183f7091e07541e047fd878e405c1e147a18c1a37cc20a88d71022123c238808912d90f9600081f7020e27e46f984530d36025483289590c320b0c4998685099e1e847ec84710ffa02c405783e4926700046f98ab1082e0fdc4b68470812b273404a89fc892f1b1c60b849711cf0f040e886b50c1e250a0fbc10703ee0d12472c46f07ee0ff43c947c18cca33a21a2c46f07ee0ff43c9800083ef1f0400081070c1a07dc1a28b1b11ca1a442cd84531fd6180c30c8933220e2592472cdf308a641944ac861905862bec3bb879307ee120c5658471016202bc55a48a795960b543c64345800218341a28e2513b61e4c44dc68509a21e8478783c6868b166c00089f908a60d1447388e51136132c67482670cca151a1a2c45312b20b0c8328619000237cc5d78513114e0f2c3d083ab07321ff41b883448f8300043e089f98c1a1a2c83547c18002041c3e0845313f22ba45798557207a0f2c5d98ce9032a198455dcabb075527e6306841513f12c4608f906093f31a444fc47c1820e07dc000860d0f822c4458dce250f192c4608381f70f8200045888baf206228ba588c6910c1a105440888d708e213742548afb8d0a40ea56bc4cb0f2527e65fd84dc8f83000430687c11c4a27e23e0c0010d361f02408c8d710222012565cd311bed2ad61b88efe83ef041c22981bf03ee166c55a846d08de02c4057801f158b0bbc55dc2c30c112ad600081f708a6419430c86bb08a6419430c859b037e132c55884031a092ac6306848f078201046e8808e8f431a1426784d10f420eb23c9c3c50782144c37fc0fb114907de0df8107000207dc236846f0dfe125c0df80af0162007c17783f708a623143c94a0f8cc23fa2462c2c30c1e114c63946ff918a07de0df80010c1a1bfc0fb89f993b61a4435189f78a261d524f2c44b088a10e47cd49db8c1a120c77949ab8c1a3c6237fc001037e1bfc229869b0f273fac3c98eb713562bca3c9c6910c3224cc5c08afb0a42086484f46ff8c1a1b1c60b86ff092f02bc24b469b8c1a105446b848f08e202c405280af100a023c00882ee8a8f0dfc3d585b889bb2a641e241078002133427c81b1032a41743b981070a8e1e4c00d845313b61a6c86c869b08a6242426e89d893b7182c22988d708d612a486390c91212434c4ec898d21b11e4e00084cd09f2118c2328547020e41743c9804d11b11e4e20a8c550ee6114c4ed879321b1276e20a8c5513b33fac58347938c16105426683c10f2603ec27c819508a630e462a890893af16a413984fa8a8f041c0008547082a13345e583c491b3182c0d887d11db5229684786a28f27305c84e848e8a8f041c2a38001099a4174305879300021dcc305845320f5151e000905d020e1fdc2a346ed84ee1bb23fbc60b099a1e4e46b846b175e144c1e28bdb083603ec80283810b523a9a376c2d5060d151e00084cd0ee6417427c81b10036041c0ca85470dd91a6e305869a8ddb182c22988d91fd61a6c4e745478c1616bc22986ed11ae1fdc235895f0952151c86380771fd624e2376c60b08a613747f589ff0d3741fc13b906c89bb182c61c80fb07821ffc20d83f7200a0c662d4827709f5041e00087730d36133482e84f903621e4c4ed89d713b227dc083891511de22ac13384dd189e100c2228441078a160c10f852b1041041e3b984cd09f206c44fb810715f225a413386ed189e100c2228441078a160c10b852b10b5041e2298773099a13e40d889f708e606541d48107132a099c26688a4820f41944ac831912be30e407d810709ea0f0428984030ec2313c05e8267186644ac03e49d993ae00043b9869b099a417427c81b10f26276c4ec88f91156099c2048c4e93b3275c34d879308a6276456d89e512d1276600084cd0ee6417427c81b10036275c34d879313b6114c4ec89951652279603b8cbc93b3133427c819513b1275e00087730d36133482e84f903621e4c4ed8195123a275c3638c170b1a083c297888d020207224ebcb010ee6247426684f9032a2e1c61c80fb0202275c27a49db832a114c49e89db13ca27de30686c710af305c42b858c93cb22f450689d5140a3e0c10c81c9039603ec17489e18782100c62749db917a27540ca801b13c628144c6c07712bd22d634e8686914b313c3d5838090af14bc79482368f271a6c000879313b6215c0008773099a13e4229804d0f822ebc4ac87850a260b0c1e28403082e313c1a28261114a0dc414e85ad04bd1f063e085130a423a144864857916a279426684f9032a3adc57986c7182e1634107852f0392040442b48b5899a114c4f084cd09f2065445a86c7182e163410785130a5e072c0e483ef1fae0404175882c916b133427c8195116a073461c838106fa263433182e90c11276e0008bcb139713341e28bdb138f0fdc0248420926b086482183ee916b03ec5e584f48f27000426687730f26278445a4793800224d43c989c713951e4e4e685f70a42)) (q (ReplayFast.packedGroup 6 0xb743d08d6485bb006c1e48773099a13e40ca845309220b743fb8403208a1e4659a89a30f2224923fbc3c9099a1e4a3e8c5f919f5124626684150f250f263e8840300360f2424883b7974e26945ce8267076d1f4600d83c909221f4426583c116fa03ec22989a5173a099c3e0837e8fa30f245c8449189221054264c3f708dd12462298b910fa211b423780b1092200845be82db09922e9a3acc5571ff913264d2880d166e12e42ab8ce9176611ec78e865d099201cc03b87590d851f465c88b7d0fa20f0407d845311a633a23e8c61117f51e262fc85f717350f2600d83c90f121e862908e7d0d4a3a7a3c4c8e50f0b184420a84cb0942137620a83c10c2237cc34185a907fe1ff423880eb015e24cc0db43c98ef2137423783fd07ee29b41ad869506fa1a8c07d85130791137634882d1882a09a434084dc84d3105403ac6110941006e000868b003637cc03a86c713f21bb460b858d08da11bc29780b1015e008400f801507fa0fdc62c83c103a2250a03ac2d1012a006c03a846f12c211b41ff84a9049a09a2168c01b00ea025400082d108de0fdc1fe87f68d371e241be43458aae1b0a168c07500360d1203ac09500ea0b4450b8a01178e2822168c0950002006c3068785186e1e8434d87d105a2276c3fbc3c101f6374a3e8c00100361e143068c370f421a6c34882d113b613723d0c785011a1834000801b114d1e1603a8095139a3adc3bcc99117061d861338be314d91c8e1c085130af303ec3d840758c1a006c0008415091e37cc03a8c3717ae3c4434d872307820f14181827712da11c400f85788d3737cc44d82d51fb101d620a860d0d360f943d0401b800201d436384cd09f206c482e87730036183442b40758002133427c81950ee6025403a8a1713a222e450088b10fa91bb63078d1c80eb025400087730fa2133427c819500ea1bb459b892716162e4461c80fb17b6144c25a87608ddb133482e8baf0a262f6c1e2804907ee11ac058900505aa1de203ac001012a1dcc26684f9032a1f4422982dd00ea2cdc4938b0b131a269203ac45300020254266877309f206543e8905d00ea0b745d7851317b603ec3768dfd0f091bb661c81cd15b201dc4b342dd964a24443e2899080eb182c03a83f7083611ac0268023014a0b74376807508061fdc59b8927172226943c8c4b5185d01d64b0846b0156182c3c8860b00ea116a3c2c91f0f0a24623f6c37d06b628ec61c88cc8fa3025400084cd0ee613e4026846308ca41743f68d2b11b2120c3e889f514122f1c50b49f5899a13e40ca89f50a262f6c07d8a0e956b1a7436a4a0f8a42249c61c8b0a93eb2ebc4e6cb9d13872694473d0cd15051f4630681b1158e1f4418248d980021dcc82e84cd0c1a0f041e2848f008215e23f6c4cd009a183420a88d918aa0f042478041011e028c06787df8c72194a3c8c02307cb16a425042ef8c1a3472083c267189d0256000868b0d52041c6f980950d8e305c2c6852f13f211b423780b1015e008400f801507fa0fdc4738c58812b041c1f2846f07fe11b4254809508a60bbc7f5824d14250bbe083809507ca11bc1fb83ff07fa11b4254800108a61e4417783c10fbe1fb4161824d12b218242cf8b988fdb183c1a880af01620f8c18281d507550bbe08383e508da11bc00f80af0162025422982ef05861fb44ac8e69165e2e1c5628557141d1fb608383e508da1e44057846f003e02c430783f707fe0ff4000845308ae09841e080fb1a2a2b123c8c10707ca0254000846f07fa258423683ff0952114c3c8824d0fda166c48487c121a626ce13385468f2309343c843e5812a0f94502810713aa27ec2ab84979d5626ea1f2c49707ca02343068001020e229e61b8df3114e2f5a1f2c4970002025408384cb07c91e3653383d515e10f96229878d07ca166c40890870f82151c13389ab92d22eac4a848c5a19a29c2408ca67219a262a3c6c7a106e21e323f6cfeb16f11e467f58b988f1b183420a88110782123c0ea83c6892f00043068095020e114c24b87911c4a226c4ed83c101f61e34859855719d22ecc32e819512761b0a3c8c45312b20b0c44d845312b20b0c6f98791082e0fdc23880b1015e2ad44b647918c1a0f04247804117fe023c05189c312851e366578a66892f041c04a80010c1a125c712889b13b60f0407d89ab21e11c8e3068001186e37cc3f68af4892f000404a81070d360f965b98b87160207de2ab8e6e812b041c1f2846f07ee0ff423680af0162000434586a9092e041c1f2846f002a00846f98001012a1e343c840958e4607dc08383e508de0fdc1ff83fd002a00846f98001012a37dc1e08513023e1f7c4fa89cd13fa20e42ab821f0afd1f7e30784a0812b041c0fb83e508da11bc00f8723015e02c4177860f08de0fdc00f80210fbe41b404a47df8586114c4628fdc8e47041c1f2846f002a007c010846d016237cc00082db0e461e365e58df68e4702bc05882ee87cb041c1f2801d004211c405880af0e460b543c682ee8e47041c1f2802108e212a405780b1000207dc4fc84530e4626cc5658bc70fbd26ce01084710162114c34889b313ea27f42ab86c307962ecc0ca902a95972ad431885e493670dc430684151022123c1e3889d83aa2f4a391c10707ca008423880af0162007400081f713f2114c34d872301290f9600081070c1a) (q (ReplayFast.packedGroup 6 0x13343b981ad09e6129c45c42cd859a1fdc20a86eb11ee40c441d8521125d20ee41b88fa8dd70b343fb841b08261054265903110761bac48c85210a4620f248cc91910751bae30586890d5241fc375869d04a6239248cc919096a25b450b89fb1136284a4b6c57d0aae247e7ed89ae923342bc4f1483b940a246441bc527106d1fde16687f7099a1dcc0d683c50782154c2798513023e04ac25384ff0e461ff4341901911f6247c41d89330bf217bc50949338bc6177414f8634907720ec50c491f923e24cc45dc8bb12cf26ec49dc61b0d321afa499d045142d247e67d8a1891f7281447d8cfa8fef0b342659031078a0f04289812b123e1fdc47b892f99f623ec2fc883b90763fb44dc47f78c221fdc250491fa0321fde26583c10252045c2d485a70fee401405385711da524665d78a04922302a416d4909919a0f0c480c1fd03b523f62fc8a1491f717e450148f7942e27ec4f184551bcd23b646c83c291cb236401188e383521ff204fc1e103b643440d4809f004523661b88373004505d623681750a2123360ed81df019a08f2463c32105b50b3616684cd035a13cc3b984a711720f041e284ff0e4626a43fe48b9882a22c61fb846a915b11543f647238d121aa41b885a90d0d1a6e22a876485bb11547e942cd85ba1054166869b0e4622b45908af1096a22c4818887a9163148c5d448ad8aae1fb422a8adb1d56293a391c69b05ba0b345be84030aae1c8c25a847f0b0201bc10781dd03c2065407d87e991a614f2391c415166d1a6e75b82cc8cb7167c3108c2d20950b7616e8ad70fd2132c1e080fb02521fdc22c82611552299a16ecad7059a0b743918557203e1a6c3f684551672186c35f86c50cb619741e586050a7a228e16188a28d372e9c34d84b9166d1a6e2ab869b0a7a06542c0857d041e144c0ed83c501f61a141be83c30cbe22b2391c55718aa1c8c45887ed0fae115459948b18aae399c585489f8a260f6a34dc4c10cca1a6a44dc4551fd51c8e305889a859b1c8c1668b691bf62daa44ec0c31ed91fde34085a90f27169c6ac83c0859b227420a87f70f261c8c44f82cc913b1fdc3c9872305ba22745c9889f9652186c22a8fe30792180c16183cb0cc20eac0ca8fde913b184444dc48d113a215e25090ab08b51e4e3918793080610546fd8856910324c41bd4857964e115444047fb88aa1f0c161839907960f223fbc72317222e3c2fc87f719f51e4e5d787930a261a041ed84590f0703ec6c747238c161c8c5b58c5b16ca41fc1308be314bd1c8e16e878310ae182c39184551652316c591907f04c22f8c52247238c161c8c5388be3217a2422391c60b0ff6100c44d907f04c21c8c5d7489b9fd62c8c440c8fd175d217622584788ff7182c3fd478386ee01343c1485797222ebc3fbc527206222023c1c60b082a1e0c3fb47fb97f61e4a3fbc60b0d121aa420a848d0112128422d86810cea1b440d486f285bb0b7425384b30ae21fce0568791841640aa16ec37705b91e1634486111a3913766fd8b4a85bb006c16e84dd0ee6114c7f587ed0fe6186c3c2860308de165c33183fd07ee0f0407d879106fd1fce5328b7706b61e142d2837b08de09841fb84588fdb155c5d98ce9032a198432e86090d861506161893a89bb006c3b982dd08a615041ad87ed06b6184420a84dd2102115a2a0ca6f0a82297a26ec68109b9150630d87c30792180c16183cb0cc20eac0ca85408fdb0df423780fb07fa1fea166c7f316d22bdc537835b0d320f541cf8e5318320fa41be83eb01b60b3431284b08eb3198c1bd43c98c36180c32d86c085bb1d641e482dd20aa217416e83c90eb2415482c82671b5a042420590ba8f6f0dfc178806f19591de61ad837d07de03ec10781da8eb32bbc22982dd07921de43ac88fb118e099c5f188e28eb3006c5ae897f16a2099c57784531682155c3ac853b0982198432e85b70d7e1a74283863d0a2615f23bcc3c90ef11e861e183c7065606023b0c76113210f263f683c908060b7400d84530f6e1e844c889111f4e2c923dbc7ed0792100c16e86110fee006c42b87b70a2a100c2748109124d1ede3db885796ba25fc48084bb15c6086419e83ed0b021af432347f79692408448847ed87920fdc00d87ed0d12184471647ed95de11ba3e8c33d1be11e46130845887931e4416e801b08a61fdc1e487a18fa21fb422987a10212215c52547a191ee101c3d047ed9b2232bc54047d196ba25fc58a8901097201dc23d43c98fee006c16e879107921f44308889b19ea227c56981950fd9229e19e8646913f0424476891f0c3a394c466489b9b222494569819518722c223e8c61116ba33d45ab861d15c6394c52c47b78a2e1f446c887b68fef1e4416e8c268f8b169422c479195de0f2600d82dd08a60f243e287f70f222d7c44f8857880e1ae23fbc3c90c22114c67a87910eb223ec6cd8b7515da187419e84bb0c8d1d665a0875916ad1f1616e8eb707911e466e58b5c879324bc5a443b7896e30ba16ec01b05ba1e441db83c88f4323dc35c8924876f100c1db43c9879213341e080fb0f220b7487a479185ba006c1e4877308a62e443d08403082a1e4435c8b368f430f243b984cd09f20b740ca84530f42249c59b87c513491e861e484cd0ee613e416e84cd0c220f0407d8195124e0734037848e89230bac1c042dd8036) (ReplayFast.packedGroup 6 0xbc643b8aed05e22a0c533859b114618643108be114fe065434e8ad885e30dac1788b0b0a330f5456542f195da06fc57b87510a860654161869916120f544ac86c30a322f84036855b0ab209843f38e5305e20bb4627874b0c4a2bea584cbe115e12bee05d803121a92bde57683cb0a3209843c3451986d60e3c07d811d0d3214641f586c3043e2bd62ab887a8a33216c28c8af095db0dac0d68751078e191c1e582c30fe613dc229895915952bae34c834490ef2d3443b8a6f8dfa27c243bcae514de21dc5a14a6f86d606b43a883cb14dd2ba64c2859b0986251c34a807a95c7349c4d34add902227ea473c8e7142d1b968668a4e8bab17543724a03881a280a56cc36b0d1a26dc1e386810c62177a56bcca90c8a0b944d64acb96160fac10f87f511292b16140838e8bd3091c18685e894a31fd442148558fea2152434ca511fb614943fa8868955327c41338a8197c62972537cae507d6087c3fa8874914322842434a6d858618643024a65989e13841c04a638a3a348a471c01d11c5297e4f990cd14bd022604481e094b325e4529d0cd14a5046e0d6846502362362525c23d00e5291634c90350cce0f2c6e34a3b8aa61b0a50ac19503b5283e1b987fc941330a430246f588aa1bd2501c4e90e9603ec130838e93f3197429e49f58aae30a445149db843e148c2bf48a38aae1b145f086050796228a4e8c4030b71273630d89ac8f6f099c3db49b983b6233405681fd2055058e0b1850c936f1aa463687fc8237046c04481de935b166c302498788aa41924b6c26706f5259e2f68c06923f06b464d49118a2a23962058d22915b0414657485d84ce1d2a039c1db03ba010409a4001800201cc41dc36b035a1d441e3832b15de1fcc1f1419b867a066a3fac3a518091bbe4e88eab136d15f6253846c84c70a0c22c409f8142191a039c073013e01341b5861112da06a414688e5094213ec2088fee813f01cc1b5828d013e1aa4131857d16922cec58787fb1696182c32d87f5168e06a441d457d84c621742be8b91164a146c377485d9baa2daa2bec09f00e60dac13189cd032a26a46ea8b2884c7027c039836b051a27340d4826313ea21742ab8b1516be12d4290857c90bb0dac354885d1d6e2c6242ec55708aa12d47f5857d0a4220ec5ad4263813e01cc1b589cd03520a34131860b10ba14544568b7d1fb6298a456c4c306d60a34271840309420134472485d80e6027c42e851506d60a344e681a90d5220ec039836b0cb62de47ed8a6090bb027c039836b10ba2732131c36b139a06541318be116fa41145bd426386d627340ca86a904c620ee2d286890d3a3fdc34384d5107521762ab8195206d20ee20f8fef08b10b3601182cd01520f8c2a1428d824e0a341c74779808a077a23cc61b1ca5098e3bc826308f212d432d8b77130e186c45347798fda155c5f084550fae2c4a323c3c717f20f0a26ec33d0c8911f6174847c800301cc04f80011076191c26e8a19142e2bbc2a989668c8f13743bc8001013e01cc41d8aef0aa6191c42e8adb161a12e428a857c90bb06b43f98553115a217425c8581041e33e4051894290bb293c1ea885c915b3aac542485d966e186c362464796be260c58c8ae516c20cf425c861b0c8d1de626e8001013e01cc41d81ad132a2be45c9833d0ef229c241dc1ad0c162bbc3fa868509e62584402c4a708d51fd61e383c30656201226ec0730002375475b809f035a244426e860b17ce1f6427945fd858618122d1cfdb1371168614e85e288f3196c57542638cb62c7210ec60b20fd07c6305845a8337087c1f74073800201cc04f87f70336278c4f886ef13f5066e0398001013e1fdc0cd891f0dde42ba0cdc073013e1fdc7ed89ac80e70004039410b880e25fa039c09f10ba066c5df81f114ce2df43f387eb13162c8428a8407096a0d6c27184e908fe15f423c8661098a131c0858073093a156c1bd826305d215443028625218507c65f086b7166e293c3f686990aae0d6c10e85fd0d7d066e04f885d037e0ea44568a7116521fe43fa885716d62e444ed835b080e1a647f4866708aa11f441d81f10b46168401680ff03361c4c2e048ad8a363f6c52286ef14bd217642e88ad13eb3adc5a148ad9d6e2d7c4568b1890bb2c3c5a68a5316762d2422a86950d460f7c222885c93b72ca442b8b6b1fbe2e424e6c9110da21ff40098021083e11624d7c1db03be033404949a989863f7a402c80505b6268e0098021083d25fe351865d09c525b648886d109f524be142845a91cb16a42d388e49233147424646938d2a1a4c52b48f78d321b0213cc61101123652055c51514e100063c286110d9200042088419015623dc48884fb0da21a1433c8419082209e2488c6830b521ff247dc52115b923de1e183ab06e20b3213cc6890d521a1c72788d881571e143648001083210440d681a5035202ac13c8273009a239213cc6111db22ed2055c6110ae202ac13c900490af2dac2618b4c9077139c5a647f78fee281428a89f08fef148428d89e68dd7146c529448d910a145443a40018c22215c308809f000212cc24340018352184434486a90002123404484a108b61a0434186751da61bca32bc8d907310b3648888e484f309cc5da409f8fee106c20984150d121aa4166836b02560e2c1c785bf04f21ad404f88e50cae1ec2166c7f7059a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26941338a1690af11544fd8107131520ee0d684f29023020c3f980010d8e32ac3d587fb906e16523f9c5170f56020c34580010d4a1fcc65584cb20620f4c0948117078a0e9c3fd867906e205d41478f651d9615f422a8adc8ff7100c35286a90ff6204462787990afa099c55a845521ae41923fdca1913f61fec4f14837845a074432347f38d4a1a2c00086a90fe6238c65584cb206204a41e283a7009a1b942018ab5189e030c13390d71ee51fce34283c50eee103c3dbc04d11b11eae041852900011dce05180a107c51d864d0826714251b9650c851912791a9647389a48c57275413389688b4708cc2ca457d92ee099c4f14547857e1c6415c45358bda2e9228bc08308fb314c00043678d4a168a192c32507c5020e5d78082844f0cec1c440838106089c00086710d8e0bbc1b5836714de11f44e1859b0a2e130c29a90db12a114d6691840d0dc9145e4c5885d1641089e113808288fb278c50b893d0dea27ea113c35900020f4c113851700020f4c2a3422796be29745b08b430b36089c30d90650a6a24ea1b3c36b06e61a1400081ad177213cc2b38565128611ac051801519f22abc4d7408380020d9c1e9847d0afa2df426180828afb0d9c23e800107a623944c58b210e96099c50189fa88fb0d9c000898316322d7c1e98b4308aa166c204860908fa313a1e9c56315dd0d9e17885250a2e0bc4292857d0002183436386a9191e0f4c26183668afb0bc42a385248aab25a44d3861b1ca625422a3c8e50f1a299c5bf869917f914965af898300021aa428c8b610d8e18346478aa88a3317d430d8ad68a2f23945be43d3931643dc4fd43d1834a1fca1b3c60d09c6100c45041f78c1a000436381ad03ee00643fe41f7835a2a7c1e183c7205215942b38c4482370f541d140c98aa6305a041cb5f19722cda000c11b019200040418b8703ee20ec4fe8a69059b132c45741f7823603240008083170e146c5a2411b819200044e980839d6e03240008b01010629e434c83d507a20d145b940838192000458080830a4a07da064c0c9059a0dac08d87611401046e06482cd0d0a046c1b383d30a2613d41e2811f0806145c08385271055145e08d82cd0d0a0f4c28984f5023e0d9c064836b106d0f4e5d7836781920b341b58a050d0a046c4ca835906cd046e08d88570106032428b83d315d225e228bc11b10ae03241e982cd0d0a06b427984530cf2166c06486830c063fac30c85dd131d0f4e43b8a528237020c2cd80c9059a0dac1ac89b113ce1a5408d910b13e5046e166836b02350326166868501920f4c28b851309ea047c29085231129145e16680c90a2e14641ac837b04ce1eda28cc517019226941e982cd0d0a125a28bc0c9059a0dac3ea8a1687a70324166836b0106215c28b897b13d905d62be817481933adc06443d186d6146408d43678b3626ca064c08320620b341ac86850a320d9c2a3826712d225443cd8797131620cc10f837d01f640cc1f787b107820f4c1e88513080615fc2c18d0b0aaa032432190568a8f166c2a34367859a020c28c903106d60d9c4fd4519a0620dcc1b886850ee606b4279856f1372250c09480a90146008c11e846501260772166c8690a320b343d5862b13211eae43484cb118a1464166894d128e0d6c2fb8d0b0f560df24a6c8690996125c28c48c58a320b344ca862b10d1228e34e86870c6716ac31948698a320b34434876090ef099c5324869859a146404188a310ae1a442cd886910ee130c33389991e9921de1bb8a5f130921a61668a590a3116862d685a090af2ebc0414855835a0f0a28cc80b0a3120ee28989569003103c1e04519859a28141668083172204ac28c838e8fdb0654820456d81f615b23dbcfdb12990b361668521175e0b32178c1ad05e22bba315c4cb092d14963b981ad05e1125e133862a86cf155c4ea89db10790b3604184cb0a4a0b342ab84970c56099c1b38968892f125c4ea462b87020dec07d866313a20f022b6c40307b5149616685250106132c34583c70c8e26dc16187f30d3a1dcc5bc8b7d0ab718844d64525835a2b72178c56f0c8d0b361668083177e0bc2166c2cd0d2204ac1cd86a28a33098426589e08737144c3d842cd82560e3c36881a504c2238c1388281059a133c1e08403189e2c2c28c8a82867709c4140802285e3228c0418baf0a4a215452883d50d220d14434416387c60ccc19785e4810700040b18b8701060dac53c8b0102363aac2ab8b728107058c0008b8716022e7432d8b99010607de0fb8b728107238c40081ad07860f1c3fe801300422bbc269869d0fe615b427989b7188a11ac346808282c7058c4ca82f1118a28120b1c1630676156a1b3ceab12a10cee0b1887705e20cec1ac88e715ba2f840ca84c30b36199c3f689f50d3217fc3db89ba86770bc4473887705e2058c19d819517c22b7219dc87705e2058c2cd83c705860f0c3238add03fa130c2ab81dd148a01bc5f989ba82c70bc4451811b835a1a1433c8373177213cc2b6856f128602a40518a4b023611ac00a89af012607740bd816285e30bc45c8859b132a0dac43b8af910762dac42b865b067629c21b2c60d091d0cee3fc869907aa3aac729866718320fa41f5855f0c4a0d941b3833b0c560e6c61d814f02ae1392451c1ad0c8e1fcc57747e789aa16ac45a42f195da0bc42adc9ab1315) (ReplayFast.packedGroup 6 0x2a400b89d31142194a379c0cb012519362d3841309410b2e4a38bc105620b2a001c0bb00050f9622d84fb0b4e107a053c60b0de60f9462a84130f26275c05384eb809a21da053c3e50de6315420985a50f26182c4eb80a713b63fdc01140a795ee1bcc326862d14b218bc62a83e509e213ac30584130f26275c2d28689135e445c01280a701ea22d2326c64d0ca51bce326860b1392182c4eb86890c160f94326804d0cb21aac3c98fd90fbe116c25083c10d0619d408b86f28fbf0f940268793082621dc32683e50f2613c48188a4b03c21f7c0518b1c8f27182c35bc41b125d193630586b720fe0ac415782490546169434486b50c9a35a235bcb1b05620abc124860b0d122f0458d8273050a0f94305804d0d6e128434087928d6f2c6c02682af056209cc1428af7069a0d541f2841315d21adc28988768d6f1adc2788afa8d6f013404986b70d4a2a8a58ec093135e07840fc823c96370d341aa83e50c16116c27d841b0b520a845748b0f874e12bc15e4ae9a0620f92525ca9f0125272636386588dd7422c36e46b783b2294452543e58c162724497845b0942169c33d826115ee0f9462a868917821bac0268ae90d6d27264e486c70c162c3c32c4b158bb61a1a587c9c90c161a2458785bd05622f9c1658bc0949707645658195175e292a41fc3cf107d2c3e4e48b098c161a2427d867b17812bee7b88ab59eb610f46bb4aa3816644d40ef49c9a036182c3ec8af70d122bec1ee8b0904c20a142de8273009a2f9c1ba80250dd62ad43058afb15ee2c242de8be70fb21a241ee8025203609cc1ba868705be098431d86b7139213fc2828b0f1eca3d6c7828f451c8e01b402a849b062e07cc54f8f2521a22a8c6f08f67017a415a587c2b309fe1612584c6890c1641fc27d867b0d0619d42d48757007e0aec15083310ca52bee80d860b0fb22bdc3448355069a2bec13082850b7a09cc15882af009a1bac5f3837504922ad402686b7097e13cc3f1820501652bee1aa90d1069a182c344907f09f619ec34186750b521d5c150803f00920af41d381e1030e161235bcbaf0d6d2bde305868915df41ac00049d391b2274a375c7f717c602ae37580aa91f7106c47d49d39fb2274c01148c38146230a0dec1f903791f7e35287de95db012409a4ae993b6008a571c023035223b256ec4d5080103960a380f8804f009c6b740a7837a029c0114031806203921a5c30706120d2c1704ad983fa191a56bc4b30a1d0ed616483b49597380c6a68ff51a652abe17283e894070b9439748698d3a30f235bc52510d227d450183cf0d6d2aa630584fa9387270c1e7885c95473c1479282e71bc12a7e22f8652950f15c42598a6f84160f0a532c1a9022a077a4e4c60b0fb212fc4e48a5894bf25844e48470927f0f541e7893e92f325e40c38f751eee1af47a445198356146252cc96108d521a655688691a462ada529c36b0715294610080f10295292e4298895107a20cc1649126948b0fdc0114a318a42146c55147998f32386469c81551c091e663cc8d4302b638f23ccc14f02a2354a35bc6b70aae1e64361865f0d2e31d45d146b792ee262c35b8982940728148798abc9403432c01249f593f643cc55b46eb8a421baa405c6c3206a202a4f9c3330c71068e0d181db03f603e23f2c6990fc927b6289850e93a327444b449e79d463532054d005004602a43ef49db89b606ac4ed89e1900a13ca4edc4bf09f211ac0d59004834f069c27c49d390ee045c0d480f903b605bc4844919955a43cc4f847ab8f562462002cf731ee23c147ad8f6507ea17342ff800493a328fc54a8cc51615062e104818a93872b941e78aac93833f048038fc8937323947b449b3886a113c6b949b189f61a0c1c449ab89f61a0c2d385a9071e266608a80229287250c2558205035615c24c8c36d06de008a47dc41311f526164ca8515130513f628184fd0d0d25ee2b58c1692f33f3c7c986bd1f9925367ae8f69086e35e24a3c6c7178219448238024928712ac07380ad0c7123ee09588fa8aab15544664919952a0f6451f448d923212342918b4c91f733ac1c7836d0045239e5668621159123967b686bd1e85238e25a847e918b04ac1c848a18c160cb44e082e08457068c087822b03b121de7ec8023022e13d2292c52515f121a655684071541217655e8be1156d215e046848a906b04741c840ab81562972408c81115ca145457c48118a3623ea405c69714fd1fce54383d914611eae1ea83cf14591e665568ab715421adc55e46ff879e0ec2372caf10aae2be2076c0ed01de1a1a352c0a5015e08f2118c2311c6915560ff81da8a4b2b6c57886b715c90bbe25a82ee8a33136c27c447d84160f8a177c4070a2a3e920fbc9f117c2281208dc0830a26000408d86c70c1a0bbc2ca858d0ce208b40fb864703a60d9e24588f108c2400a08dc80b0235047e29388348237046c35285550d4a1b9486685191509046e23e852502362b8c4d2411b823e2a0c5d3811b1615047e1b5808308fa14943fa85190a3a225a041c36701061a143d584f5023e0dcc2bec6790a2f14343a4850686cf1eac041800106ce1b1c3fd8caa86cf15f404187ab06ce1bfc3d843678afa145c1b3457d8a2e020c34580010f561fcc36382ef10221a141b884f5078a047c0948403051e0e9c76587990afa37dc7b2883b10ae)) (q (ReplayFast.packedGroup 6 0x53415a8183055a05c467e8d07198631c464e8c3f00da126c14c4b51967633cc21f8d0c96832d0459d844d1a192d2615082b696832cec5e84b3f8d5e08bc2b58590967b24540848b4c967710e42258cf6966b1a641ec86c2965b22342fa88968a3b1a3428e883c964b20f4133888c963f1a2c34689f110ea04044824b1d920a041445e4b1b8aa63aaa588c26121e50396072864e961f1a641ec86c095d33ba472483971e91150e1818df90a852b5e1e68fd507d20b0c85b449d866e1272382c4f30e0a12fa558c2d5078d1cb6009872c9547099c8794a8f8c260c22537c27f0c2613ea52fc4150789039625580e48de708145374055809e01521afc35f06f9015602880551a7d1b9e1f383110dcd006601080190026195a01cc0390de5296650083f70049292e65585290b3b01241e2440587b20d8c1d8426d8c3618120d5c6130355002e255873e800f0bac00580070e52439c2e1841904da167420285b49473184422d429786360a5a2d0c69d0b421e8c01146f9951e0f6451c40c783d2031c37c4a31946207140e08dc4946336e40e38e6293eb36bc70a81c31c191cfe19986348b8b171439f41619a7a05840aa8e4693db007409749c9865e0aea4e1c0ed025d25ee0b3874892f314cc0db497598de408a3a6c0e90e9925ce03b883292e306d44b5c01112d525be10281b492d7007c210494d8042007c1ba8702928f14bc2ca49438c261282475c90f103a087c475492f919a07ec0ed49198076404a472c03b02692286068823c90ef0fdc40243a180a2014c1d0485d8d620c0a399c60f060504fe1d0813f00a21cca413c12507211e3e4bb85f70be217e44b8897312ea3154305821d13ae0a1442e878f0a36149c290896b104e25bc2098c4b195521765d789768fbf012c147479f874a1e7a3d7c991004604441c547a38b56178a3cfc60b0506275c7f984fb071a0fec0248111004504fe1ce83a103e604fa285c6850cf2142a3b5c2c30e5d1d5e01f84ae893b166c24e85b68e8f012c52240f180b223b407880228e2f07e40da467387e600dc2e0419d81ba07940ce44e5835a3e7a071c0e301b613922dec151029e355226bc363079a0e7224ec9ad04c20b0c18141f5829e07d224ac08d0f5d1246305892e88e318443d1441981761daa18cc61306310fb60818746862f05a452842cb89220fba115c049203604c20d5c27f20fd061e024841e828f0dbc1c541458a5a163a07cc2d3075503de29784f481e70cf41f640e5864e318206cc79f0c9d005e05680af0c690016344860b000a3fcc14189b109f60e94340867b0d0619d45e0838f1a96045428b40058c16005c002808d04fe3962002c04d0c16005c00286c70cb20d54459864f0d1202a44eb80f701ca18b407980d881ef182c363865906aa14b4363858d0b2a08b47ff40f38d8e19641aa88b30c9e039425482ca81cb2a6c4bd80b2800b005c054860b13ae001420a864d09421a041e081170fb5001602680e50c16001425086750d0214c42838553074e03dc7a98f71085e3d6a002c0e5002e02a430589d7000a16942de80d9874e0364051834d156103661d382a1161e0d5415c40058c16275c00080e5000a0b7c00b860b13ae02a4208802309b606ac2798beb0a3206fc2a980d90a620e9c1ee80f301ef204475580aa81e73d9c73c8f051bc23d6c7a2849500d207bc3a18317017a015484140058c1613ec13080e50002051c30589d7002e02a40728411004614c4344800509ae1a7407b80f3074e03e207bc4d70a190016000860b13ae0b7c07b801701520394208802301b214c423981bf0d12135c00280e901e6061c1d383dd004a3d9473c8f051e8a1a1c3a185050e2e3dbc7ad8071093a14dc69740058c1613ec06c860b13ae0b7c31d83a707ba39e47828e471e8a0c5c3a18711214605141cb8ee705460a8452f8331000903de30584fb04c2039400080f7028f1fdc24690f3146103de000860b13ae0b7c00b80a901ca104401184730c7603da07cccdb0d0d03de07b80f10a621434339869d074e0f7456b8f051e8a0c5c28789430009039600b860b01ca105458840e5809a005c054860b13ae03e425086810d06169c115860b01f212842d386830d02275c00b80a90046043c072860b094203c42d386750d02182c8eb848681f3005c054860b13ae104407c86810d06051c115c023021e06ac072414781f216f400b84110c162ed411586750d02144c0a3850c8457182c00b80f90b7a10445da810f0d061a04072860b002e03e42de8411176a169433a867b0d0200040ca80f10456106419b86531286144220ccbaf13a2270c1f4422b81e2005c20891d683ef18b4126418d869a18bc32940f9802e02a430589d70822008c08780f909b606ac279818797d6077a07cc0170152182c4eb8411004613ec000822b0046061c245818d028e135c087840303a603e433c850d0a2609845d789191a4627d20c6c147021e09840ed81f7031d061e13082b3091606340a384d7021e074c0c380f907c319e4286418d828e043c0ed818d03ef06542898baf123221744fa90f303ed08ae0a3810f002e10440008beb14be11c4801822b03c20d3415882af095227b41f0894d12f226cc47240a98c16106449740a7835a322200bc60b13ae1a24053827f06a23c6483f845b09f60c2433d86830cea169c0228bc10eae) (q (ReplayFast.packedGroup 6 0xcec61a8f03048e1c3c7ac404f87160dbc1c881bf14a638a41bb8d75009e00a405b8e451516036c08686fb0e021b8402f82cf013201347918c5f05463c0c7728c8d067502de05b8a5102de36547b340b787160dbc71480b7029a364205bca5300b238a473b80dd00d200a4027838b06de0e4412881bf06ee043437d8c49016e03046ef8f2300860a8c62f80231dca3c0c646c3f1191931267148377005206fc73b80dd189204326d5c0db017600b466a8cd7021a1bec30f90990dd201e41738f03065225d4772813d1e85365621d8f589b23056c0a581fb1d21168e35885a29af31b1c6bbc6590916033c6b14d658d0a133c268833b1525358e2459171090d106620c90a7219d35666378300832f065c88948c186a22fba45fc8c1117d354e137827d004523061e783d91181350e48e85f5125135060668236963b350458e8103020227c26a0c8751042042441e4be797ce225a69fc6831ad11b2e77786cb1e1507ce1e6872a828707cc0a14d3d880e12d428a84e90b06071c23f4d399c3a16f471f4d35a06a444c2a9906e95ff2bfc5bd8ac09a6725ac1e04c439726310c494450989a62b4c3dc85089a6307046ad4d2f84fe07c2695c5010f722b4a68cc3cf221d30f633c86710cfe1a145c7491b8bee246a5bbc6830cf219fc3428c6f225245fc2ef431b8226048c011429386360a4a5b4c43516ed276e3458b688e6f119439b45af803a276a08dc5af0235020e2d78082800707bc0014bf98d3a2fe240cc3a5103124660b28918967f14b459f47a38d3a1e8a0cec1c10339075e0eb8c3c9497132c5254d178402416a543c4a7150d202e81e880a8697183c1a549db8022276a68ac6131e3105060a082be9a1f03348da4d09899640c425f81b69a0f011c81c4483808a0fdc24184209a0b15148014a17824a2f32377c6ef142d340e1ee8f4899f733740004cf58c22105432690190d0216a41e087771ab11bbe3778d16996f1a2465b4a918b4a1b4c2ee833119151bbe3778a1691fb14bc54846ef8dde23f41ef4a1581f62852674c5a508e119262fa86488cfb19f437445938466164a66ec6151a391f563448eae8ddf285c3ea86ef1d091f5628987d499731a2c5e046ef8aa61bba64ecc9d063e0e620e4c10903911ca6022848a8a9f153c5d28621174d153e30d861d1745001e121805305d600bc0338729000e439c2e1854f045203f41354cb38d3a14320d3c56f034d0396072865892df01244b74cad899a32ac29485630a12078c2c74ca581aa08f264fc50d01d2145a64ec32f0541326e10183e292f7132c3d883c50092108400f850712f614323acc7590b6d325620584e89927176c58a825906e9322e2558634990b129c6874c83836a06ec10284be98e701242f9842298db004c00e81309347007401089a311b6108a630c127022a18ca62dc0490e793166103909296cf077402081da81df03bc5b3438d874a049427a8685099e13441c649f3833227cc1cc4c4b81d606da61ec0cd187701040484c378d1a264450086868e3b1c7429a85f70be22e5a29ac71d173e16bc38e8534986b008416f4c2d874a20d2613c60d17812fce0938bf29847183c13e8e589837049c5da4c1993220e3a608c4590d060e3a603c41707812fee16183b097f316ac2ee4bf58c2a0c225f9c28717692fc6307865897d7007c00a812e97cf24a40808a189517391471481511ae91b7e22a853e862b0c5436f416182c22a2a52fc4cb14bd2f3629587b09797184c22b44958806114c24a4bc78bee16ea5e2c287025a0e3a5dfc6b1090d215e3548a2a909b185442b483f907e0f541ec884c976f120c8684bb586d60e3a5d6cdb11b6610d46d74293872e0a4a5d4c3c305c12c562ec8b14852f1b1c2ca4143872e050c14b4b8f98de0b82546c70318691c3e2e8870e8dbf01ac36f486ba2d21442246c48d0a36149c290886a944f22544298c8110950d86307835106c120264048b009283250451b83d9151925061ea83cf14491be637c83d5079e289a49fc93f128105060a082c095173a4c6a681591c7528d651a83d915152e0e57288ef021227525c0c951195e24f209bc049026d21061e38203073108be117858e907f20fc4204a23879e0f545114b7b843e356a1c6c33b07192dde21b8fbc96eb11047da4b6f8b3e32925b4c4cb11692d96305828313612d8e0bf82c096a30f3463a4b4188aa256259dc2830439229608088a4963f0b244d649f582a2389a36cc43d0db11dc63b889f48ea719e43a9496f89e2108a46dc6111769210e010801f06e9206613d8834902b0c1c18488db23751cde00f84d90caf13cc4b784be8b0f147c16a86568a3f008c0d988ec80b7184c20d805a8a3b033c048436184f60c0a07ec36101fa0df20a9cbd102a634321f6c8850972219a191d13d0b0d0a66068871882bf1abc359865882a710dc67e411f8646177a031c11f1676018c2708153020a0f7c344888d1a1622520a9c51b0a39047e0318b3b023e1a2c1ef8874823f047c03180fb02a6057c1f6806505310fb634681df074e294461842998d1a0e9c5de411f80c61a2c08f829907da042439b43ed85321a341f6881485331a3428f8105020622f208fc0630d161a3458f88190532047a40ccb1f0d16149c40c429980c62c7c3458b3b020232cc421406396762d040318b510d161a2421183f719be) (ReplayFast.packedGroup 6 0xc6a6d8c4cf11ea0c6c20b83da9b5f16b434085ab063613d23f8c59d0fe136b6363860d0c9d36ae5258daa8b3b167427a40e58d8e183474280e5052d2b7e2fb8ade9b5710843aa4c37986e0f026ccc1190fb5365e2fc8b84916b03bc45a4d9589aa228a6c8c2810da2294c6b2c0eb0261354e043842096232c442e44d3587b22baa0c5c36f03152a762a98a9c9a2f183432c4d078a521d5267ac3eb041e12720c5c23303c20e4c61380390316305a66bc60f2171127651d8590873f0f6469a413b8c36127202bc6990d86154c1ce839f0d820a4409d861900ad063e11981db1a2e063a25ec71d1e9100ae01584bc991b31bc16f438d8a5e0e3244fc2cb039d190e20180fb113d0a1e26588a284eb0f0432184d1099e0a1c13a87da81eb0cf407a434f86920d3c0594c6d81463fe20dec1bd03bd31860958a5298bf0dac31e494d929a10822e3c29d0b8d3176103851098b30af415c8c4981a612ba623c0a121a124be528892e85ff019417f82ba9203080c480420998da0e3a026c04d0411037602680dc8f3b01343ce4c45809a3662011c04d004508be026822e986f01346834c19809a35925fac04d1aa50c6e026831a8053013401440e5809a03925dcc04d19e92ace0268ab2871b01341c64b75809a30624d1c04d134503be02680ee96d301346e14633809a18ca451c04d11452b8e0268c60958f013461b4a8d809a2a323a3c04d0e8d161e02685868a3f013428f46f1809a1bc2557c04d188d168602685a08f3f01343cf47af809a1eba54dc04d15c508c60268230935701344d549d3809a274a522c04d14892646026899091f7013447d433b809a0cea476c04d11d9236e02688da8dab013436a4a8b809a46ea50ac04d18891b3602686cc93eb013456349b1809a2a6a39dc04d0e7526660268fee92eb01347f840b3809a02ca47ac04d1fb123ce1c9808291b30dac1d28c0090a32f8c657826101f617244798c128f771a34613475984ce1d623c4ca15221d1de63468fe08ecb18540468306893b127432247439f5e3e8c29b8e7a89cb139441d4739874a0d1a393c111044f0134113471b809a1f4c5dc82d5004506f60de81e08e2f103c1e24711809a049c4cc470f803a0b540de42898512184c4d847018c1a28aa321c643071d1bee0a7839e8dd704ac1e046e18d8e32da36dc19503e511a629984688c871a141e0463f8c2628aa31ec27b1525187e1e68aaf1fa9180608290108b9302345fa45c186d621522a8c12b07821a141c5454b8c163fca2a4c0490ef1128e2fa8b92859f0b3c1f3d0711b410cb62a78f9886531a1427a42cf8e362da46cb42479f323e342ff8f0a845f1a243548723188d082634580ed09de341a0ffc52d045d07be35986af0c9d07a631e86431e7107168948302838317d456741af8f122e742fa8ba6833f417c500419d96e6155c5c3416f8846107c0b5c61120fd04f62178b74821b3eb47df842b1f8903d67438ddb038639c206ecfd907810306206847e817f2e1c5cf8b9d0eca2dca05dc3050d621652011c4db09b2008a05bc59503fe163205ac52710a1017e0ce86eb00bd02664fa8d6e80f323d45d74059895211aa02bcffb1ad1013e00d8b02808706bc2b78ad2806b3f1c31f8f3280530f7446c8646800738a401a8a5300861ee473b805906ee0e441c5836f00063c8c8708c5f0546377c7818ee5005a0714123805300520fc419d402981ba01a42a885c10e221c043a1810d1e8605348804003872209ec1c5836f0086000c7a182070296053433c8685072238a401a8a530f7239dc06e837719aa335c01489751bbe3c0c01681c501760b9c39c400387160dbc1c88e29006a294c02187b91cee03740348377062207bc66880291bbe00b40e280bb00063c0c19482d91dca02b4196805302963db40a6810d0df618042518f588087010c1c8827b0051010e1c8827b1c52013c7228a5300863c8c62f82a31e063b9402b8c5d0a963d0a02bc2b11515010e7148ddf005a013c722803514a60ddc021824f06520b648118ee5015a3d0c1cb80791cee071402b80db0e4e152203cc0350ed20e2a021cddf1c52013c01a8a5306ee3c0c02181c51cee1c5c07a838a80af053487f8a8a80870b9c05d8e29005a391406d80790dd2187c086814d05322a2a014c035008600a4047404f9c523914748803514a60ddc1c8838b0d0a19e40278ddf008600a413d808e809f079c0a780db005a071c05c810d20d2013c30f86e900f20b8c6d583e8809f07a406d810d20d21bec1f390991e4604f41518ee4805300d40668e911c52032c6ba815b0052033c79180b514a60ddc0278e450f7239dc06e81c103ca0434834870107ce1b847a1819f18b23b92027c0cd01963a4471485c91ae900d61c5836f072206fc714837701321bec02b804f02d6391406d80b71ea200d4086814d053102de33c86850682143202bc0990db60e4413d838b06de294c7148e9100be35d402b82a71dca3dac19d8c3503b63c0c05b8e45029e152c1ee8f42816f29440b98f6708723d6202fc029017e056c02f409987160dbc1c88251037e294c7148377016e3a4404c8d75005202fc0ad805f0dba419c08680db01ba391473b80591a2e08243dd87471ca90266846839104f60e2c1b78a53013102de846839104f60e2c1b78a53009e026602b82a705623b947b58f23061e)))) (q (q (ReplayFast.packedGroup 6 0x27ac4be8aa714ae2d5c570835b16a113462f8804d09a242c42f885f9009a3f6c52b8a7d1fae25fc130840303e113462f885f708733f6c53942699fca232a05ac5f10bee245c5a789bd194e281a03cccab17d636aa02bc36b13b616b46d9404d80ae17dc2fc804d00f202d45d78527035629dc4458cab071a03ec6578a0a816b01e402685f90bee015c05a82690a4e1d9c4164269816a01e402b8767087102d603c804d0bf217dc02b868b175e144c293858704d2134405a88591062224c424895705921a742658cab14961d541e683a707ba045c2098f01199631bc3ed4269809a015c2fb85f900f22ebc28985270b0e09a4225844510e632b443e8879016a065c40f487d9be2104c20d8cab02260c6c14e85a08b0f29dc560888b2062246c656819716e113462c388fd0c9a13446fa482d91160e344164873929e293461788ce905b29dc1668a0a8ecf169434e84cb0a52292c3aa8413045d161e29785a284d31694134407980f206ac03c80570b4a09a402685f9175e1114293844b0a42161c44146d9850623ec69b4665850630b22c3c993164e40c46178912887301342fc85f71c1901e602685f71b2e17e465f8a76809b01346d6804d035601e217ec2fd0ca501e6026807904f6013403c805719d610e4354836b178a0a1e34582868873013403c860f06a20d8456f83092252019415d427d8db21d9c8008d8680f301e402680570d3a199413786bb04fa071c41687a308a210e415282a71ae509f6026827d04de015c1a883a70b0e1e8c1538861936621166ba843d1eb1161e265869d0d521a2c3db8b150a8e02843b9858701e244146e1482d8a56071c3d182a5054e2ad2332c3510c1e0c0c18482d50cca40c4295882d0e1625ec1604665874e019416040798bee01341a8860f00ae01e413086650a4227f48798ab88ccb015c03c826f07ba2504332852b1e8a0a943d1831b0f6120b62958db0838f0c6c5e64079860644a415c82bb074e06240be87b0809b01e402b8baf0a26315420d860b0c9a169410e869d099636e411788b907ba009402684f480f3015c03c81c7128e20b4289869d099620e664f8caa905b17dc03c8057038e3f6c4a38ec71089071e03c80570fb200042fb81c70ccb3f6c51b8a69108a2dec51241c7a062015a03cc05700f2071c2fb838d175e144c222852708960394416881b185e21820e3c0790bee071c517887c838f285c02b407990e61b1c2fb80790cca232428984450a4e112c0728839038e206a464c8731fb601e2332c05710e601e434a85f70d8e14bc0728fdb088a112c33281c7126e30bc4ee4665968a23a20e3c35b0d2a17dc33287f708fe258c67281c706f919965a28ad480f31a4403c8a9901c901e62fb8baf00f21114332487380ae17dc439887d0a420b344fe487d8bee3f6c439ceb714d11f6629085270bee40c443e4665929223246178a4680af19940d580568547123435140578cca0a8c02b85f90fb20a0c52d86951302240c6168ec510e5240e2fc828320fe184458b85a504c6100c52d8695120630bc22586a28fb30a8c02b85f914b627bc444866500ae0a8c2fc8a5b13021f643e2907f0806184458b87f712063f6c28985270b4621ca3fbcc2f08963f6a3ecccbf169505ae141816a883f04cc5d642a38a36015c2fc86650b4a25fc201840700ea3f6c52640578cca0874141869d175e144c332821d18aa012c305868900ae039420f901b0fb22fe43d189e90a0e18bc15191091925015e28980ab10221fdc1ad805693d31b1c30589d70d52087462a804b0b4a1a2434e8aaf0f460a8c5f7486d880625fa3fac6c71a2d062e1d2868d0fea047433f818a8ccb19944f48baf0bee17e4436851b16a62b7e346827b11b20e941b08b77071119963328ade968b0f5467a4aa586762ed252ac0a3053e151a332c9e91c3217e42fb83a50cca111429085130a3629545a98aa5168a0f7407283d9083a3cf2332c9e91c320f742fc85f7128238347ed85f7146e252452a8a75144a1994534852d01ca107452384071ef919962fb8c750cca0d646e787f50432232270dccc5158138661d2868d0d520dac1a38a5304e20a040888633116938367ed8a7695bf17dc5d7886d8a4e146c43649e9975e144c2fb851b14aa27a41ad8adf00af0f5402b4e058c5a1792701c41309d525f62f8897c9bf7104403a4df981da04c246dc61111b528462fc85f1142134de1418d369be337c46fc83c4986f18445e98a39022e30da6fcc4cf09a20a126fbc023097d0a1614282730fb537d683f89d7050a1f6a6f9c8f501ed37c622c8681078934de22c8c110b4e16a46cc40f7863603da696cde7186f193434484a10d0219ec33a8c369a431dc421e84351a4234da54fc2db064234b2475d1b5019e2a7a43fc8eb042a086443f404781d204bc0238de69bdf201400d4de788b613ec6f0c41b0de1377e3ed86f10822406246dc45b0822236a6edc64d082a2f4c25085a90635374e2958a5e9b5b1b1c1a88bf09af31aa447949478d8e08cc4a347bb8d521eea33bc6c71b5a183433b8d78937b17dc4de4b6d96da2e526e7c5830882138a6e6cab30575372e63783029b8f008c1ca4dc58662151a6e1c4cb0a21069e26981a692e32f644b887068e0b13343824db98c5a17726dbc2d5060536ce34085ab09ea36660968d989b6336c427a83c5081e) (ReplayFast.packedGroup 6 0x249626689e10e0d2486201907492370b0c20249178b4a276a489c5310a2d243e801801a921b04a408b86f0920706a4480802891ff2f5c522884c86a7183c0518353187a0c0a47ec1ab04fe184c6de830291f72e6c7328b9491d7030c7b948398d3a132c2948838875b2ea41d6428d8c160a344d548e98d1a2f02375cc190dd523264648e6d184a2bca418c68510611a8e1b586a291bf19c45bb41ff8ad607fa2d7c01f0b5d233e2d38dfa9003133c40048cb8026268a339c06d0ce523064608984919323a440d821f12191bb636386ec9183146c88148b980921d0245bc60f197122d614f8349056d22be09682869153210477f48938612224c18348a58eca1724449c34905c121263428383109110960248424911f02bc4b848878d0e1c0c277818690fb0a0463548798816102454b473d8d1a316c562873c80af1aa402b47278e4e296a439c8df124a233c66288a890df1a9c26988a290db32142884863850201241c848598d0a212640088308677366419d8390908f0dac346873d18b60a045da42d1803e0b42418c36d1b32301c4c8482f9b220d1a416c04d07bd1d9e1d289910ecd1fde267822683d31b2455f403583d200d212fc29d04bd1f6614f879f802e322c64847678f5e0074113472796ba26046628aaa8d6f16ac56e46a3874a1c9c529417782ee165212fc2d504bd171e47a82d50b8d134668284d08d2b06a43ed469395c622d202fce731e8235bc7a38e891c4e14dc02f4677810e308a0d8c1b11b8d149e0d8852709ee1a143794527836213ca0e2c1c5057513ae00d84f689a31bcc3234439851a0a0c4d543e58366283a09cc13907150a262b38ab284d30a24140827104d10e360d384d30a323242168c4d50a2d0b36342836f0a2d0a261c48391024e2642134c71113220e2a104c20b040e143a085c36b068e042c64d86d082170dac1a38a29073103de1b68208816b1a1425f404d809a03dc38e80b50bf217c453e810b05120e94134410b809a03dc2fc85f114fa02d438e810b0cca09a2085c5f901ee17c4026899f14fa1c7405a8921059a2e2c0858b59071a09a6628888e821717e407b85f1009a02d438e82691662146c08542cd8bf217c41348b31096a34f46178b59080634da134c5f90be229f41418a39082a43a45ac40f7809a02d4151826901ee182c14189ab15521a0c14640f78bee01342f880b5054629cc13480f703160b32151c60f06c209ec1a8831f06120aec15c83a500c909a615180b505a209a4305864d13ae366465542d1854602d407b82830c1633ac6f342a38be202d402682a30c160a0c7f98aa908061a0c3cf82d10a36149c43742d18d4625fc34942a385a20a8c2f885f7009a2d3c48b89971656101c5958fa708a61d8c5b642d1809a0a8c16880b505062aa4341879f091a17c47ed8a571196292469e8a6a85a317c42fb8b4f122e2cac69e89bc85470a8c026867685470b4434a860d01ee02d405489d71bbe0dbc3cf82a285a3183407b85f1016a01340558a5710da3fca07bc5f10bee013416840dd898213d205ac0b5009a17dc2f880dd1422281c00285f70be2281c30580f71a92105440e40f78be222dc49c80f713be01dc1f28445089611fa1f2c5f1216103de2f885f7140e26d434a83e5105903762f885f9016a013406e8a7d0d2a03dc35185272062223a16ec415186d03de02685f10bf2037453e85f7172e02d407b8a6f0d0222ba07bc04d0be217e406e892114fa17dc5cb80b5133e03dc28984451be21fdc20a8b3081ef17e42f880dd009a1d9a06ec0f7000a03dc05a80dd128e17c42fb804d14e60b36628888681bb02d407b804d059a182c32686b71772037428989d709d5037635b864d0be2275c3ed81170b5e03742018fdb14d629ec52482dd14c10b362f885f7009a1f6421c40f7816a03dc26886c7118217c42fb804d059a29ca268c04d09a2161c40ec60f06a2352413f88eb0611161e30784151a9113462f885f705a329cc65f89bc81ef02d402682690c160b441f284d10d6e19342f884450a4e112c4eb88f501ee20744318c2f105d134602680b504d20b447ed860b0d6e19342f888cb13ae23d407b88470a4e22921f2c6c70c16105468b848f21c207c2168c2690be202d402683e50d2a0b44268844508961484487898f185e2c8a268c0b504d201347ed83e485a30b4405a43e58c1619342f888cb14d629ec4a585210f26275c45287db108e044c6ed8a49096a01dc617847b080611545ec8a6084d317c42fb804d132e29cc48b8695179e26f45d78513088a03943fb8b2a816b01342fc85f1016a2d6428d8766816b134402680b504d21b1c2f885f70b0e0f944608b4e8b0f17c42fb88c1140d0f9636388c10a3617c42fb8fe5122d02d6268804d016a09a66ea860f0be217dc5a7835104fe1724184808707c902d626885f1009a02d413488b713fe0d4413f8d15063e0ae415d83a70312060c4e782191d6909a602685f104d2295c65f8b4684d301342f8851b04d11346268804d0bee17e42f885870a26146c2228521169e25f452b8b59168e1a2430580e515de2c4c3fb88fe8b0f17c40268587216120b65e789fe8b0f01342c385f90be21d9e7ed8a7c8b0f17c42fb84d10d5201342c386c7196e10e2134cfdb04d1161e2f884d1009a161c7ed8a568b0f3f6c000826889a301342f884d10a36)) (q (ReplayFast.packedGroup 6 0x17c079828312ea0e2433c89ee828312441c5836f07220a0434186790cfe0a0c113805f0d1a06ec0a581c3015a02bc20e8c270e9224cc0a041bb87160d6456581ba838729440a580a1011e070a3a0c5990b6a1dbc205887914820f345684491844e0f7407982830e8222e424887c5018620b4343c7ab0a9e3d2a079c227129e03ca283c5f90bee222a113c161044e0ca6194838a844f058408c8687078a089c28347059f1e360c21b8f868d0f1a143fb4227881e089a0b0c52900bf017c13d8161180219fc342836b0cf2208c05f416180be30040b082cc8a07272c382416180be3344600867f04f61a141b586791046258a02fc05f02c20dac417416180be05842814035905a1df424680351049140e416848d07ba1eac7a244ed944e20ca0b0c05f0a6104e64a48ca910e102fe45c893680bf20b411c805f02720dac1a38a530da2042c07d84bb032a028c4b780bf02c220844428c3910b502fe1b5810b068e028c4b7834d04e202fc64e82be89131eac7a18f49089610d47c342cd8cf20b3219dc85310960d8c0ddc82d107e20cc4298c75112904e61ee882d0f56206a079c3dd105a1eac218405f80be0dac1a38a53021609c414182810232366405180ad11ea023c32481390e2e03ca09cc4f1027211940794139891203ce30b81e8817f1aa434e84ec80bf0f7419d826104e20a0c14088f510ca007c02f871900ca0a9c052877d134602fc38b80f31a7e0a1a05fc05f0e32028409c833b04e20a04432877d054e01941418261017e0e2c4008d3f01e720b438e8f6b1fa228ba05fc0a1014a20b4346838509e203cc34e867509fe2b742a7870708a602fa079c01f07ba268c75287051461017e19d82710502219400f88f500be03cc2be838a81e70a041ee8239070a06ec0b080f28377007c346814b015a02bc3a48bff134636540a0405f867609c41408865003e23d4141823900be140c4008acb012e06ec5ec8a450cad140e19d828304e20a0402f85030d3a1a1a281c33b070a0a0c138828100be23d42818687847203cc38e88288a071a344c0868680bf219400f826107ba1a340a5805f0a0602bc5ff86c922e60e144d189fd0d690cee1c48ceb0d0a19e419d851681e720fc41688331042225c442885b043203ca19dc38906da33ac19d8391025a291c38c877d06da2fe405182a118b1291e1c8896389e224da411c68d0e32019406980a3140d207e37c85ed1281206e7a48f3f086a3d0a40bc9631a991d2605680a106ad19260db8646897729448a483c2837720fc1ee82390376208c63e8817103e206c25d864880bf21944008097003e052c5288749014225bc1ee82390386291402f81c30806250445f8d210b75070e1ee81c3117e10c251bc357169128c60a585711b8528be5d38ca9173d289639b87da942319e4342820b18b9283e16486210c0920ae52e8a671b3629c22d0c0ef0b421a743ecc7d917f120a66bd8e9702aa3922343c2490d0d02fe3b89065017d20964d38ba7159e33145424823904620944158d3510511c6638c84af00760e42505c60b08ad281e5c783009017154c4054913803e1a7448949ff864e030c6458dfc93fb3a94244861681330264721499b933629dc70d8b9a93df078c43549eb98ea27a64ce85f5134d27860e08ac293471a9c356802514b2268a4efcc791731277648e8b731586263e0cb8a7887670ecc541497f9f86263c6d4494b8a9e3dda3b8c97f150505a60b485108a0f09f43b8858482d305a4283414783c6051c0a5417582ea007c23748839a9614c4424838e8ee313c411544479d7210dc759415b9a72056c0aa8e06888b111c2248451088a112c6c444318ee2220c21884431f091dc67bd8d7d086e3de20e1c7711a3e10c45188bad1296070c70549bd883a11224dac8691b2a1f6a4a5ce1308623852223c4491296111c21f8da0929736342268fa89063007c2114299853226f2388c12b1061116622c8c110b52169c3884449936a112422084431b4911266ce84491f8916f62de8d44910735fc2158d8090c7218c1fb886490bf2344538894b150919063208afa897712ec44184b710bd25fe4938acd032e2df2432c99112fd12ee25a84bb10c9273e4e785cf0ba23d824e7cee30b9a3baa23bcf6b1eae11dc6f142ef9fa22ce45b082ef172526f68058390936b3eb47d2844f1b1526ce024842293570be41e3496392c63a421d9c927159a0ecc5be49a3891e11b24cfc01f002a04c24cbc74107211c5630884110e29264e2a780c31f9d0b3e4c18d11133909f613e82ce931f10dc7e5496f8e3212bc096839090c321844c749379c6625bc6a38d749063103c49b42279062089a320cfab1aea10cc6b94035806a3f3c79b86411f8913b634684ec931f35ec7b584371ebd13b61b58a53130213b24c2c6830801260634185ab0b5a25fe6cc838a92fb42d44cf497b8592260a4b8c4b5167125be80a842b1ae1258e2218e8a91d7153c475494f809225bc00f813089db13b434348b991720e424a5c4bb18cd252620584e30cc216d205bc6c7052e252405b8d4092930d9c7424353899a24941fb84f2864317243b28321171d0d2e68c8d31058902461a98091069504e63b481388eab14ac3aa41939a1e064a39cc2830e71240e54d89030fb520760d5881c928f106c3788aa8927300841a88bf50c1e36da49bc8310715) (q (ReplayFast.packedGroup 6 0x23643518739048a023c529802101de0b8400f836b0362026c32484bf0a0a0644636810a81371bcc04d41b185c2024402f86a310fa236439c8245011e19d456e84030d1e1a34529802101de007c1b586a91146144c27f81b1097e19220d8c09100be1a8c01082e114a603ec39c902d10fa06c417a869f09d20b0217ac4e905e90ca636086bf0f1a1b942ab8e5314e10bd65a681110aae2d0a170c2450122017c351801f11b20dac232810b015a1922047c36b0d521a347528703177e042c05186b5011e18344fe42c18be217dc5a742b78d8e1272122c05f01221ce4816841d14a60914086c10d13ca0adc7d484331f4104f605583d510210436086813d1f4a10d47ce42b7887e10b47dc424582fe09f2088c2f515c902460888c010d0629bc04841779b0a3e4421b8f8a81230444600867f07ba1a340488177184e20b43d5824504d7153c061871d1f31091602f811104f61a340488c010cfe05dc613887d0ece0db42968bf90c2a1a148bf89ff060505de088827b02ee0d44307907682ef02440888cd101f6017c13d882707ba1074090882d02f605dc38e854f01863ec20bbcc0106da19e433f868519a209ec43e814d0d1a0ddc2e58177048a3b320bbd07702ee0adc50341778d6222d40bf8176848b0b8c1a4851d05c23794783802f048a09ac39085c3211a1b746d387451dda0aac6be42b78e160b02048c11119a2017c13d8c010cf21a14048835106c244a415b817f02ca1432048c111180219fc04886c90ef10b3e38e832c8243250416c84bd1929024602f811104f6209c600836d19a20f7443e882d01221eac20e812102f7119c2038b5482433dec1778fd102f6310c74d411182422d94090811107ba017c43e868d059e309c30687670d4e0094416846111e21eac8398240859f017c08882cf0a0e107441687ab00be21f404b8111059e0f742338f7f1bca1d9c01083f105be3c1c1948261189e269459b8077124d0ca641680670f560f741bb83891d9a0d642d8802f05d209140a0879712a209ac34c87210cce131c2a6412180be21f4194812105061c543b3412180be20b408887ab02420b3c41687ab0722098428b87710a5a158c284451799521e1c2fa872687230e441c480fb06b2050420584e70cc216d40d789eb03810ca602f811107ba21f404b832905060e441c4867906da20b416f87ab0a2e030c2a78ded1e1a3b44174904b1341145e83f86b10da61c34548829f0efa0d5c5b1858c86530ca4283c941105a0482281c82d0a9e1eac8258298897b1eac28d82d88653017c43e809702220b3c41687ab07ba10742338de5065209841d9c5bb189e06ba194cce30d1a0e441c48ecd01f61a141ac8679191a050478384e705d219844f485b4859f14bc16742d98fe60f3c1ea8a1e859f049419442bf92821be440f8740853320b42a78b071ca629fa090cac314f22e741b182be82230444140828304e2098414c805f105a1eac09082cf0e6e1eba167c3b313ba1e1c5a68a5d168634d45564121853204441308283105a1eac167828104e2017c09087ae859f0b3c4ef8b9c859f119c0b0c967189e2e8a090c82d05320444141841d0f560f743d182a7086104460b0838906da1a0c1ac805f0722048408880fb05320f7416c8aa9105a1eac16f8141059e28941d982bf192a23040558515198a2af2167c41d012e101c7668de51efa0b3c7834407880e102c59744678812102c58c42d982c20e241b6835900be0e44090811105320f7441687ab08ce209416f82d90e2a1eba233c7ab07ba209416f814105b228941d98d2713b90b6604b8fd11d9e3e3c6f48f09059f0ba44604169998a2e720b0c51307120db4341835900be0e44090811101f60a640b08aa9105a1eac0b48a250766050464a82bf958631d44ce41418282260a0b4c38900be0f741c8868302fe0a640b08aa9105a1eac15f416180be0e440bf838906da19e4342812102220f7441687ab059e209416c8a2502d605840b442d99fa23d0a167c05f05320e44088812107120db441687ab06b20f7416c8a25104a1dc44ee85f5059e34440a042d9872205fc15fc41d08610a6650b805e844f200432b84670ffd085e44b8db5112107ee44a8853112e307441941c3842e085457c416182c215c480780b1146d058605680a1146d02fe7858f2b05ce37aa030c8850432216a02fc05f017e1c6414c80a100c21dcc0b081c3132e0a0c1538297057e089a0e1c05f017e0a6438c8161014a1dcc03080a10146070c1388283054e219447a801f0e2e13d41e2838510c60fec13d85950d8e07ec16c85030c6a20b43b88d690f5614d412341c3871233ac342857c82c302fc38c80a100c205844cb82a7050602943b980651346070c02f449188563dfa211c435085e3dea0e1c2bf0d1a089c613841d03850afe1b58a531aca191a113c1c3084620b43d187ab0979070e0dd8f431e92110479e41318a0e2cb205fc0bf06d6294c1a3828100be070c113813101d6191c1e186f303fa163a0fdc7630c91070e05f836b14a60d1c1408c0102c204c407586d081e70afc52a8c9c817f03cc1c5836f0cf21a1405f851681e702fc079828307121a1433c8c9e81e7089c4cf89b301e505065af8c75155903ce22280bf844e03cc13d80be81e7017c0a080f30716051c342867910d5051e0fd8146837720b43d540f38282) (ReplayFast.packedGroup 6 0x1cb430b863d11be03bc0ef81e119a61a940fc834e81df09ec01c83a5010e0bfc3ec87da817f1a3436482410d6a0e9434e8c190dd604ac2e58777110621643bc8481090a1b5415782a5224607840d1823d0efa07ec05f81af13c227a41648e231c8205446b040bf848e02fa06bc15b0b7a34ea02fc1310bf217dc57f8b848087015c09c80390d921a74265804301ae0dbc1c1805f044e03bc492405f80720e9409c80570b0a010c41687ab0d92035c1c1836f0996144c4ee907500be04c425185f510be2bac5bf410d8bea310a06bc3dd105a1eac12089db0b2e16b42d58d99071e098413d86170a0e2afc2db81110bea21ca021c13900720e942c284cb0d3a08e402b83dd0d921a3441687ab048228ac3bc8c8d025a21241258c0713b60e3c20184850daa165c13082af054a043406b81ed008602cc19a81770c3206bc4f08c9713d1015e09c805718be000202bc36b0d5204e401c83a500ae144c4ed85ad0b5620b46cc8bb504c2070483a8403076507065cf88c91a4a2e1a02bc057027106466cc8aa4827300e436483a50d1a123429889bd061604e41ee8fe1105a06443d588250bea042a09cc039074a123429889bd0d921a341b58cfb03820e1c13d8261047214c4246882d0da229443cc8131027222320e0c0390d920e942468531137a1a3467d8bb502ea1122096c4cb07ba1a341c18119025a20b43d58241114506e6177817b1f49017e201882d00be195c0cbc9dd1a161dc20c5c9291c222c320bac99f1365048601f8575095d040e061882d07ba040a08eca510a021c1a05fc0bf0d9503ce45f82d901e60482088c5f7038217d4542819716fd04364168771189e141a085c531091a3e4a081c7ab059d03be3dc80ef190503ce081883e80bf132443b888f0ffd00e6346805f0072043408886ed02160dac1a3834d014609c40c5871901e5044602f80390d1a043441687ab07ba062c36381110c1a309c5fb8025048209a4230806511e1044601c81110506017c41687ab18a60f7420e817b1e79044602f8039021a1b1c1c4867f196e19e43468c270d0a062c08e817507121a1434188c5083a04420a3c21710960f5442d410d821a06e41b5834714a6017c60284bb007220dc141826118023184416810b01461c6438e8829028d06e608680c3105a06c61ee8686831f02c439f90ea828f225c4468c5710e9043602f868d021a1aa41b5834714a609a414081151b29043602f810d071230141c58271050204542d08268821b1a7401c805f0d0a0474086805f04d21a74342836f02832fe43d183310f3d04762b18dd90719043608e852d031d00e601c836b00be300400040ab81622c1201cc05f04d202ac01c8c0106c2237c151403980be02ac0028039105a1eac1ee810d08062fe40c8814111ce33bc0a341419f3217b40a38ac8821b008416f882d07ba15442a587ab032204345fc88e70282102c0a385ed1efd051e4d08ba3198a29fa0a0cb5f0c422d6a086cf811e1a102c0dc40ab80720f74055882d021a233c0a08403059e1be41028940828300e4055805f048a04341ee88cf004205040a3899b03623d2a0a3c5510042050461a83dd049a051c2058f7f1e0e17b42fa897d174109361ee8f4a848b017c2a880ab119e04344a082d90df2102c102c81f19d906e65af897b155906c630d8afd11f629d20a3ccf11b75050613d88a4821b00e45fc40ab87ba02ac012805f105a00e40a3810d0db219943d5854f0281043602f83dd01560094086868d083a04ac66886170371051e34687cd147a1b2460086170d690436055803900be15440a3838905062fe408641478d0a26120a0c531091a3e52086c3dd057e023a055c0390a060ffc126408f811e108c7bc84411f09023e7c584911f2100e630c83dd00be00e4047810d0c1a122c426848708061c4413488cf105a1eac0a38c05106a0d641308141036223dc05541b19f0e3e3c21a8f92828320b4289814083232b0c53c816982d226720a0c7ab0a0e05040c2c4e909be138a0a3c0650a621612086c3dd011e009402f80390d92323c061810d090a051c602811d0d0a19e4341836f037a12fc2558932828f017c01c871104d20fe4489410d80be1adc134408f80be00e4134882d07ee154423284530c32023c41540918146029431b403980be02443328c0500720434341868502231004134410da0621072048c05f012204444ab8005083a0432088c0910b0a1df438c409180be09a4048827b118a14c2048c091002a007c02f85310256154460c838b028e26bc33c851108be0814868823d03c1024604886190b5604420a3c1470296311c0f0411180be20b43d583dd0a621a74002812b118a178c49782a70132026e44a883310a62c7c44640918122017c298812b18320e2c49786790a2212ac605863701463712048c015003e0f7401c802500be14c446282870ea60a9c430403980be09a41fb810d00be024441a8261180a19e408e88190cca09a41fb855107fa0f7404d8431007206140b981d901df12cc288409b92821eac16c840b178d024602f826907ee1544298810c811f1a64194405f85c2024402f86a3003e0dac047852d0ec6026c324408f8122017c43e8a530d460b8412280fb0e7240b446c808f0cea1a3c56e840301de05fc0b2850f0aa604440558f171021044641684e9022103be02f887d0122))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3f7801706d60e945da802b01ee00ec15d8355009213c413e40498042007405f8049100e1cb43068d6309a2143a024c0bf0c921bcc287403b863e035a015cc9d012200ac6e6403590b6070c477401786d61aa4003868d006a005c13d867701ea1a4c5da4017806a001c59d882d06d6000436387bb002e18bc31688a916d228a44d882970c962a4c289841d010600ea01ac00706d61aa401c83a50d1a00d4024827b06a2183c1848bb500ca010415d85db162a17642e38df880930dac00380350c5e22a401c83a50d5228a416d902713b603da01dc09b011d00d600386bb002f001c1b580351c0a35a42d68017005702b416d8840802f2acc3294007800e20b40158ba7161a2a1400b803b159e2a140d58cc5134d005e00b882d00562c34542803b8a9e394a00bc03b002d00ae0158503000e20b401587ab0356022402483a311ee2542024c61b07462692015c039000e0a0c081802b0db200ec22c8403105a0e9414c8db507960f542e0884b14ba298c533403b800e0a0c5da81150db2306c1b586a90d1a042c3e2402b8206001c1418bb506d620b401c83a5002e153c01580490076104c67584ef03221c8c34780f505321b041ea80f311a103d616a80f4807735941e183cb1b6a0a62015c0071a6e00e400b836b000e0a0c1d280f7193a00e41d28007050603dc5da836b0d1a098c7f986810cea184c4db8d65007600aa00bc00705062ed41b58039074a05ac2d287c5035608ac01a8ceb002e35a2081c82d1616040c583859f147e1a6430d836b0d820f2c1cc82c304d9040e0038283176a0dac34687c50092040c36c81150d52042e6ca816e820720b400381ab12d20a0c3e2816b105a2b6c4778403076d03d613d8bb506d622a41e380a3069205b418081d5187503ce732884b12a2085436740ef99ca29fa06bc29b115102fe52887a0811320b44e84061945222a2015c2bb118e00ac1cc4017831e005c6c98c8b00872c0c3244035853e18c4454402f91c2214c7088a9480571dcc3ad400780720e9401a871d105a030c081854f06d6001c5da8e39056609ec3688147017e36a2003c0350072040c1b58007105a153c06181bf0e3a00bc2b983a5070e049c41b84bb1dc23b0c72f802b1b52019415a84af1c023cec3b986e7059d001e01c80350e3a0e9441680c30206153c1b580431b52019415a82b3055a380479d8bb51dc23bf425d803b0486001c72f84af05261dcc1674043806a00e4081836b074a20b42a780c30e3a01847d880890086027c5da8e3904f61b440a380bf94a2054472f409f89e205d2044c44d1f950186416854f0186110c7e5403580720e9401a82b3055a01840448753071d022601d84af0efa2b8c6b44061807200d415982b5074a01940448bb500c2027c669406180720e9401a82b505660ab44168089176a1eac1ee8065071e0dbc69f80170efa1da411b814b18fa01846a18e2f1c9a053c750408980720e9401a82ad007612bc3be85e4806b00bc01c83a50d1a00d413e808904f6035c5da838f0d0a19fc33c832110721072044c02f006a314c06b827d006a20b405f87ab07ba0904044869d0e790226346802f006a09f406b8039017e20b43d583dd048210741d286850cf20dbc166808902822642044c045011206f42c58c650ec5035e13e803500720e941c3812b024e04544d988cb0b4102fe34686a906d62ed413882810da2240c0d48d94813f237c1c7409b9602015e1ea8a78806b00bc01a80570f2a32aa048c0b10156181a030c13100c1015e0178d07006b02fc20e809f012200e401a827b0c2a0e3c0e282a90ea500d605f8403013e02441ee8039074a20b40798585006a015c7178d85032e05446958e4c806b00d404d40bf81220f7401c83a501e610c202bc05713d1027e01c8091074a0f7407981750861015e02b8b9f07462c02048c6a90d3a211c13e40619042225c42d80f51065015e2fa818a806b225430d8896805f00e41d280350e3a015c03282b505660ab4030802f0a6204ac375834103c100be0df837712ae123476f8dff1e6e3bec017822905d6090c33e40618206018438e8bb5007612bc048809f09e220b42a78fb11f9610ac7e1409f81221c74416854f00863f2c2198fc280c302fc1b58bb5007612bc6b2809e80af00d40818039006a1c74111868d0d9201841d2805712ae04ac49786eb06d633ec5da89090e5a25ac0d28a8d0d1e13fc4e08a99028e035c11e8773012205dc35e897e80c300d40818039074a00d438e836b01de2ed413d882d0da2294403040ef86d61c7425d882d00c308e4061854f1d8636a472f815500bf018441040578e3a12342988043905a264a01ac039074a010c15a82b3055a03bc01a8753152500d602b8065006a0e3c69f81e1002e228201ac531091a06fc1ee80650076402c25780a5134600d420e81b900be042c76f8ebd1e6e1b9c6ff40358a621b243468fe1006903be01c83a500860acc1568057017e33ac077838f0d0a0db43d187db007e0f02077c057017e33ac1ee806500760e0c25780a50c66268c4ed40bf84720f74246853101e63a747c988c900be043202bc6c90d1a0dac5da803b095e0284323805719f604ac20e848d0a6220b40dc405781d6028443781b6808700e436483a50d1a04e402b83dd008604ac3758c1912ae24bc34e882d0f56090435a80bf12d6) (ReplayFast.packedGroup 6 0x1c6c1be865f14750b361398b7905322b243548b071b5a1b844d08b9904ce0fac10787751cb509ce1bb827316660b3c5cc82cd174a36b43b082db86f6198c16cc4090b710b3613982cd16650b3e14c8ac90d521b845d282cd97460b2622a83c884e72c1c1398ba5074626841f583e9041e0cdc60987830b9109ce14c8ac91b5a1b1c13942c1a1e609841f4872f066e0b0c39942bf8e6a39846094299851a2c1c1e78299028f356c1078146857344cc19b8b10854f2ccc2ab8ba31fd20a9632e834485472c1c42a81ad0d0a29fc58d84f8853f0f5453f429992460d2c58341318262073a0e0c1c1195e29fa14bc40301222242149c77f0c090a360038a1284e71e1408d8b9884831c141398240851723440848a5c851309845404283800e1bba0bfc17f09e22bb2140c29b04ae22a213ec92b203a24b213dc01313d90126024827b087a10d46a8427b9d5a113c6a74273889a10ec7c241b5905a2a120c3c1bd127901661058a148013182c46b846f0c16235c00480590ca5035614582770fb501262238d548013002415882af10c1002600483370c16235c2298aa908b6087441685a901aa106c002851f00922764585404987d20fbc0248219117d03563058aa911ae11ac057868308b6035400484b3203600140c381b5071e006a06ac60b04e6035427d42738c16235c340880509f1035630588d708d6129c27c84db0509002630586c717de193c45984a91c12406427d8009009609cc2a280d5182d09ce14484f904e6008a138c1e103ba03ac4724269849e001c14742638c360f2436285371a31097e33883c6848b099c122424d87ba0092123c7b70c8d091600389ba838b20cc164885280731ec407d8007140a071448a803904c209320e2c24709960f142018a5f170e04b40038a05038a09142518d0b172100e60df8038849b0dfc1ad8a708073132c0038a05078a100c52f8b87007207164ca8267189e2e4201cc4cb0b3a001c12387b1025e04b43ed83c50806297c5c386151722342c251803906a2062c14e81c502fa0ae2123c007140a1ec40898117110a24546588a70848b0d445fa85c884870eec62042419afe10cc6c04237889e10d46bf421183c208440ef422b95b20f0a114c0111061089e59288328447135456e8511094e15c210dc3ed112d085e18c87db0516236a108c1f9194908162948a5e8153182c4eb80a9119e1f6a0fdc4b50b0107b66f08102838729142454119823222ba0e0cb5b0212248a0dec983021222aa0dccd0b092a180a0d7c8ab020220ca0d1cbeb1001065e0948549078106463bb89d282c3100c1308160831f3f444b88b92831724e43ed417588122cca0b5c4ab0ca5006616a801882d31a142ce415b815a02bc31c40d581aa31120aac1a9078d05460d4810f03b5052e576848e828f1e24162414184ce0bb209cc3cb068904c607d809080f314a403c41218b5a0482096c4cf0e2d011e0238132824f001c38f412186e2097a08ac01f022a2dd2088ca451bed043633d8456821741f455441038d0224341e040f7936a1a14288405b80b6380a07ac3230e8903ce79f8f43086e35ba06bc9f313ea194a05fc6c717ed026e43d845510cd024629583da811f2cbc5b98455173902265c3891d04322c02030c33720a1010e09082ba8077132c69940398bda2e32017c9a51a16267200bc853079a212a003c017005e001c59d82a2802f00e400b8007005e0a0c41687ab15521a0c2cb860b16760e9421c803b09da010c0308e11124e283c49140619c2222aa021ca2d11ce394a01dc82d12d22c1c5858a0f152900be00b81bb0086005c1ee8007007200bc307808e805f00e400b882d00c2010c1ee8007011200bc0df808f0c1a00ec52787b3145a1ed453c895115060fac108821b05920fa44d68c7512b20ce4311836908aa42141da403b800e20b404480610c7602440b483eb0422086c1b1869907d21b043618313094a135c1d0840500d60c5401d90568123001c01c801707ba010c017808f0c1a20b404480610ae62b34561895b15420fac108821b01221ef43df8acd0d320fa436086c30672188c6cf40918dea314c556408f8d8e23a412082b50cb100be0448061105a00bc70888d0805f02240308039002e20b41d2802f1c22249c64088aa811300e41d2882d002e0cea030c017000e20b451f8a9506c601845fd836080c3005c044404380c2005c41687ab000e010c5c88abd14e232044ca827b0c1e2b5a021c0610072005c41687ab000e0e94021808f06c20b0c8198fd51095023e0308017105a1eac8198039074a20b4021889510663314425404380c200e400b882d0f560e940214061802e20b40038b0b147e2a54030896912360d82030c7ab147e320454a4049944628d201dc5990d321b0426b861f0075010e81988528077173c2db4035838600d410f891480572c2c4938c391721005e0158007002e0a8a015c36b000e00ac01d8283051900ee003802b00021b1c346801706d61aa401d88f30a26010c4f984ab0b19010e01c80070056000434686a9002e00ec4798513008601245da4043800e00ac00086c706d61fea015c01700720e94015836b13e602c40578091095212ac030801d008603da01dc82d173a2e6453c90a5160100ae00b836b000e00e43f7803b0506182c4eb802a807700e4003803b00930abc329403b8072)) (q (ReplayFast.packedGroup 6 0x100c51c417786b6394c7558be3203a12940f5900c82df20b45024111905a2af206cc833127a04144c140cf83662542063c101122902a6008890e8137186c377408b905a20f203fc5ff0ddd01c649e8983030e404202ac09b1129012e31086ee80930a2c4dd402f8d8e182c32c8b09055e0ac41248cb68047219c4b988208023008c00886c7000200bc306804900fe358c01186c7005e012403f8011048e012c003800108c602a4363801b002a341441680130ffa0d642a9845300e2013c34b86c307960eac161882d00aa256406c407f80fe0d92038c18d0f2202ca024c007009101565808a7901123392025c007005e2f64024804106c90126017860d02de121a017c011005e103c12384170f6e1a9c143802f082e001c0b7818a805f183412d87290046096c00886c70002091c357860d0916358c067865308be00bc1b8886e805f004412d860d00461b1c0008d630916033c00382470152194c22f8619019a41cc02584030d5e14cc23981110fbe1f6c2a9864b04ba0fc4437882d05220d6406c808b005e282403582c7009230a4301404989261174038858502ee01242808055018d00be017826904fa0b94789843d1acd09f676b843d1aad022e0c3808a84d33cb421e8d6a805f3cd40178edd05ca3c7a025c02304b61b1c0088247015200043068631009609a412ec48b1ac641cc06782ba809718c4009804b007e1f2a12dc0070022118c232816f0036004c025803f1a0a096c54f83aa84b7082c1f18ab31391062e00880230d8e00043068d6308be062a123c01d07c905be0b7801a831718346e8848a82df15bc2328d05048d008e008860d0046062c0b7424f8d1232620c5c6a7035a1ad433886d082df09740c5802300221a9c3068c8f04b609d4682816f049e34020c5c0110315097600886a70c1a323c00d818a84b71a9c65b42458d6a19c41cc418b8c1a35da011c18b002218340118d77035a097c57741b3848a29e20c5c0230d4e1834647801b0a8a05be12f86b481b3249c3778cb516bd022e1be827c80471834011808b0d4e151435a868d0035022e00880230c1a11940458d0108c6196406c825d04b6004c353856f1516033c4ed816f06c9022e35387a48047183435386b50c1a122c337883b002218348c08d62802318340c580110a4e008c1a8808b06120c0c042879d0ca9022e008860d0d4e008c35a818b01160be4245408b86a219c430683050732021439d865080471abc0088299010a149c0c58297016602340458023084e06cc353828f114618bc5fc87b6851f0a3c00882990a4e062c14b89f502da20b4027855305fa1a5c30c86be852f00443f1428f80220a64293808505a61f8c059402389e61a1455880228023062c30686a70a8a118c0088297051e1ad214bc67106a21bcc1e183c7142a021414b428f86a20044232860d17ea0c2442e808b05aa1f6a008c18b08ca151400e801106e6147c379802883170a3c82e84bf09b20a64045818a8533183424542978c1a0c14184836505aa1d1a147c0070035052e30d814a84e32c7420f423780ca09c20bbc177046e3e1421e8d80851b104c1424275804200541474273810e0c12131c82d1699085e77b8fcb0bae3ee20e0cef90ba23eea08fc0a3064e047a0dcc5d508b906a6483858e82eb013402741699dca3b8c21a8ee882c3308460f86b48297166c0dc4115879a0afa087c3cf04c503d60a680f481d7043c3ae8c1301d609fc46d410f822a052c046861304fe0c6410b8893021e34a20a5c4110b4e250a08ac1150042007c0a0c01511fd0456003827f022a0074046861304f2224c3db81a90455045604686130916045413c814108c62f5c20a80d5200a052c3b2870f03bd050611a822d0c261a244788bf70b12146438d80d51029045600286a5109a1a243648fe1119e432a077c6a90e624122030c21907de01846df404f822a2e34583804f124608640774115974604546d68ba5160e11e453f4131825a0f0c0b488ec822b013c08a80070382284a08acb07134204c419e8ba5066e001c509804f124605045cc860b0f26275c08a81610fea374c43f889e82c326840038a13160e04c419e8ba502822e643c9860b13ae0454326804f12462ccc04b8077175a0c6c0e7821511210456305864d160e013c49180fb02022f4c4488b331be601dc5c684b5043204520a0c0071426013c491876106f60e0433180fb02020a5c2dc4131960e447453f4115985e100c098404f85322b240b08b07009e2e944d0833d022a2e640038a130ec205041f482c3079622020b0c0071426013c5d28273171a0a64564828d1666058425c8ba308fe1ae40378455059e2de45ad8bd501f640420b0c11502ea2e6208ac273009e0a6456480010c2638aa053cbf306d606a453289ab0229013e02780051731013e1398ba3059a2ccc0278b5b05322b24000874b02c20b0c4ac845308aa029c5bc416184c2335a027cba3059a2ccc1398299159200043078b07000a2e6416789590586013c2a1812b02c209d2027cba316660b3c14c8ac9054e2de4151804f0796202a153c273171a0a6456482a7128a2eca167c2991592114c22a891f16f10b3614c8ac904e60004146c28d160e214453f427384e60a3214fc2d5023509ce139829f160d09ce5838299159209cc5bc81ad059a2e941d189a107d6083c72d8b6701f6) (q (ReplayFast.packedGroup 6 0x256440180eb0f9e2874002881280a301a4035805105c6000202fc1d70b29016e5108803005e1db44094053800e1eb2028d1270f7d00c63458531091a3362016c82d009d00ae2948cab035200ac2948a5f1a0e32b4264809d0faa00bc2098a4b195600942a9856b0b12312c416802d012223b43d586c30d321b141678a82805b20b4385802911da1eac120402b9a0e14a4656802b1d0a321402f402b804e32b430a8cab1a0e14a4015848306ce06a2015c025004e32b4655802b005a15ac6258529149604b401481310ad2021404e8615105a1eac13580311b5e09bc36b805280631a745258cab09961a2c0768ac7069e00c2016c5291956163c2b0850e8057009c30a848a804f00ac013900b0f2a00ac01380fb004a341c11c852b024a201c41682a7005a155c5338caf13f500b60168a3f11a2293c10c81fa805b3aac65789d4804f009c015826f0a5605f42c240278056009c01284cb005a0144278896b138e016c416809100fa1d8c044409181561dcc1048a15064a02ea044c641035215ac0db87510c8e24641f0407d87ba122202fc68b116e1bb4126405b805613c401284cb05da016c416808900761dbc027405b996605943204051805a0094683875505d900ee47c8adb04322ca2016c02b004a3a44746843308563a4c745852b013d00ae013802505c632ac3d8852b047209bc1768e0f1b8200b4746802b1d1e126c1fa803b0a663a4405e8475037201f201dc02519561ec4295826f04720bb470780271b823a340158e8f07ea126c01682e300763a4405e847500fa1ba48608429086a20b4676808e807710ac748402b804a1ec401584cb09920f02015ccab0a560bb413782390a2604745ec803b0e5a291401f882d159622147db8866804f0094385802703ae00ac02d805f1a0e014202fc4f10c81016e013802b004a1c2c295864080570094385826f0a56111413780250a56059c61d8773014a03ec265840309062964659850f005622dc2b1871d105a0a2a015c50f0aa6132c65980a5014200940738195105a013c3eb802a804f009c5e6826e804f32ac012870b004e14ac0c9809080a30bb440b402784721c2c17689e6804b132c8188025004e32ac028869d125e155428840518996009c1e0802503be02341a9903109ea065c079840303b632ac137882d119a230c124804f02b6066439682a1050d009e2658051206200940cb802704de1902029cf451ade11447a44051a0620094265819709e2009c170403189961a2c34e89db06ea09446e54027a01612bc06581dc804b009c09581d5022e04a481884cb0d16014c012869d0c6600c4624824913b601441ba825118de0c841838613129a24da018c02700a604a408b80250c6620b4018805b0d521eac665405b804e04a408b86330d3a04ac0ea84cb0d16276c028837504a23562028c129022e18cc34e903114a206b40d287b705a214a427882228063413c1ee83bb13b500960298025004e07440ea81292062294417180c300b6017c62488fd0e3a3ddc7248de31e4e3a5c7ab84771ed601440f383130061017e02d8053126d016e0138129206213c402d8c490b09016e01384f100a600940ea903114a2017c83e8a8f04ee016a02fc0c30e3a20b44a54053a06209ba012c351004e045c307812b03aa04a40ca90310d160b7c18287db12a6009435586c704de014c259801b00bd014e013860f03aa045c16f830512a60094171903104de1b1c35589530252045c3ed812b03a2075452881950d16017c1df87e7193a05a4029845f0a8d014e416826f0c76014c0778e4b1d320e5c05c40ef905a013c13785cf1d2e09bc57480b9947e212c10f8a7080a7014c7218ddd1e823c847448f4b03ce019c05c830f093e415a02fc82d0586210c8bf87ab0fce017c7a54025945603bc01240f3868212bc06581e0804f132c1e08cab20622944137882d01e6009c35481ad034a06640c88421058e003c10881e106020c2435288c312a6183c2b8818f0c6a26e20c8ccab2062132c30a808d0322084416f4027905a40c41378cab07ba1eac6658199004e18540468c130422230c8448ce6833332ac04cc63f000a1b22013c3dd206209bc26583c1037e0b8c21082c7007e377404c802681e720b4818826f1956132c1e0840309ea294400a880103a6078446181f9047e0f8c079903114a232ac26583c1080609bc41688010826074c0f081f911860f8c35289a3002a0fec010868b035a15c472e80f7115232740cc804f050f273c14341d380de074c0328acb10ce238c44242ef84de08e474b82ed905a00d2170c26f126d0b7e8a58308859f186c5678b3515090b363ed87b715610b1e6a983c080bf013c4739127009500d601a805e8033006400042bf981a303c35a42bb848632bc0da42af8d3a0b42153d0b302dd0a8e4168b808533022c162826881e71eac0794297860244a415d4291800e090a147c82d12a10a2e027828799da09f65978b7311362e72137c007074d09a641688528347068c20a80a9090d09761f490f3066e09843b5830284b7155c362417787aa44741f5833f02ed02a60548dee81df1a9c077401d803a24e2090c26f0241090e4168a188407080c12140f78d3a03da05bc60d016d091e4fb848c8367174c1ce406184c201820c6c6950ff9062e30589d71a2a0d448bf8652830f04246af901104c2) (ReplayFast.packedGroup 6 0x31c40b0814f017500ce01a8085006606240b886690cde1432019c033105a021401a80230d121abc34586b30d1a0acc032823706122c7405882711806302417582ad0196058402189e8806720b4042803500461a2c359868d01a2060c159900b095e0194009803f0612032c06c90250065032e359802306121a2435781611806302460a8bad0b660bac4ce40b1806a1a2c346817d0265021666a8cdf086a333a034c02302bd00d60a98035087a113c67b4035979210d45e14033804600d45f48bdf05ca2f92018c6890d161acc6868bd1085633cc20e8229119600fc0e1402381ae19b43348031105a035c011835106aa0d3433681f7016601a463f8cdf0c76172c19b86890d1a033c0198a0d0bf6039c3af8cc921321d3c3668c3118c607d465740338d1a00cc315406980460d44344868b0d1a0ac413a857b126d00ce2e586890d1601a406580b1029a2cfc0a48c3107d2102c09e8143030a404427180e30066033c13283790cba131404240b181620022065c68b0df902c634486af0d161acc346810508160afc6398ccc80d31a3488e89ba8047008c06b874900d20d5c069866d0cd200c406540698cda19a40584023804601a410582070ded01a61a483e28047008c06b866d0cd200c615485e28047035c06d8cc905c619c433586af0d6620b43d583c3048a0bdc5f680df01ce008c0778bbd0d121a2c034803108e603d2077c66d0cd20aac2f140e78d120f5458040df8d160f5457240238d121abc34586b30d1a102c666841d0452037c09b8023057e14b458e40df8ce219a435786b30cde0bc40d2834f091615a42c98a5110d9036e4168cc90d1219ac35786b3150a1eac53c824515060b0c4e640b18162047a06bc0df01ae036c061854f1a35037e1ef80db81ae1a2438e40d781b6035c15a8cdf199e05a42e8817481b720b4027869703de186406d85ed02a5036e3448b011c6e29e206bc2ab0552032e5de8cdf089e335203fc3cf0aae14ec1a2825b0cbe01fc1d840c7879e0972030c061070101b634b859900f6394c65783d50fca0fac88e80df0c52189c0a7806c809b399402640c1818e05ba05ecac304ce271204fc09f042d02ee06d806c817318a403640b7808a062a04fc1c10b9e17347784045813a011437981ab06a205ac06b409d8d0629ba022c3190c2634bc1a88a6f04fe1a0433a85a706060c2416980450a220604078409780222a1c00d407d9ca63aac25283d506b60fa41f58be3203a03140f5807c812320b4572408b94ce2f8c4fd4089800e0a244f8404d809a05da042c04d027d01f6026900c80db0134258400d809a0032035c04d20ad008e0118cd880d310740c7817b1ea1019e6bc800080c7102c8084035806a0ba41758ca2806b31dc1738c7a8047018c60640179252186c493400990b6001c0458017004600d4004806d00cd002600b803500d6225c3078009000e022c363806910ce0234426836700360ae41344069912a008c446806b112e005c307800910f611546eb405588e6009a01ac023111a005c003808b104200d443390a1004e21d201ac06b112e00d4363800910f6001c05b851300aa0a6462686a90e0221d202ac00701f632ac58e4035800e022c0118009104201ac4428067006a01a423983ef062201f402a80fb07362bd42bf405580aa0e0203ec0070116008c4108069006a0fbc188806708e622140358875163a357c02ac4191b7d008e00b806b112e001c045802f110a008c43380eb104208e42c38875026614c42468c68804701ac44b8005002e01ac44b84731039005e0358897112a00240038833002e219c02a807d010a20840118fa708f6100c044802f00b6221401a823911aa36fc04b8793163902264198007111a089c179408580fa002400b8867112a20cc035889710f6001c0458001005e2234113859b0dea020c1c085b90c8621d203ec009002e015444a806b112e001c0458269038a01f487987c9111a098410e804e802f2254419806b112e001c045860d010a2234344808915de09a41ae801718e90226003808b00d6225c042888d0c1a20840c3887503462f4c07d8298810b225441980070116166c133807d0236208487d83810b7221d407d892080fb20cc003808b154609a2039c26d18562ff2036c85110950026004889700d7225423c884a801301ac13480070022219c036802f110a01cc4198af71042008c01a8069131a073c1e58195163a133400484f280e701ac134806d000a004440e406d80d609a400888670d4e001c045888d00da20cc0398821214221d445b806680e700443538007011606b42d7806709d61bb445b856504be01cc16989b080db2234003808b04ce2f8c425406b800e022c035834b104101ae1e78007028e022a034c85b006a0faa033c88510ce223444a837700d221d4850840d0e96019c410901104c2089c44b821b01f61ae4060805500de069c10881e117aa228414b4069911a225443383770b36009c11382d880cf22341bb874b04c2089c307835106060b0c028c5eb13590136028804d0d220142026c04d0d42014202dc9610151014e099868b1385014602d87c700a21e2c0348067039a072c50d80fb042a1fe43bd8ce100a5016e028878b0f8e01a403387eb14361fe40e680fb176232ac3f040538fc2290c0294051901e016c02987f900a21e6c036806b101e)))) (q (q (ReplayFast.packedGroup 6 0x69c0e1805502fe0f3c817802b0331015608e807b00aa075c011805d00561b2208ec055023a075a098ceab02850476011807b005604fc0a140558046015403d4023830a069c011819d067a0fa40d383d50285008e0d380230386061408e8513032e066410c8ce50285047601181c3034e061403d8131032e066410c80070dde04742bf80fb17b608420cbc07b005e015c0cb82828263008c0e181a7030a01ec09881990432001c377811d020214ac004413f834e3aac09f8210826314a403d4023830a04c403d800500ae061400080230a26065c62986ee832f099c1c0856d12b904fe0d38eab0aa6004456986db02fd01ee0d1807b038608dc0a1407b80f6061409f8131826205fa09fc07b0002069c0a183d500f604fc1414131834e0f3c1f4800702621bba03dc2e3034e065c00386ef02860f5434c807b03320fa41f586c30d82013403e80c504261564314806a80f7050c03d803f000e1bbc35381a701c601340ce41b38432047209fc1a7030a0fac1d1820f033a00bc02b826721e604fc1bd817f0106197c28982b680f7068c26181a702860f5434c80070dde01ec03e835b03661b0211bc7a7050508a64168b3c811f20b40474057905a015a044c82d011102f641680bc818320b40604049905a012200bc82d002d00ee416803a844f20b415340cf905a033a038c82d00e100e64168038844720b447541af905a06ba0dec82d0379087e4168780831f20b40c7417b905a05ea10dc82d17cd085e416854e842b20b45c14211905a1b8a104c82d0a4907ee41687a883f320b454a41f7905a2be20fac82d161907be4168b1883d720b452741e7905a25da0f0c82d13c5075e4168b3683ab20b456d41d3905a2ce20e8c82d1651073e41688f8839720b449441c5905a22aa0e1c82d124d070641689d4837320b44e241b7905a26ea0d8c82d13e1069e4168b0a834720b45af419d905a2e9a0ccc82d1721065e416880c832720b451f4191905a29720c6c82d1305062e41689a6831320b44ca4187905a25a20c2c82d1349060e4168b92830320b4538417f905a2b320bec82d12b505de4168ace82eb20b45164173905a2ab20b8c82d0f7905ae41688ee82d320b44704161905a24f20afc82d1179056e41688d082a720b4482414d905a2d820a5c82d0fb9050e4168a82827f20b45af8d5f124d03e607c80b2827b20b4541861b1509026e04d8242826f146401f4133899a00fa076c0ed1be904b630d845519fe3f7a08fc4f7007d045625f803e82071c1c01f408f950a2a0c34d8a4e80af2c040818057011e0674737408f80ae00fc047891d022a09f403e8a78811f04cc096808f023d04ce4048ac3028e0d2c48e411d859636fa02bc057000e283487881330239015e02b8133170e40bc48e41339602001c5068133158620240a3413396020f4c0964131940643ca096ca79000e1a6402b8b87068a015c01f8eab09a6154c27c8b87160228340ca8127007e06b468c8ac2824f155c4fc8344811f0f4c01f86a901b61b1c5978b9d011e049c0ca8fdf098614fc54e8b54824f049c59783d3007e04b45cf860f173a226c09880a1045a33e2098cb0114f2191c03e836b141904b65808a79009a040a093c3d3007e2c0402b80d9173e2cbc1648b9c822b14cc0df811515861aa406d811f973e013453c411d923a03ec0808109111a33845aa4115807e263c48e4103800e2832033cf551e9e14dc73a40238046019a07bc02301ed02fe01180be81eb008c44340f3804613f2078c023136903be01187e681db008c43440e780461bb2071c0230725037e0118cfa81b7008c61340d9804641aa06bc02301d9034e0118bc08197008c4db40bb80463472058c02304b1022e011825280eb008c35a406f818620b413781b080db44cc17286fe801f008c007812680d300941314043879e0b0201fc82d00da01a401f8b2100862dcc204826100ea183c1a8830900de11fc25a86590d8e2daa03ac00713f600fc590804316e6262c13382da809f099c4ae404380d20014027403f809e00fc5bf8043000a2dca021c075156e013c5338af10086262c08a80b0808701d40218ab680eb013c01f8b7f000a2dcc08d800706a21724130808a807f013c01f8b7301d6184413c8075082202ec3db89d7031902ee5be898b156e001c4fd835d1982299a03acb7d0c36013c01f8b7304f203ac4c580750b2e1a0c2d385a9031a325c55b4075807e01d45b9406d931202c201fc5f5009e01b401f40b1800e27ea036c14b16f9013e416804f00d301a45338b7f009a02c2034c007105a27ea027c82d000e27ec41680b114ce013c2e5807c809f02c4034802f105a2dcc533806d009d02c64168af0801320b4004408580da01f2034c06915ce2bc42908fdb146501a6034882d16d501a675b890b0f1a40ba02ec02319b9010e0038aa313f500fe00389fb0eb2262a01ac1030b4e16a420d818c8067052c08d40318bde17e402740238066008c35786b30caa00c434488990e3a33f42198d0c806300cc01186af0d66194401f8033006a0174344804302e6019444c871d19fa337c1598030808700cc01a86890cda19a4021403f806600d4344866d0cd200fc03480439a261c742ef82ad19b100fe019889900461acc3578651006a1a24345868d0e3a346c61f8cc31a1a33f41898499085633cc114834102fe) (q (ReplayFast.packedGroup 6 0x6402a81dd00b208d4019405987560f0c1698685136203dc01f40558032021c040805501ee016406980f880b3021c02a80810065015609b803f012a0b32019c01901ee016402a40198032011402b80230b3600cc05a8069003a0f0c342818508a62aea034c033016a1b2405d806907561d441e182d305f61a141b981dd03be061401f8805094e00541188025026901a601980b500aa0bec1dc822b03b9015601180b5078e1a1433c8683030a00fc22980f10c963fac19785e7005900ce00c8033008a015c0118069003a1d44008808f08aa01540ea408f8b362aea034c023003201a40c181b503a6115402280570b361a643e080a68033037c00c86c880d318ec03486c901bd01a602280570046186c034898703a101a601185570d3624ec0f54033813200cc02281e700ad00ce0228057032a01a400380110046166c0478025028217d401941418aae40dc0a6408f8046155c047869906b624ec053c667098600940a64069832a006403481d10aae009481b81ee80d3008c22a8bb3135201a204cc0070021011635480eb008a029c0d18099004606ac01682170b3e226c2fe8140834706ac0538045004603ac016821716de068a0a0c6970281068e2cf86970c0a0b0c015814183de412c26183cb1262199a078c47d0755029e02286a9016a029c3ea86c901a603dc2c48b6703ba020405982d301e20f1c378868506e20614522894281ab063c0d18f62814f02d404b8137007e1a041fe80a6815317bc32240a78c260b3406a854908ad025e05a811e8033007400c8097014e2fcc47f4097803a0064426809701520dcc0a041e783ee02140c041af832a06ba03bc28f00ee07aa039c1b50cc60d6432f80730045075e01d86c2827b0df432f813d0d7d073e2058056824f049c1be41c58bde0aea0e1cffd036906be4d480b4835b090c25b81e08203078408081ce834f186c0e940b1816231620d1cf690a6e39da029cac700a5067e0b081af054505fe627802282db00b42f6805682ab3dac2948f7108663d7a06ec01102c20374121809d813a0e8a06ec0dd013a0faa06ecb8901b9045604d815481bb057c0b7821902fe06e40b68c3901f6067c14881150aae2f745f0853d0a2603740d84115803601fc08a419f82de057c00887d102c105b60ca816d033b01fc01f41998a6611b20cbc53308dd00fe27c803e830b13cc01f413b872a00fa096c465007d03de2b2803e81a7159c01f40bf8ac600fa05ac1ad007d025626c803e80ff134c01f406b84aa0a02025c63301ed004604a82430022025412181b9030a183c011804b005a01fc01f80bf012a0614312862303820f3c17181fb02de356c1f48221042601aa03fc1c1079e02d40b782a500fd02d60c28619012a090c30780d317f244dc0cf409d87aa06da04ac63b0136025402b802320ca114c2cd809d036e1a6449d8b0f0aa606e405a8072813b008c04a803f00ae186c832845503c218542fa813a812b06ac04a8023005a027432d4095812a06e41cf81b6812b00fc096819704860254015816e832f06e40178005038205fe0b78d5d02bd04b601f81b90362130c096802f038201fc0b7412d82fe078401f81b90486008c04d82c9025a0ebc7f1417f82fe026c0c2c155038105fe075815f005e00440e0816f02c735740dc40958046155c45d403b8d3206da008c0230d5201140e080570b36058c00882c3007600fc65081e101b605b201dc163008a015c0118011058626b430c815f0382183c05f893502dd004602b815f0b360704307801d07560e640ca8359036e1a641ea8eab0cce154c04a817f007e2c0c00880bf007605bc130909712bd05fe3548345098605bc45b81b082c700740b184e5007e0704354860f01a605b60b78bab036d058e00e86a90c1e034c011804500ae166c22980a900360ffc2598feb078600b433c884f0bb9055672981b6828732bc0f5413f800e0782098c1c50432061a093c35d06b605d208ec1b70372058476a81c080c7078413381e6803b00740738063000e0172031c01d008a009a00ec13f0c1e42e41e5801d00a300b463c8022803b0f2c073805104c2008c022803b027e00743e9820b02c5007609f83cb01ce01441308023008a00ec078860f007e018c0ca8203003a09cc19b811d13520fa40ea411d824e098a031c13f00c60f1a078c37302a900ee02b803b0e9604c2031ca1102c500763548633003a03c2028c0070022039c02880630eba080c08e406381ce0f2c03141318262098a09fc023077a0b0c0228057027e00fc4ac8453191104fe1e580e70586008c09f8007008a015c0b6855b028505b65a0803a828714cc0228057004600941048b4103c201f40f5413f81ce0ef402883cb0eba001c031c011007e011402e8057027e05bc131822900c504fe02b8911026302448178152807700ec066c3eb03a901ee685802280a30d440fe8051222a194a028c07b03fa183c098823b019a0c141618023008a014402b413182620ccc329413180f607f40988773047904c60558230823b025c426407b8d8e2fc202ec0b7004a008c02b8011007e01743aa907505da091c07d8bdd044d01762018c4f04c20d442cd865314da05b202ac08503d5008e011805500ba02dc0ce405d80ba008c02a861300f618ec01581e880bb01ec011802b034e08440984055804601ec012807b0046) (ReplayFast.packedGroup 6 0x1be0f88041808233a40168023203e114c7f5406b9962072a034c26f04720bb47458e8d0856017a020c06906b2010401980fb00de063c02f852b024a142c1be855300d501be0348359006603ec294850b0aa60df4003806b836e3aac0e0406980de01a4294803301f6001c28781ad0aa632bc09e406980de14a40198069001209bc02d406980de00cc294806b005a1a5c020812500ea01a40ff81130a5203ec0bc858f017e25e4323812680df00cc020818f00be14ac035802d01f6001c34b8217018601a41138fc702f201d475d8caf0aee070a035c4cb1965017e137823905da3a42029c3dd03763d0a020d031001204a408b8025004601040298005025603ec02f811c80d3085c44e405b9c8a3d9c0ac81571aea402c74840538252045c6838413206200143ed804109960f74137806f03761a7466580b0808300940008d07082640c43ed826f00d63162019c0530082016c01290310e1200cc000405b80a601a409180e90de2014c0348755082605240918165024a14ac02086a901d2132c04187b7045e093c2828d0900b611ac25482170352063c7dd8da308763f1a041c02300a601a409280410d5203ec265808306e21c8c1278505005a040c44d814303c1020e3aa8413038d01a60748a5122921c243a880ad04f604bc20d83ad0d062f2c815404181d2184423886f1008226fa029c05300d2105420d808701d21bc420984cb010602948268a0101ea093c347821703761b02041c08700d2105420d805301160e240418165057a105420d808320621ee40a4816501d21bc420987db053a0a6c059821701860c7407a85050206065c256408383c603a45288709025e0284041408b83c6059c2f087090142001c041874c810f03a44a3806880a701a420a841b082603a437880530e12059414a87db04ae0af2029c6790cfe078c26580a1015e081c100814900a6020e0128cf880d3078c07484cb1a0e0f143aa83170a021c2408180a1015e01a4341847114162f2c67c819901aa1c941c1837480d31d5438480ad09960f140348d07049e03cc01685a90542020c308860b0186063c04f408381d2379a040c4cb0d3a245c06b808b070a0dd203ac1c1008a28ec06e40698d5a0432033c101096a030202fc2c502fa04440fc819b02ed00c601181af03b500a655180568043065405a81f3037100660b4810902e50056010801500521aa401184c3002600640c98031005a169402f80ef01d9017e0108015005200d4011800b0002130c00c8193006200b434e81f51276154c342836b038222b46ec80088063196c1ac8cc68033004c0108015005200d4011801900be186c26e88a70062169425084030896348a02fc1b51ca6188403e8290806b0014009401580260054130800b09f61a0c01a4015800e215c00980050d92006465580fb07020052009c00b0026000202cc4970485015626587f0802b00541214045836e0f540e04033814208b40d28cf88027004c005811b00ad005604e81c08027015c00580830a26011405a802100661ac4009868506d600fc0c28805002a26bc02f8c870be5004e05a83c3078e1ff41958013135e017c0ee89b101ee1632022c045027e006400580570106011413385130702257407d84e10f6207ba022c02300ae002c04180450031012e00381c0808b11544ac911905d232f200cc00b051e002c0038161030e00640228057005e01340c540458016001c01ec161010a061a019c133020606141e280f7116100a6005818d000e06c4014805704ce00ca014c029005a001c0d8907f04c200ce5f18190805300a40a680911cca0642014c00b031a001c0d8802101b2001413180570aae00a43f6896c8053002c010818d12da0d6432f81390785008605a800b00421a0434186750195008600c8021017e025a010c01900421aa403a800b005200fc1e8858903ba2d9c01983c701e21edc051812d012500ce01e9029025a28544764029803200840058685012a0f1c36887fd08d60b5c14f90291362015c0ee8bb708ad008607b819c80330004005c023001600640108953016a06940ca86a901c602ac1f183250e7e0cbc6738199006600ac17183a90052186c22a86df12aa3cc478d8ef50abe1574048814b067e17a2019c0190d52038c022805703ea06d4042809880430064015802107320b0c02280570d520064071800b016a00cc01181951fbe166c30489ad08a621340d340338046130c4e6814c8043002c05a80190d52038c1b580110042130c048814d009a0642014c1a703aa394c0f54021808a0dac008800b077e0d6405a819500ae008c2cd837b1fbe09843b2801fa1b607aa005c0190d52038c02280570066002c1d5875107860b0c16a83730046166c0108615011a1d740ef8233091e23fc4b28aec80171aa400c80e3003e082c00583cb0c8e0f8c33c8683065e179c01682172095007e00c802b003e00640258615011a1d7400381df046617cc24785490051012e1e5804b041e015402c83eb012101660228057081a033202ac019009608cc0198045015609bc0cc841d00cd012e00f801916ce076c323802906d605142f940218c0a32840d3401f8066006402280af045a081c480875d16ce007c23482cd02a2045c137842502f6019a00fc01916ce1d7401986a901c60114010801f0056012c0bd841d0e3a06643a14033833a))) (q (ReplayFast.packedGroup 6 0x760028007204225740b48267003601c200cc01d005e015c00381c1003207e400281bb0e5e0b0c0bf802f00ae09841338cd7030d00760c9801903f207dc1ec8d350e562cd403f81950aa600fa00cc01b000100160038005038200640c3801b03f200740028019030e0244016803103a9006600280070382100c00c803503f200948794019800e00140e082e3012205ac70b800103f100162018007003200d400281730362010c0c681730052182c044845a800b001400c4033879e356c5bd86c3041e03240b740058816001402b4031880610346978056805b03ac0e7402584c2099c0f8805680330064018802d080600cc0038039004a102c28a805703e209846b680010212007a012c0010049007e0b4801f06ba01b201cc15f01ba08642a985150afd00b601680308067001c0b78229058a000408840318032001c0a981b1069600040b94019800e006c008801902e60d2c0a940198036001c008860f006200cc00c806102d100ce0038043002100c600d80070022183c0638111005b00bc0e7402b8aa60672012c17d030e06240988d5a803f43cc00c8380803b0854162401b800e007403f802500ae005400e80e70022000c0f3800b00ae004400d816b010a056a00dc00b00ae004400f802b010a083410c801a8057024410a88dc803f002c008801f004f08546578192803f0044042801e8037154c00d813b032a07240c8401f8a2a064200ec007003a065401280570046005400586a90022000c013801f01b6079c2ab87e8803f166c4698fdf003d007600180150016009402b801d0ea200441e1835906fa009e02480850429009605b8015800e00540118003029a024423c8190802b002c0088015021232bc039837c802b009c0e54001804a0004018802b005a004c00a80230c2200e409f84c31fbe065401940398026005430582908067115416485410f8500b60158003000e06c2015c003005606440128015000200b4004852d0b4500c603f80bf016a00fa016c1050046004c1be860107020d6420182610cb61f14016402b804a004c00a860b06b618443588001000600ac04881d506fa22b407d8009046600c2015c023000600ac0048479115a0532015c52d04662c6c2c84025800600940158033007a00bc01c8056807b00bc02b8003051e056c87d819080730d6c0428377030e085465d4033800600941bb80330092056c0c0819303660a3a019c02b004a0ddc001835b006606f410a83d512da015c444821d00a100ce6578024805700ac0da8003004a087c657402b804a00ac147804d030d00ae001802506ee009c0198049032600e4015807715120734161819506fa0e8c1ac90ee8073000c0c890fb00ad00ae1bb80491b1e064c19e802a80670ddc001804d042a32ba015c61120fe00b430e80a8804f056c026816a804b001c02f400f8aa6047a001c003005614a4295800f004a004c1768027036e33940e04027805614ac012826f0d52000c02a816d06d604645294025805614ac02a826f07ba06ec02384351e7d003e015852b001214a4001805502da1a7402b84cb004e0094009826f07ba06ec665800f1d92099c0c49033030d009e1bb8033005614ac02083770066009c015852b0a52000c02b84cb092e017401e4033800600cc265805700aa17d40038058806700ac02a800300ae17d40da8007048614ac004802500d5009e015852b0a52144c001805700aa132c0138033007200f4003817f04ce018c02984b502dd00f6003819e807300240198013000e00e414781610f1e24fc0c4835b0d3212d41be86fb0b0500e602b8013004600e46278cc5017900e624b81b68067015c20485b303d6001c5f181e08057132c5dd80330006015c01580cf02fd00ce01180070056000c02b803d000e0194001805700aa17d401981070486039401c805b008a40c4009800907ba148c7a240338066016e00180570b36001c2dc826700b500ce001805502da40c41578032805715e40018027000e0044012800300aa05b401580691b620484093406589961ec4001805502da09bc0b38cb280b301640c5405580aa000c032801305de09bc0aa404184de06ec1ee8ccb008208e4033404181b60102033c2ed1d1101563aa840300060152032c26f0376340a02fc1b700b71a6403a405580f6015a029c009033e099c0b7815f0a46319a023c009000e000c13780470026017c6558a4b0a5204bc074805a808f09bc0294041800601e2019c055000700cc5e6826f006632ac5e98041031e3dac42280331956000c068875704960f6a001c065001200cc6558bd30082063c0018e291ed63a440a7815d1c8a3d9c52885011cee07640818f691eb2086c06081010a6e10bc35c404180662f4c65580410a560014004826f04720bb402f8e0f000e019a020c7b1006701040198005005e011c278806984de08e41768e971d26112c02f4047805e00140344033808200cc20a820500d20b74019c03301f601bc023812b022e020c68380871a5a07b435680010102071401640878106341c0c78f6b0106341c0c7803305660f9a041c047022e0a3401940478082002401984cb0a72021c20984f104de16fc041804700b6112c66d824f0445011e0748999008d021e0208d07031e017a041c26f02aa063c7b5406f84fe00ca020c7550826044c1428033808200cc03784f10215) (q (ReplayFast.packedGroup 4 0xfcc339800d0e264544619865f1486068435f40178d82197c65a400f804605a400b83cf1a32043c1e486c5032a114c007400b800a002c0b98007012200240a9834b0361004e002800b802a0002004c00900160002004c1bb000a00240fa81930d321b0430d8022801306ec00981470011004e004800502ee07e402681748023001c0dc4009809600140038114800b001c00c8009000a05bc0088035037206dc69a8eab004200aa008c16f0022057c0008162800b00148798005075206ec00980190012443c39782c507d60fa41728189051e34d407087e4800b00640048005003600d40b981110c02007a00dc0130002001401281728027006400480050036004c300801d003e0442012d02102d1007e0ba81bb1d56394c65787e500fa44741f5855901fe02e200ec0430031004e00d801d0031002600c8007001206c4009818d0036007602181728027002400381b1005e015c002804e801300640038013003a06e41e786c703ae154c01d80dd0b2600cc004401d80220002009c01900260ea42b980050c760f3c01286011a3206540148109003e0072014c4e71b92130432e8a3b007d009601780570ae618ec0df82c521e60414133801d86ba356c8998d190dfe03140f2830d068617141124013803200bc02b801d005e004c02b808502e9) (ReplayFast.packedGroup 2 0x3000a001c148800100120014003821f058a00540bb4001800a00240038291043e0b140008176800f00240058007004e0702005c0050012002c009800d001e001c04d400f802200241e786c50aa6001c06e400d8046003c30d81090702005c1e783d702e232d481080fd06be0a4c33180370c06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36179 : (runProg 6 (evenMask 217) (s36179,get4 s36179 0) p36179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h96 h99 h100 h104 h107 h110 h116 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36179 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4686 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z5399 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1706 u99 99),Z6112,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2738,(R Z7036 u116 116),Z2738,Z2738⟩⟩,⟨⟨Z287,(R Z4885 u117 117),Z287,Z287⟩,⟨(R u84 Z904 84),(R (R Z5503 u91 91) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1956,(R Z6364 u28 28),Z1956,Z1956⟩,⟨(R u121 Z2961 121),Z7399,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z452,(R Z5017 u117 117),Z452,Z452⟩,⟨(R Z1123 u94 94),(R (R Z5641 u96 96) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2222 107),(R Z6652 u99 99),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3417,(R Z7643 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z588,Z5274,Z588,Z588⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5838,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6851 u104 104),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z4098,Z7775,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4749 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z778,(R Z5423 u91 91),Z778,Z778⟩,⟨(R Z1761 u100 100),(R Z6164 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2836 63),(R Z7088 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4930,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z969 u91 91),(R Z5540 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1995 7),Z6448,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7459 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z480,Z5048,Z480,Z480⟩,⟨(R u71 Z1158 71),(R Z5730 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2259 36),Z6715,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3488,(R Z7688 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z625,(R Z5305 u124 124),Z625,Z625⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5863 u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u57 Z2524 57),(R (R Z6876 u104 104) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4291,(R (R Z7801 u99 99) u116 116),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4800 u91 91) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z811,(R Z5454 u91 91),Z811,Z811⟩,⟨(R u36 Z1830 36),Z6232,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2888,Z7229,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4953 u91 91) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5574,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2083,Z6524,Z2083,Z2083⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7487,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z516 u43 43),(R (R Z5209 u91 91) u96 96),(R Z516 u43 43),(R Z516 u43 43)⟩,⟨(R Z1203 u20 20),(R Z5764 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6759 u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3550,(R Z7735 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z653,(R Z5336 u117 117),Z653,Z653⟩,⟨(R Z1495 u94 94),Z5996,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2607 u116 116),(R Z6936 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4447 u96 96),(R (R Z7830 u99 99) u116 116),(R Z4447 u96 96),(R Z4447 u96 96)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4853,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z864,(R Z5483 u91 91),Z864,Z864⟩,⟨Z1898,Z6308,Z1898,Z1898⟩,⟨(R u57 Z2945 57),Z7298,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4977 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5612 u96 96),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2151,(R Z6568 u28 28),Z2151,Z2151⟩,⟨Z3355,(R Z7566 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z564,(R Z5240 u96 96),Z564,Z564⟩,⟨(R u57 Z1245 57),(R Z5786 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2423 u43 43),Z6820,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3823,(R (R Z7753 u28 28) u99 99),Z3823,Z3823⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5369 u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6048,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6997 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z4583 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4710 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),(R Z5404 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1724 36),Z6126,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7059,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z291,(R Z4890 u117 117),Z291,Z291⟩,⟨Z908,(R Z5513 u96 96),Z908,Z908⟩,⟨(R (R Z1972 u104 104) u110 110),Z6400,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7444 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z459,(R Z5032 u117 117),Z459,Z459⟩,⟨(R Z1128 u94 94),(R (R Z5647 u96 96) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6672,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3427,(R Z7655 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z592,(R Z5288 u117 117),Z592,Z592⟩,⟨(R Z1336 u94 94),(R Z5843 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2490,(R Z6858 u104 104),Z2490,Z2490⟩,⟨(R Z4114 u124 124),(R Z7779 u99 99),(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z783,(R (R Z5427 u91 91) u117 117),Z783,Z783⟩,⟨(R Z1791 u43 43),Z6180,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u63 Z2843 63),(R (R Z7132 u28 28) u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4934,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1001 84),(R Z5547 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2019 71),Z6460,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7464,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z484,(R Z5054 u124 124),Z484,Z484⟩,⟨(R u71 Z1167 71),(R Z5736 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2269 107),Z6725,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3500,(R Z7698 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z631,(R (R Z5314 u91 91) u96 96),Z631,Z631⟩,⟨Z1447,Z5956,Z1447,Z1447⟩,⟨(R u121 Z2542 121),(R Z6883 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4305 u124 124),(R (R Z7810 u104 104) u116 116),(R Z4305 u124 124),(R Z4305 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4810 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z828 1),(R Z5459 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1834 36),Z6248,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7255 u28 28) u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4960 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1032,(R Z5579 u124 124),Z1032,Z1032⟩,⟨(R u57 Z2102 57),(R Z6534 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),(R Z7522 u28 28),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u107 Z526 107),(R Z5216 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1209 84),(R Z5770 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2342 u110 110),(R Z6772 u99 99),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3645,(R (R Z7739 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5342 u96 96),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1499,(R Z6010 u104 104),Z1499,Z1499⟩,⟨(R Z2612 u116 116),Z6940,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4531,(R (R Z7846 u104 104) u116 116),Z4531,Z4531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z884,(R Z5488 u91 91),Z884,Z884⟩,⟨(R Z1919 u69 69),(R Z6324 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2949 121),Z7335,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4985 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1082,(R Z5626 u96 96),Z1082,Z1082⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6584 u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3375,(R (R Z7595 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z576,(R (R Z5245 u96 96) u124 124),Z576,Z576⟩,⟨(R u57 Z1254 57),Z5820,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2432 107),(R Z6832 u99 99),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3868,(R (R Z7760 u28 28) u104 104),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z713 7),Z5376,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6058,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2667,(R Z7004 u104 104),Z2667,Z2667⟩,(R Z4642 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4722 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z764,Z5409,Z764,Z764⟩,⟨Z1744,Z6134,Z1744,Z1744⟩,⟨(R u126 Z2815 126),Z7073,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4896 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z917,(R (R Z5517 u96 96) u117 117),Z917,Z917⟩,⟨Z1977,Z6416,Z1977,Z1977⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7448 u28 28) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z469,(R Z5038 u117 117),Z469,Z469⟩,⟨(R u7 Z1137 7),Z5711,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6688 u104 104),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3445,(R Z7667 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z597,(R Z5294 u117 117),Z597,Z597⟩,⟨(R Z1340 u94 94),(R (R Z5848 u117 117) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2503 u110 110),(R (R Z6864 u99 99) u104 104),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z4215,(R (R Z7789 u104 104) u116 116),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4781,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z795,(R (R Z5433 u91 91) u96 96),Z795,Z795⟩,⟨(R u36 Z1822 36),(R Z6194 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7153 u99 99) u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4942,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1008 84),Z5560,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z2035 36),Z6480,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 Z3201 126),(R Z7471 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z488,Z5198,Z488,Z488⟩,⟨(R u71 Z1174 71),Z5744,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6733,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3517,Z7722,Z3517,Z3517⟩⟩,⟨⟨Z641,(R Z5320 u91 91),Z641,Z641⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5968,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2564,(R Z6896 u104 104),Z2564,Z2564⟩,⟨(R Z4351 u91 91),(R Z7817 u116 116),(R Z4351 u91 91),(R Z4351 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z845 65),(R Z5465 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1838 36),Z6272,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2926 u116 116),(R Z7267 u104 104),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4964 u91 91) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1050,(R Z5598 u96 96),Z1050,Z1050⟩,⟨(R u121 Z2119 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z7538,Z3321,Z3321⟩⟩,⟨⟨Z548,(R (R Z5220 u91 91) u124 124),Z548,Z548⟩,⟨(R u84 Z1221 84),(R Z5775 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2347,(R Z6788 u104 104),Z2347,Z2347⟩,⟨Z3668,(R (R Z7743 u28 28) u104 104),Z3668,Z3668⟩⟩,⟨⟨Z679,(R (R Z5348 u96 96) u117 117),Z679,Z679⟩,⟨Z1558,(R Z6022 u116 116),Z1558,Z1558⟩,⟨Z2623,Z6974,Z2623,Z2623⟩,Z4562⟩⟩,⟨⟨⟨Z259,(R Z4864 u117 117),Z259,Z259⟩,⟨(R u84 Z892 84),(R (R Z5492 u91 91) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6342 u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2953 121),(R Z7351 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5005,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5630 u96 96) u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2177,(R Z6602 u99 99),Z2177,Z2177⟩,⟨Z3384,(R (R Z7613 u99 99) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z580,Z5262,Z580,Z580⟩,⟨(R u121 Z1279 121),Z5825,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2451 u127 127),(R Z6840 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z4006,(R (R Z7764 u28 28) u116 116),Z4006,Z4006⟩⟩,⟨⟨(R u7 Z720 7),(R Z5380 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z6068,Z1659,Z1659⟩,⟨(R u36 Z2674 36),(R Z7016 u99 99),(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z774,(R Z5415 u124 124),Z774,Z774⟩,⟨Z1757,(R Z6152 u104 104),Z1757,Z1757⟩,⟨Z2825,Z7078,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),Z4921,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z943,Z5534,Z943,Z943⟩,⟨(R u7 Z1987 7),Z6436,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7452 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z476,(R Z5043 u117 117),Z476,Z476⟩,⟨(R u7 Z1145 7),(R Z5715 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,Z6708,Z2255,Z2255⟩,⟨Z3469,Z7675,Z3469,Z3469⟩⟩,⟨⟨Z615,(R Z5299 u117 117),Z615,Z615⟩,⟨Z1360,(R Z5855 u124 124),Z1360,Z1360⟩,⟨(R u57 Z2509 57),(R Z6869 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4246 u124 124),(R Z7796 u116 116),(R Z4246 u124 124),(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z807 u96 96),(R (R Z5438 u91 91) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z1826 36),Z6212,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7172 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4948 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5566,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2044,Z6500,Z2044,Z2044⟩,⟨(R u63 Z3229 63),(R (R Z7481 u104 104) u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z492,Z5203,Z492,Z492⟩,⟨Z1184,(R Z5750 u124 124),Z1184,Z1184⟩,⟨Z2313,Z6744,Z2313,Z2313⟩,⟨Z3524,Z7729,Z3524,Z3524⟩⟩,⟨⟨(R Z649 u69 69),(R Z5324 u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1484,Z5984,Z1484,Z1484⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6924,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4405 u117 117),(R (R (R Z7825 u99 99) u104 104) u116 116),(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4835 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z5469 u91 91) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z6292,Z1885,Z1885⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7276 u99 99) u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z387,Z4972,Z387,Z387⟩,⟨(R Z1070 u69 69),(R (R Z5604 u96 96) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2126 121),(R Z6554 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z7549 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z555,(R Z5231 u117 117),Z555,Z555⟩,⟨Z1235,Z5780,Z1235,Z1235⟩,⟨(R u63 Z2409 63),(R Z6804 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3754,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3754,Z3754⟩⟩,⟨⟨(R Z699 u94 94),Z5365,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 Z1566 63),Z6036,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2652,Z6986,Z2652,Z2652⟩,Z4571⟩⟩,⟨⟨⟨Z268,Z4880,Z268,Z268⟩,⟨Z899,(R (R Z5497 u91 91) u124 124),Z899,Z899⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6356,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),(R Z7358 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R Z5010 u124 124),Z436,Z436⟩,⟨Z1108,(R (R Z5636 u96 96) u124 124),Z1108,Z1108⟩,⟨(R Z2187 u110 110),(R (R Z6636 u99 99) u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3390,(R Z7626 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z584,Z5270,Z584,Z584⟩,⟨Z1296,(R Z5830 u124 124),Z1296,Z1296⟩,⟨Z2463,(R Z6845 u28 28),Z2463,Z2463⟩,⟨(R Z4042 u124 124),(R Z7769 u99 99),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5393 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z6088,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u36 Z2683 36),Z7024,(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R Z4667 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4687 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z5400,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7043 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z288,Z4886,Z288,Z288⟩,⟨(R u84 Z905 84),(R (R (R Z5504 u91 91) u117 117) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1957,Z6368,Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z7413 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z453,Z5018,Z453,Z453⟩,⟨(R Z1124 u94 94),(R (R Z5643 u96 96) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2225 107),(R Z6656 u104 104),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3422,(R (R Z7647 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z589,(R Z5275 u124 124),Z589,Z589⟩,⟨Z1317,(R Z5839 u117 117),Z1317,Z1317⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6852,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z4099,(R Z7776 u99 99),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4769 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z779,(R Z5424 u91 91),Z779,Z779⟩,⟨(R Z1762 u100 100),Z6166,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2839 63),Z7109,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4931,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z997 84),Z5544,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1996 7),Z6450,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7461 u99 99),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z481,(R Z5049 u124 124),Z481,Z481⟩,⟨(R u71 Z1161 71),Z5733,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2260 36),Z6716,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3489,(R (R Z7692 u28 28) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z626,(R Z5307 u117 117),Z626,Z626⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R Z5864 u117 117) u124 124),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u57 Z2525 57),(R Z6877 u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z4295,(R Z7806 u116 116),Z4295,Z4295⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4803 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z814 1),(R Z5456 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1831 36),Z6236,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2897,(R Z7248 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z341 7),(R Z4955 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1023,(R Z5575 u124 124),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z6526 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7488 u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z518 u43 43),(R Z5211 u91 91),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1205 u20 20),(R Z5766 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2334,Z6760,Z2334,Z2334⟩,⟨Z3610,(R (R Z7736 u28 28) u104 104),Z3610,Z3610⟩⟩,⟨⟨Z654,Z5337,Z654,Z654⟩,⟨(R Z1496 u94 94),(R Z6002 u99 99),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2608 u116 116),Z6937,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R Z4451 u96 96),(R (R Z7832 u99 99) u116 116),(R Z4451 u96 96),(R Z4451 u96 96)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4854,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z869,(R (R Z5484 u91 91) u117 117),Z869,Z869⟩,⟨Z1899,(R Z6310 u28 28),Z1899,Z1899⟩,⟨(R u57 Z2946 57),Z7299,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4981 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1076,(R (R Z5613 u96 96) u117 117),Z1076,Z1076⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6572,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3357,(R (R Z7590 u28 28) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z573,(R Z5241 u96 96),Z573,Z573⟩,⟨(R u57 Z1248 57),Z5817,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2428 107),(R Z6822 u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3824,(R (R Z7754 u28 28) u104 104),Z3824,Z3824⟩⟩,⟨⟨Z705,(R Z5371 u124 124),Z705,Z705⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z6052,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z6999 u28 28) u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4711 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z5405,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1726 36),Z6128,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u126 Z2809 126),Z7060,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z292,Z4891,Z292,Z292⟩,⟨Z909,(R Z5514 u96 96),Z909,Z909⟩,⟨(R (R Z1974 u104 104) u110 110),Z6404,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7445 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z460,(R Z5034 u124 124),Z460,Z460⟩,⟨Z1129,(R (R (R Z5648 u96 96) u117 117) u124 124),Z1129,Z1129⟩,⟨(R u107 Z2238 107),(R Z6680 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3428,(R Z7658 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z593,(R Z5290 u124 124),Z593,Z593⟩,⟨(R Z1337 u94 94),Z5844,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2499,Z6859,Z2499,Z2499⟩,⟨(R Z4115 u124 124),(R (R Z7780 u99 99) u116 116),(R Z4115 u124 124),(R Z4115 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4777,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z785,(R Z5428 u91 91),Z785,Z785⟩,⟨(R u36 Z1819 36),Z6184,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2848,(R Z7134 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z329 71),(R Z4935 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1002 84),Z5548,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2023 71),(R Z6468 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3195 126),Z7465,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z485,(R Z5193 u91 91),Z485,Z485⟩,⟨(R u71 Z1169 71),Z5738,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2272 107),(R Z6726 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3501,(R Z7703 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z632,(R Z5316 u91 91),Z632,Z632⟩,⟨Z1458,Z5958,Z1458,Z1458⟩,⟨(R u121 Z2547 121),Z6888,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4306 u124 124),Z7812,(R Z4306 u124 124),(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4811 u91 91) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z830 1),(R (R Z5460 u91 91) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1835 36),Z6252,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2908,(R Z7256 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z361 71),(R Z4961 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1044,(R Z5581 u117 117),Z1044,Z1044⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6536 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3317,(R Z7527 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z540 u91 91),(R Z5217 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1212,Z5771,Z1212,Z1212⟩,⟨(R Z2344 u110 110),(R Z6777 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3651,(R Z7740 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5345 u96 96),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1553,(R Z6012 u104 104),Z1553,Z1553⟩,⟨Z2613,Z6953,Z2613,Z2613⟩,⟨(R Z4539 u117 117),(R (R Z7848 u104 104) u116 116),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z885 u20 20),(R Z5489 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6328,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2950 121),(R Z7336 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4986 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1088,(R Z5627 u96 96),Z1088,Z1088⟩,⟨Z2164,Z6592,Z2164,Z2164⟩,⟨Z3376,(R Z7596 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z577,Z5258,Z577,Z577⟩,⟨(R u121 Z1268 121),(R Z5821 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2434 107),(R Z6834 u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3895,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3895,Z3895⟩⟩,⟨⟨(R u7 Z714 7),Z5377,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6060,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2668,(R Z7007 u116 116),Z2668,Z2668⟩,(R Z4643 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4723 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z768,(R Z5410 u124 124),Z768,Z768⟩,⟨Z1746,Z6136,Z1746,Z1746⟩,⟨(R u126 Z2816 126),Z7074,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4898 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z938 u20 20),(R Z5518 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6424 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z7449 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z470,Z5039,Z470,Z470⟩,⟨(R u7 Z1139 7),Z5712,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R Z6694 u116 116),Z2242,Z2242⟩,⟨Z3446,(R (R Z7668 u99 99) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z598,Z5295,Z598,Z598⟩,⟨Z1352,(R Z5850 u124 124),Z1352,Z1352⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6865 u99 99),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R Z4239 u117 117),(R Z7792 u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4782 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z797,(R (R Z5435 u91 91) u96 96),Z797,Z797⟩,⟨(R u36 Z1823 36),(R Z6196 u28 28),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7156 u99 99) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4945,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1010 84),Z5561,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z2036 36),Z6484,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 Z3204 126),(R (R Z7472 u99 99) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z489,Z5200,Z489,Z489⟩,⟨(R u71 Z1175 71),(R Z5745 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2295,(R Z6738 u28 28),Z2295,Z2295⟩,⟨Z3519,(R Z7723 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z644,(R Z5321 u91 91),Z644,Z644⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5972,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2576,(R Z6899 u116 116),Z2576,Z2576⟩,⟨(R (R Z4361 u91 91) u124 124),(R (R Z7821 u99 99) u116 116),(R (R Z4361 u91 91) u124 124),(R (R Z4361 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4824 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z847 65),(R Z5466 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z6276 u104 104),Z1871,Z1871⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z7273 u99 99) u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4966 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1051,(R Z5601 u96 96),Z1051,Z1051⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6548 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3322,(R Z7539 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z550,(R Z5222 u96 96),Z550,Z550⟩,⟨Z1224,Z5776,Z1224,Z1224⟩,⟨Z2401,Z6789,Z2401,Z2401⟩,⟨Z3670,(R Z7744 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z680,(R Z5349 u96 96),Z680,Z680⟩,⟨Z1559,(R Z6024 u116 116),Z1559,Z1559⟩,⟨Z2626,(R Z6975 u99 99),Z2626,Z2626⟩,Z4563⟩⟩,⟨⟨⟨Z263,Z4865,Z263,Z263⟩,⟨(R u84 Z894 84),(R Z5494 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1924,Z6348,Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R Z7353 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5006,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5632 u96 96),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z2183 u110 110),(R Z6622 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3385,(R (R Z7616 u99 99) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z581,Z5263,Z581,Z581⟩,⟨(R u121 Z1280 121),(R Z5826 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,(R (R Z6841 u28 28) u99 99),Z2454,Z2454⟩,⟨Z4022,(R Z7765 u28 28),Z4022,Z4022⟩⟩,⟨⟨(R u7 Z722 7),Z5390,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z6076 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2677,(R (R Z7017 u99 99) u104 104),Z2677,Z2677⟩,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z775,(R (R Z5418 u91 91) u96 96),Z775,Z775⟩,⟨Z1758,Z6158,Z1758,Z1758⟩,⟨(R u63 Z2827 63),Z7079,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4924 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z944 84),Z5537,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1990 7),Z6440,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z7453,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z477,Z5044,Z477,Z477⟩,⟨(R u7 Z1146 7),Z5725,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2256 36),(R Z6710 u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3470,Z7677,Z3470,Z3470⟩⟩,⟨⟨Z620,Z5300,Z620,Z620⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5857 u117 117),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u57 Z2512 57),(R Z6872 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4247 u124 124),(R (R Z7798 u99 99) u104 104),(R Z4247 u124 124),(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4796,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z808 u96 96),(R (R (R Z5439 u91 91) u96 96) u117 117),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1827 36),(R Z6216 u104 104),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2878,(R Z7192 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z337 7),Z4949,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5568 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u36 Z2047 36),(R Z6508 u99 99),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3230 63),(R Z7482 u104 104),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z493,(R Z5204 u117 117),Z493,Z493⟩,⟨Z1196,Z5761,Z1196,Z1196⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6746 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3545,(R Z7732 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5325 u91 91) u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1485,Z5988,Z1485,Z1485⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6925 u99 99),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4407 u117 117),(R (R Z7826 u99 99) u104 104),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4836 u96 96) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z854 65),(R Z5470 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z6296,Z1888,Z1888⟩,⟨(R u57 Z2939 57),(R (R Z7285 u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4973,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5606 u96 96) u124 124),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 Z2128 121),(R Z6556 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R (R Z7550 u99 99) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z557,(R Z5233 u124 124),Z557,Z557⟩,⟨(R u57 Z1239 57),(R Z5781 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z2411 63),(R Z6811 u99 99),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3756,(R (R Z7750 u28 28) u99 99),Z3756,Z3756⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5366,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1574,Z6040,Z1574,Z1574⟩,⟨Z2657,(R Z6990 u116 116),Z2657,Z2657⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨Z269,(R Z4881 u124 124),Z269,Z269⟩,⟨(R u84 Z901 84),(R (R Z5499 u91 91) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6358,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2958 121),(R Z7375 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,Z5014,Z440,Z440⟩,⟨Z1112,(R Z5638 u96 96),Z1112,Z1112⟩,⟨(R Z2188 u110 110),(R Z6644 u99 99),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3412,(R Z7628 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z585,Z5271,Z585,Z585⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5832 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2472,(R (R Z6846 u28 28) u116 116),Z2472,Z2472⟩,⟨(R Z4043 u124 124),(R Z7771 u104 104),(R Z4043 u124 124),(R Z4043 u124 124)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5395 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z6092,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2688 u20 20),(R Z7025 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R Z4679 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4694 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z5401 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1718,Z6116,Z1718,Z1718⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7049,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z289,(R Z4887 u124 124),Z289,Z289⟩,⟨(R u84 Z906 84),(R (R Z5506 u91 91) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1969,Z6380,Z1969,Z1969⟩,⟨(R u121 Z2963 121),Z7428,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z456,(R Z5019 u124 124),Z456,Z456⟩,⟨(R Z1126 u94 94),(R Z5644 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2234 107),Z6664,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3424,(R Z7648 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z590,Z5285,Z590,Z590⟩,⟨Z1322,Z5840,Z1322,Z1322⟩,⟨Z2486,(R Z6854 u116 116),Z2486,Z2486⟩,⟨Z4103,(R (R Z7777 u99 99) u104 104),Z4103,Z4103⟩⟩⟩,⟨⟨⟨Z35,Z4770,Z35,Z35⟩,⟨Z780,(R Z5425 u91 91),Z780,Z780⟩,⟨Z1763,Z6168,Z1763,Z1763⟩,⟨(R u63 Z2840 63),Z7112,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4932,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z998 84),Z5545,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),Z6452,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7462,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z482,(R Z5051 u117 117),Z482,Z482⟩,⟨(R u71 Z1163 71),(R Z5734 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2261,Z6719,Z2261,Z2261⟩,⟨Z3491,(R Z7693 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z628,(R (R Z5308 u117 117) u124 124),Z628,Z628⟩,⟨(R u84 Z1434 84),(R Z5866 u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2535 121),(R Z6879 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4299 u117 117),(R Z7808 u104 104),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4807 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z817 1),(R Z5457 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1832 36),Z6240,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7252 u28 28) u104 104),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4956 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1025,(R Z5577 u117 117),Z1025,Z1025⟩,⟨(R u57 Z2091 57),(R Z6528 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7507 u104 104),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z519 u43 43),(R Z5212 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1206,Z5768,Z1206,Z1206⟩,⟨Z2336,(R Z6762 u116 116),Z2336,Z2336⟩,⟨Z3613,(R Z7737 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z657,(R Z5338 u124 124),Z657,Z657⟩,⟨(R Z1497 u94 94),(R Z6004 u99 99),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2610 u116 116),Z6938,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R Z4462 u96 96) u124 124),(R (R Z7844 u104 104) u116 116),(R (R Z4462 u96 96) u124 124),(R (R Z4462 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4856,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z873,(R Z5485 u91 91),Z873,Z873⟩,⟨Z1902,(R Z6312 u28 28),Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z7300 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4983 u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1077,(R (R Z5615 u96 96) u124 124),Z1077,Z1077⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6576 u99 99),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R (R Z7592 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z574,(R Z5242 u96 96),Z574,Z574⟩,⟨(R u57 Z1250 57),Z5818,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2429,Z6823,Z2429,Z2429⟩,⟨Z3854,(R Z7755 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z707 7),Z5374,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6054,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2664 u99 99) u116 116),Z7001,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4713 u117 117) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z754,(R Z5406 u124 124),Z754,Z754⟩,⟨Z1729,(R Z6130 u28 28),Z1729,Z1729⟩,⟨(R u126 Z2812 126),(R Z7061 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z293,(R Z4892 u124 124),Z293,Z293⟩,⟨Z910,(R Z5515 u96 96),Z910,Z910⟩,⟨(R Z1975 u110 110),Z6408,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7446 u28 28) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z461,Z5036,Z461,Z461⟩,⟨(R u7 Z1132 7),(R (R Z5650 u96 96) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R (R Z6682 u104 104) u116 116),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3430,Z7659,Z3430,Z3430⟩⟩,⟨⟨Z594,Z5292,Z594,Z594⟩,⟨Z1338,(R Z5845 u124 124),Z1338,Z1338⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6861 u116 116),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R Z4203 u96 96),(R Z7785 u116 116),(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z788,(R (R Z5429 u91 91) u124 124),Z788,Z788⟩,⟨(R u36 Z1820 36),Z6188,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2857,(R Z7136 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z330 71),(R Z4937 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1004 84),(R Z5549 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6472,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 Z3197 126),(R (R Z7469 u99 99) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z486,(R Z5195 u96 96),Z486,Z486⟩,⟨(R u71 Z1171 71),(R Z5739 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2275 107),(R Z6729 u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3503,(R (R Z7713 u99 99) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z635,(R Z5317 u91 91),Z635,Z635⟩,⟨Z1459,Z5960,Z1459,Z1459⟩,⟨(R u121 Z2548 121),Z6892,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4307 u124 124),(R Z7813 u116 116),(R Z4307 u124 124),(R Z4307 u124 124)⟩⟩⟩,⟨⟨⟨Z88,(R Z4813 u96 96),Z88,Z88⟩,⟨(R u65 Z840 65),(R Z5461 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1836 36),(R Z6256 u28 28),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2913,(R Z7263 u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4962 u91 91) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1046,(R (R Z5582 u117 117) u124 124),Z1046,Z1046⟩,⟨(R u121 Z2115 121),(R Z6538 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z7531,Z3318,Z3318⟩⟩,⟨⟨Z546,(R (R Z5218 u91 91) u117 117),Z546,Z546⟩,⟨(R u84 Z1215 84),(R Z5772 u124 124),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2345 u110 110),(R Z6783 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3661,(R (R Z7741 u28 28) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5346 u96 96),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1554,Z6016,Z1554,Z1554⟩,⟨Z2619,Z6965,Z2619,Z2619⟩,⟨Z4543,(R Z7849 u116 116),Z4543,Z4543⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z5490 u91 91) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6332 u104 104),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),Z7337,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4987 u96 96) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5628 u96 96) u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2166,(R Z6596 u116 116),Z2166,Z2166⟩,⟨Z3378,Z7597,Z3378,Z3378⟩⟩,⟨⟨Z578,Z5260,Z578,Z578⟩,⟨(R u121 Z1270 121),Z5823,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2438 107),(R Z6837 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3947,(R (R Z7762 u28 28) u104 104),Z3947,Z3947⟩⟩,⟨⟨(R u7 Z716 7),(R Z5378 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6062 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u36 Z2669 36),Z7008,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z770,(R Z5412 u117 117),Z770,Z770⟩,⟨Z1755,Z6138,Z1755,Z1755⟩,⟨(R u126 Z2818 126),(R Z7075 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4899 u117 117) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z940 u20 20),(R (R Z5519 u96 96) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),Z6428,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z7450 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z472,(R Z5040 u124 124),Z472,Z472⟩,⟨(R u7 Z1141 7),(R Z5713 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2253 36),Z6700,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3447,(R (R Z7671 u99 99) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z599,(R Z5296 u124 124),Z599,Z599⟩,⟨Z1353,(R Z5853 u117 117),Z1353,Z1353⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6866 u99 99),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z4243,Z7793,Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z799,(R (R Z5436 u91 91) u96 96),Z799,Z799⟩,⟨(R u36 Z1824 36),Z6200,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7164 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z334,Z4946,Z334,Z334⟩,⟨(R u84 Z1013 84),(R Z5562 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u36 Z2041 36),Z6492,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7479 u104 104),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z490,Z5201,Z490,Z490⟩,⟨Z1177,(R Z5747 u117 117),Z1177,Z1177⟩,⟨Z2306,(R Z6741 u99 99),Z2306,Z2306⟩,⟨Z3521,(R (R Z7725 u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R Z646 u69 69),(R Z5322 u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5976,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6919,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4363 u91 91) u124 124),(R (R Z7823 u99 99) u104 104),(R (R Z4363 u91 91) u124 124),(R (R Z4363 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4828 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z849 65),(R Z5467 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z6284,Z1879,Z1879⟩,⟨(R Z2928 u104 104),(R Z7274 u99 99),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z368 71),Z4968,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1054,(R Z5602 u96 96),Z1054,Z1054⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6550 u28 28) u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3323,(R Z7541 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z551,Z5224,Z551,Z551⟩,⟨(R u84 Z1227 84),(R Z5777 u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2403,(R Z6791 u116 116),Z2403,Z2403⟩,⟨Z3689,(R Z7745 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z683,(R (R Z5350 u96 96) u124 124),Z683,Z683⟩,⟨(R u63 Z1560 63),Z6028,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2631,Z6976,Z2631,Z2631⟩,Z4566⟩⟩,⟨⟨⟨Z265,(R Z4866 u124 124),Z265,Z265⟩,⟨Z895,(R (R Z5495 u91 91) u117 117),Z895,Z895⟩,⟨Z1928,Z6352,Z1928,Z1928⟩,⟨(R u121 Z2955 121),(R Z7354 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5007,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1103,(R (R Z5634 u96 96) u117 117),Z1103,Z1103⟩,⟨(R Z2185 u110 110),(R Z6632 u99 99),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3386,Z7622,Z3386,Z3386⟩⟩,⟨⟨Z582,Z5265,Z582,Z582⟩,⟨(R Z1282 u91 91),(R Z5828 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2459,(R (R Z6843 u28 28) u104 104),Z2459,Z2459⟩,⟨Z4026,(R (R Z7766 u28 28) u116 116),Z4026,Z4026⟩⟩,⟨⟨(R u7 Z723 7),Z5391,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z6080,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u36 Z2678 36),(R (R Z7020 u99 99) u116 116),(R u36 Z2678 36),(R u36 Z2678 36)⟩,(R Z4665 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z776,(R Z5420 u91 91),Z776,Z776⟩,⟨(R Z1759 u100 100),Z6160,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u63 Z2830 63),(R Z7080 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4926,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z947 84),(R Z5538 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1992 7),(R Z6442 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7457,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z478,(R Z5045 u124 124),Z478,Z478⟩,⟨(R u7 Z1148 7),Z5727,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2257 36),(R Z6712 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3471,(R Z7679 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z621,(R Z5301 u124 124),Z621,Z621⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5858 u117 117) u124 124),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2515 57),(R Z6874 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4271,(R Z7799 u99 99),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4797 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z809 u96 96),(R (R Z5440 u91 91) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1828 36),Z6224,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2884,Z7198,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z338 7),(R Z4950 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5570 u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u36 Z2048 36),Z6512,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3231 63),(R Z7484 u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z514,(R Z5206 u124 124),Z514,Z514⟩,⟨Z1197,Z5762,Z1197,Z1197⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6754 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3546,(R Z7733 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z651 u69 69),Z5333,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1487,(R Z5990 u28 28),Z1487,Z1487⟩,⟨Z2596,Z6926,Z2596,Z2596⟩,⟨(R Z4413 u124 124),(R Z7827 u99 99),(R Z4413 u124 124),(R Z4413 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z4851,Z141,Z141⟩,⟨(R u65 Z856 65),(R (R Z5471 u91 91) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z6300,Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z7290 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4975 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5610 u96 96),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2140,(R Z6560 u28 28),Z2140,Z2140⟩,⟨Z3352,(R (R Z7559 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z559,(R Z5237 u96 96),Z559,Z559⟩,⟨(R u57 Z1242 57),(R Z5783 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2415 63),(R Z6813 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3757,(R (R Z7751 u28 28) u99 99),Z3757,Z3757⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5367,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z6044,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6992 u28 28),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R Z4581 u124 124)⟩⟩,⟨⟨⟨Z270,Z4883,Z270,Z270⟩,⟨(R u84 Z902 84),(R Z5500 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6360,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2959 121),(R (R Z7378 u99 99) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z446,Z5015,Z446,Z446⟩,⟨Z1114,(R (R Z5639 u96 96) u117 117),Z1114,Z1114⟩,⟨(R u107 Z2219 107),(R (R Z6646 u99 99) u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3413,(R Z7632 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z586,Z5272,Z586,Z586⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5833 u117 117) u124 124),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6848,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨(R Z4069 u96 96),Z7772,(R Z4069 u96 96),(R Z4069 u96 96)⟩⟩,⟨⟨(R u71 Z739 71),Z5397,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z6100,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2731,Z7026,Z2731,Z2731⟩,Z4682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4703 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),Z5403,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1723 36),Z6124,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7051 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z290,Z4889,Z290,Z290⟩,⟨Z907,(R Z5511 u96 96),Z907,Z907⟩,⟨(R (R Z1971 u104 104) u110 110),Z6392,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2964 121),(R Z7442 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z457,Z5030,Z457,Z457⟩,⟨(R Z1127 u94 94),(R (R Z5645 u96 96) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6666 u116 116),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3425,Z7652,Z3425,Z3425⟩⟩,⟨⟨Z591,Z5287,Z591,Z591⟩,⟨Z1328,(R Z5841 u124 124),Z1328,Z1328⟩,⟨Z2487,(R Z6856 u99 99),Z2487,Z2487⟩,⟨(R Z4106 u117 117),(R Z7778 u99 99),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z782,(R Z5426 u91 91),Z782,Z782⟩,⟨(R Z1764 u100 100),Z6176,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u63 Z2842 63),(R Z7128 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4933 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z999 84),Z5546,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2018 71),(R Z6456 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7463 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z483,(R (R Z5052 u117 117) u124 124),Z483,Z483⟩,⟨(R u71 Z1165 71),Z5735,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2262 36),(R Z6724 u99 99),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3498,(R (R Z7695 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z629,(R Z5310 u124 124),Z629,Z629⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5869 u117 117) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u121 Z2541 121),(R Z6881 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4303,(R Z7809 u104 104),Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4808 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),(R Z5458 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1833 36),Z6244,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7253 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4959 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1027,Z5578,Z1027,Z1027⟩,⟨(R u57 Z2093 57),Z6532,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3304 126),Z7509,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z5215 u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1207 u20 20),Z5769,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2339,Z6764,Z2339,Z2339⟩,⟨Z3644,(R Z7738 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z663,(R Z5341 u96 96),Z663,Z663⟩,⟨(R Z1498 u94 94),Z6008,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2611,(R Z6939 u99 99),Z2611,Z2611⟩,⟨(R (R Z4463 u96 96) u124 124),(R Z7845 u104 104),(R (R Z4463 u96 96) u124 124),(R (R Z4463 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4857 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z882,(R (R Z5486 u91 91) u124 124),Z882,Z882⟩,⟨Z1908,Z6316,Z1908,Z1908⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7308,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4984 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1079,(R Z5625 u96 96),Z1079,Z1079⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6580,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3373,(R Z7593 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z575,(R (R Z5243 u96 96) u117 117),Z575,Z575⟩,⟨(R u57 Z1251 57),(R Z5819 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2431,(R Z6824 u104 104),Z2431,Z2431⟩,⟨Z3866,(R (R Z7759 u28 28) u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z710 7),Z5375,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z6056,Z1614,Z1614⟩,⟨(R Z2665 u99 99),Z7003,(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4641 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4715 u117 117) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R Z5408 u117 117),Z758,Z758⟩,⟨Z1743,(R Z6132 u28 28),Z1743,Z1743⟩,⟨(R u126 Z2813 126),(R Z7072 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z294 u69 69),Z4895,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z915,(R Z5516 u96 96),Z915,Z915⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6412 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3018,(R Z7447 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z467,Z5037,Z467,Z467⟩,⟨(R u7 Z1135 7),Z5710,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R (R Z6684 u104 104) u116 116),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3443,Z7661,Z3443,Z3443⟩⟩,⟨⟨Z595,Z5293,Z595,Z595⟩,⟨(R Z1339 u94 94),(R Z5847 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6863 u99 99),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z4210,(R Z7787 u104 104),Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4779,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z791,(R (R Z5432 u91 91) u96 96),Z791,Z791⟩,⟨(R u36 Z1821 36),Z6192,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2858,(R Z7143 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z331 71),Z4941,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1007 84),Z5559,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z2031 36),(R Z6476 u104 104),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u126 Z3200 126),(R Z7470 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z487,Z5197,Z487,Z487⟩,⟨(R u71 Z1172 71),(R Z5741 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2281,Z6732,Z2281,Z2281⟩,⟨Z3505,(R (R Z7716 u99 99) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z638,(R Z5319 u91 91),Z638,Z638⟩,⟨Z1461,Z5964,Z1461,Z1461⟩,⟨Z2560,(R Z6894 u99 99),Z2560,Z2560⟩,⟨(R Z4313 u91 91),(R Z7815 u116 116),(R Z4313 u91 91),(R Z4313 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z843 65),(R (R Z5462 u91 91) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1837 36),Z6260,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7265 u99 99),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4963 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1049,(R Z5584 u124 124),Z1049,Z1049⟩,⟨(R u121 Z2117 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z7534 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z547,(R Z5219 u91 91),Z547,Z547⟩,⟨(R u84 Z1220 84),Z5774,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2346 u110 110),(R Z6786 u99 99),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3663,(R Z7742 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5347 u96 96),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1557 63),Z6020,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2620,(R Z6972 u28 28),Z2620,Z2620⟩,⟨(R Z4547 u124 124),(R Z7851 u116 116),(R Z4547 u124 124),(R Z4547 u124 124)⟩⟩⟩,⟨⟨⟨Z247,Z4863,Z247,Z247⟩,⟨(R u84 Z891 84),(R Z5491 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6340,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2952 121),(R Z7338 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4989 u96 96) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5629 u96 96),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2171,Z6600,Z2171,Z2171⟩,⟨Z3382,(R Z7603 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z579,Z5261,Z579,Z579⟩,⟨(R u121 Z1271 121),(R Z5824 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2440 107),(R Z6839 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨(R Z3998 u96 96),(R Z7763 u28 28),(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩,⟨⟨(R u7 Z719 7),Z5379,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6064 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u36 Z2672 36),Z7010,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4738 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z771,(R (R Z5413 u117 117) u124 124),Z771,Z771⟩,⟨Z1756,(R Z6142 u99 99),Z1756,Z1756⟩,⟨(R Z2821 u117 117),(R Z7077 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4901 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z942 u20 20),Z5532,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1986 7),(R Z6432 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7451 u28 28) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z473,Z5042,Z473,Z473⟩,⟨(R u7 Z1143 7),Z5714,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z6704 u116 116),Z2254,Z2254⟩,⟨Z3449,(R Z7673 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z609,Z5298,Z609,Z609⟩,⟨Z1358,Z5854,Z1358,Z1358⟩,⟨Z2507,(R (R Z6867 u99 99) u116 116),Z2507,Z2507⟩,⟨(R Z4245 u124 124),Z7795,(R Z4245 u124 124),(R Z4245 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4792,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z805 u96 96),(R (R Z5437 u91 91) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1825 36),(R Z6208 u99 99),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2876 u127 127),(R (R Z7165 u104 104) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4947,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1017 84),(R Z5564 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z2042 36),(R Z6496 u28 28),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3228 63),(R Z7480 u104 104),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z491,Z5202,Z491,Z491⟩,⟨Z1182,(R (R Z5748 u117 117) u124 124),Z1182,Z1182⟩,⟨Z2310,(R Z6743 u104 104),Z2310,Z2310⟩,⟨Z3522,(R Z7728 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5323 u91 91) u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5980,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6923,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4403,(R (R Z7824 u99 99) u104 104),Z4403,Z4403⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4832 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z851 65),(R Z5468 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1883,(R Z6288 u116 116),Z1883,Z1883⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7275 u99 99),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R Z386 u104 104),Z4971,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1060,(R Z5603 u96 96),Z1060,Z1060⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6552 u28 28) u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3325,(R (R Z7547 u99 99) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z553,Z5227,Z553,Z553⟩,⟨(R Z1232 u96 96),(R Z5779 u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u63 Z2404 63),(R Z6801 u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3752,(R (R Z7746 u28 28) u116 116),Z3752,Z3752⟩⟩,⟨⟨Z689,Z5363,Z689,Z689⟩,⟨(R u63 Z1562 63),Z6032,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2632,(R Z6977 u104 104),Z2632,Z2632⟩,Z4567⟩⟩,⟨⟨⟨Z267,(R Z4879 u117 117),Z267,Z267⟩,⟨Z897,(R Z5496 u91 91),Z897,Z897⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨(R u121 Z2956 121),(R (R Z7357 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5008 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1105,(R Z5635 u96 96),Z1105,Z1105⟩,⟨Z2186,(R (R Z6634 u99 99) u104 104),Z2186,Z2186⟩,⟨Z3388,(R (R Z7625 u104 104) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z583,(R Z5266 u124 124),Z583,Z583⟩,⟨Z1288,Z5829,Z1288,Z1288⟩,⟨Z2461,(R Z6844 u28 28),Z2461,Z2461⟩,⟨Z4030,(R (R Z7768 u28 28) u116 116),Z4030,Z4030⟩⟩,⟨⟨(R u7 Z725 7),Z5392,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z6084 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u36 Z2680 36),(R Z7022 u104 104),(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4666 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4748,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z777,(R Z5421 u91 91),Z777,Z777⟩,⟨(R Z1760 u100 100),(R Z6162 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2833 63),Z7087,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4927,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z950 84),Z5539,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1993 7),(R Z6444 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7458,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z479,(R Z5047 u117 117),Z479,Z479⟩,⟨(R u7 Z1149 7),(R Z5728 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,Z6713,Z2258,Z2258⟩,⟨Z3472,(R (R Z7680 u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z623,Z5304,Z623,Z623⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5860 u124 124),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2518 57),(R Z6875 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4286,(R Z7800 u99 99),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4799 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z810 u96 96),(R (R (R Z5441 u91 91) u96 96) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1829 36),(R Z6226 u116 116),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2885,(R Z7200 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z339 7),(R Z4952 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5573 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2054,(R Z6516 u104 104),Z2054,Z2054⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7486 u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z515 u43 43),(R Z5208 u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1202,Z5763,Z1202,Z1202⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6757 u99 99),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3548,(R (R Z7734 u28 28) u99 99),Z3548,Z3548⟩⟩,⟨⟨Z652,Z5334,Z652,Z652⟩,⟨Z1490,(R Z5992 u28 28),Z1490,Z1490⟩,⟨Z2605,Z6931,Z2605,Z2605⟩,⟨(R Z4415 u124 124),(R (R Z7828 u99 99) u116 116),(R Z4415 u124 124),(R Z4415 u124 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4852,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z859,(R Z5481 u91 91),Z859,Z859⟩,⟨Z1894,Z6304,Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R Z7292 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4976,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5611 u96 96),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2145,(R (R Z6562 u28 28) u116 116),Z2145,Z2145⟩,⟨Z3353,(R Z7562 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z561,(R Z5239 u96 96),Z561,Z561⟩,⟨(R u57 Z1244 57),(R (R Z5784 u117 117) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 Z2417 63),(R Z6816 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3793,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3793,Z3793⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5368,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z6046,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R Z2661 u116 116),(R (R Z6996 u28 28) u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4582 u124 124)⟩⟩,⟨⟨⟨Z286,Z4884,Z286,Z286⟩,⟨(R u84 Z903 84),(R (R Z5501 u91 91) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6362 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2960 121),(R (R Z7381 u99 99) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z450,Z5016,Z450,Z450⟩,⟨Z1118,(R Z5640 u96 96),Z1118,Z1118⟩,⟨(R u107 Z2221 107),(R (R Z6648 u99 99) u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3415,(R Z7636 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z587,(R Z5273 u117 117),Z587,Z587⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5835 u124 124),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6849 u99 99),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4094,(R Z7774 u116 116),Z4094,Z4094⟩⟩,⟨⟨(R u71 Z740 71),Z5398,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),Z6108,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z7032 u116 116),Z2735,Z2735⟩,Z4683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36179 ok36179)
