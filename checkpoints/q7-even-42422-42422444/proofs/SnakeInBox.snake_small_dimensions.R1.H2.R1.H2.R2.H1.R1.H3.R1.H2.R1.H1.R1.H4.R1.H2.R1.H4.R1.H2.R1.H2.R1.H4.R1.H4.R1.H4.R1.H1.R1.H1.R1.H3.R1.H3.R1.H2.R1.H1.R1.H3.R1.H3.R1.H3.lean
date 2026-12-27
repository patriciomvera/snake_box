import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s24174 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855446045267516456984) (lf 155653) (lf 155653)) (node (lf 3959857203) (lf 1035926877187440692) (lf 3959857203) (lf 3959857203)) (node (lf 6778806339) (lf 9150666034429723279432) (lf 6778806339) (lf 6778806339)) (node (lf 3211601) (lf 101166210138138) (lf 3211601) (lf 3211601))) (node (node (lf 1543675923) (lf 85770363158556) (lf 1543675923) (lf 1543675923)) (node (lf 12953559197) (lf 100061598548022) (lf 12953559197) (lf 12953559197)) (node (lf 62129856897103) (lf 123152416637018) (lf 62129856897103) (lf 62129856897103)) (lf 83568923705351)) (node (node (lf 1843353) (lf 6715425585324827770924) (lf 1843353) (lf 1843353)) (node (lf 44535120453641) (lf 7114162234) (lf 44535120453641) (lf 44535120453641)) (node (lf 25233924184) (lf 137998642167828) (lf 25233924184) (lf 25233924184)) (lf 6040420363)) (node (node (lf 1368201) (lf 1008900880974168108) (lf 1368201) (lf 1368201)) (node (lf 1720516) (lf 1008911876090445888) (lf 1720516) (lf 1720516)) (node (lf 3227941) (lf 138002668699728) (lf 3227941) (lf 3227941)) (lf 8412535036313332006936))) (node (node (node (lf 2483101701) (lf 1116976278928293912) (lf 2483101701) (lf 2483101701)) (node (lf 169328347742228) (lf 98964502954036) (lf 169328347742228) (lf 169328347742228)) (node (lf 125909316706469) (lf 136347495645260) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 1071957877524906022) (lf 3514795) (lf 3514795))) (node (node (lf 10182836931262867980292) (lf 8486403079600620503068) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 175926223028272) (lf 1035927976699183158) (lf 175926223028272) (lf 175926223028272)) (node (lf 202317723713616) (lf 1117024657037197402) (lf 202317723713616) (lf 202317723713616)) (lf 85770362912779)) (node (node (lf 11476983971) (lf 819749696221659180) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 8456454202) (lf 114912455598217) (lf 114912455598217)) (node (lf 17249018081) (lf 16844832794) (lf 17249018081) (lf 17249018081)) (lf 136347495645195)) (node (node (lf 1409195) (lf 1035922480751755308) (lf 1409195) (lf 1409195)) (node (lf 14430126278) (lf 1035933474525855808) (lf 14430126278) (lf 14430126278)) (node (lf 3440941) (lf 101164197068808) (lf 3440941) (lf 3440941)) (lf 83571339903000))) (node (node (node (lf 13221798021) (lf 7379508363183486566428) (lf 13221798021) (lf 13221798021)) (node (lf 11437512780695877238806) (lf 100060658876470) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16175128805) (lf 131948912394316) (lf 16175128805) (lf 16175128805)) (node (lf 3285391) (lf 936856486981271620) (lf 3285391) (lf 3285391))) (node (node (lf 10256777027746147745798) (lf 8412679153700431380508) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14161584323) (lf 8855473083357955145782) (lf 14161584323) (lf 14161584323)) (node (lf 811059) (lf 1080989262411546724) (lf 811059) (lf 811059)) (lf 900818886352863243)) (node (node (lf 15369281699) (lf 1116987273641410604) (lf 15369281699) (lf 15369281699)) (node (lf 6376005711) (lf 131948912394298) (lf 6376005711) (lf 6376005711)) (node (lf 3514795) (lf 137999849963558) (lf 3514795) (lf 3514795)) (lf 7895909108658213191704)) (node (node (lf 8707709976289488486564) (lf 864790088797077556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12691792317210438467608) (lf 1080973869248512072) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3391803) (lf 74773099642888) (lf 3391803) (lf 3391803)) (lf 8412616101106624823320))) (node (node (node (lf 80999653353768227677749252) (lf 8486322014807327686684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953526453) (lf 8486367065097252634678) (lf 12953526453) (lf 12953526453)) (node (lf 1974473) (lf 9150593984532266614870) (lf 1974473) (lf 1974473)) (node (lf 3473785) (lf 108857557303358) (lf 3473785) (lf 3473785))) (node (node (lf 50031738724379) (lf 9150593952646429409308) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 1116998268757737530) (lf 1630279) (lf 1630279)) (node (lf 8523800679) (lf 137997836304392) (lf 8523800679) (lf 8523800679)) (lf 117653516009483)) (node (node (lf 56628540137507) (lf 900814490588217388) (lf 56628540137507) (lf 56628540137507)) (node (lf 101553310987325458780586000) (lf 105559156686912) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293455) (lf 16845832254) (lf 3293455) (lf 3293455)) (lf 7379508360984463310872)) (node (node (lf 62126769446959) (lf 864790091615698996) (lf 62126769446959) (lf 62126769446959)) (node (lf 1567305452923486236) (lf 1117002666804461640) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3178821) (lf 891794094777942036) (lf 3178821) (lf 3178821)) (lf 8265105198911463276568)))) (node (node (node (node (lf 286731) (lf 1026904285038542872) (lf 286731) (lf 286731)) (node (lf 3959840787) (lf 98964502839348) (lf 3959840787) (lf 3959840787)) (node (lf 15369789635) (lf 1008923970718318668) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 108857557303322) (lf 3359063) (lf 3359063))) (node (node (lf 1812127763) (lf 864776896402423836) (lf 1812127763) (lf 1812127763)) (node (lf 864795044384964764) (lf 100062672289846) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 61030076833871) (lf 1035953265466703962) (lf 61030076833871) (lf 61030076833871)) (lf 774704900767711243)) (node (node (lf 15101075613) (lf 810742496027377708) (lf 15101075613) (lf 15101075613)) (node (lf 48933166948361) (lf 117653784674362) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105595) (lf 138000520839190) (lf 2105595) (lf 2105595)) (lf 126450682920971)) (node (node (lf 1515697) (lf 1080958476085837868) (lf 1515697) (lf 1515697)) (node (lf 1761367) (lf 1080969471202115648) (lf 1761367) (lf 1761367)) (node (lf 3211559) (lf 6051162634893771505672) (lf 3211559) (lf 3211559)) (lf 9150404799263056248856))) (node (node (node (lf 2483200005) (lf 7895981168451274506268) (lf 2483200005) (lf 2483200005)) (node (lf 103915996881045) (lf 9150593965840568942644) (lf 103915996881045) (lf 103915996881045)) (node (lf 1892455) (lf 123152416637004) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 1071950177185021994) (lf 3457381) (lf 3457381))) (node (node (lf 99516339658901) (lf 900805695837372444) (lf 99516339658901) (lf 99516339658901)) (node (lf 21475369008) (lf 100064014581814) (lf 21475369008) (lf 21475369008)) (node (lf 16175194289) (lf 8855464099248444571744) (lf 16175194289) (lf 16175194289)) (lf 94561892663307)) (node (node (lf 1351717) (lf 8855256905078282829868) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1080987063388209210) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248821441) (lf 16845094938) (lf 17248821441) (lf 17248821441)) (lf 123153758814219)) (node (node (lf 26941055131685) (lf 1080958477025542188) (lf 26941055131685) (lf 26941055131685)) (node (lf 135254360342726) (lf 1080969471202246720) (lf 135254360342726) (lf 135254360342726)) (node (lf 3211569) (lf 101164197281800) (lf 3211569) (lf 3211569)) (lf 864774697379168280))) (node (node (node (lf 581639) (lf 8264952078723155656732) (lf 581639) (lf 581639)) (node (lf 1107986675685277862) (lf 1026920777309962294) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16712081639) (lf 136347898544204) (lf 16712081639) (lf 16712081639)) (node (lf 3441009) (lf 108863999901766) (lf 3441009) (lf 3441009))) (node (node (lf 1253401) (lf 963856090620674076) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 100064014712886) (lf 1613893) (lf 1613893)) (node (lf 2023635) (lf 1080989263351119972) (lf 2023635) (lf 2023635)) (lf 1008905279020367883)) (node (node (lf 12148121765) (lf 7896071249239915102252) (lf 12148121765) (lf 12148121765)) (node (lf 7449731147) (lf 136347898544186) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 138001058709546) (lf 3211529) (lf 3211529)) (lf 702645111867277336)) (node (node (lf 3288719399) (lf 98962086772788) (lf 3288719399) (lf 3288719399)) (node (lf 6376087579) (lf 8265105225299742343240) (lf 6376087579) (lf 6376087579)) (node (lf 3522875) (lf 76970780213260) (lf 3522875) (lf 3522875)) (lf 9150485864056349065240))) (node (node (node (lf 10470137988) (lf 819740902544556060) (lf 10470137988) (lf 10470137988)) (node (lf 16711622837) (lf 864791192469504054) (lf 16711622837) (lf 16711622837)) (node (lf 1630363545429098570) (lf 8855464093750886432854) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3219847) (lf 6308954174) (lf 3219847) (lf 3219847))) (node (node (lf 10404369013426299748362) (lf 8855464061865049227292) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 127008023060679) (lf 1008916274136809530) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798647) (lf 138001058430984) (lf 7986798647) (lf 7986798647)) (lf 8456192011)) (node (node (lf 10847144912193109417990) (lf 94564040409132) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15034097864) (lf 105560230428736) (lf 15034097864) (lf 15034097864)) (node (lf 3211543) (lf 138004682702958) (lf 3211543) (lf 3211543)) (lf 8264952076524132401176)) (node (node (lf 62126769446929) (lf 7896107282434980642868) (lf 62126769446929) (lf 62126769446929)) (node (lf 69825364451415) (lf 1008916274808094792) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342661) (lf 792723697592205334) (lf 3342661) (lf 3342661)) (lf 8855401009271242670104)))) (node (node (node (node (lf 1335429) (lf 1035911484293300248) (lf 1335429) (lf 1335429)) (node (lf 12282388643) (lf 8486466143189543338036) (lf 12282388643) (lf 12282388643)) (node (lf 1035953273856082082) (lf 1080981565829988428) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342681) (lf 1071946878650138660) (lf 3342681) (lf 3342681))) (node (node (lf 115460667506835) (lf 864776897476165660) (lf 115460667506835) (lf 115460667506835)) (node (lf 35738356211759) (lf 8265105215404137693238) (lf 35738356211759) (lf 35738356211759)) (node (lf 110621361574202983892762670) (lf 125352782102618) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 963856087935844363)) (node (node (lf 2617548835) (lf 8486313016404165951532) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095304) (lf 1080981565829988410) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105533) (lf 138002668584982) (lf 2105533) (lf 2105533)) (lf 8456339467)) (node (node (lf 1400875) (lf 8855446056262632734764) (lf 1400875) (lf 1400875)) (node (lf 47834326425623) (lf 1008911876761583680) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326247) (lf 666607515802435592) (lf 3326247) (lf 3326247)) (lf 83567984459800))) (node (node (node (lf 10000343173) (lf 8486276978811053899804) (lf 10000343173) (lf 10000343173)) (node (lf 846776247694688404) (lf 1026919679543509044) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 13208400238163494748198) (lf 1035953265466703948) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408231) (lf 1071953475719905328) (lf 3408231) (lf 3408231))) (node (node (lf 12147957909) (lf 1026906483658948636) (lf 12147957909) (lf 12147957909)) (node (lf 1597507) (lf 8855446061760190873654) (lf 1597507) (lf 1597507)) (node (lf 132507057660081) (lf 1035951068054077536) (lf 132507057660081) (lf 132507057660081)) (lf 94564040146955)) (node (node (lf 55528357404677) (lf 900814488306401324) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436448843) (lf 125351439925306) (lf 5436448843) (lf 5436448843)) (node (lf 3195139) (lf 1130500274499485732) (lf 3195139) (lf 3195139)) (lf 8456585227)) (node (node (lf 1351106279510458380) (lf 7379517383576880857140) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 66526426882121) (lf 1080969472141819968) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391797) (lf 891787497708175368) (lf 3391797) (lf 3391797)) (lf 864774698452910104))) (node (node (node (lf 9740205138888510980100) (lf 819740897981153308) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416639157) (lf 1116992771199549494) (lf 12416639157) (lf 12416639157)) (node (lf 16712081637) (lf 117654858448982) (lf 16712081637) (lf 16712081637)) (node (lf 3359091) (lf 114361558040656) (lf 3359091) (lf 3359091))) (node (node (lf 48929945329673) (lf 85769021243420) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530236715013) (lf 900825483422728250) (lf 55530236715013) (lf 55530236715013)) (node (lf 1859795) (lf 126452293779558) (lf 1859795) (lf 1859795)) (lf 98964502642699)) (node (node (lf 15369412773) (lf 9150449846254446313516) (lf 15369412773) (lf 15369412773)) (node (lf 1712209) (lf 8265042170506912530496) (lf 1712209) (lf 1712209)) (node (lf 3326217) (lf 138000118513706) (lf 3326217) (lf 3326217)) (lf 774702704831594520)) (node (node (lf 4228243499) (lf 98964502691892) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 8855401035659521736776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309887) (lf 101165002047508) (lf 3309887) (lf 3309887)) (lf 1008889885857775640))) (node (node (node (lf 385041) (lf 963856087936090140) (lf 385041) (lf 385041)) (node (lf 9150449853405433594008) (lf 8265042165009354391606) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16175177957) (lf 1035945570495938646) (lf 16175177957) (lf 16175177957)) (node (lf 3408255) (lf 936857580050448454) (lf 3408255) (lf 3408255))) (node (node (lf 1279038238836817932) (lf 8855473069064303984668) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1035945575462789314) (lf 1080973869248479290) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781975) (lf 137997836812296) (lf 16577781975) (lf 16577781975)) (lf 105560230330375)) (node (node (lf 11879637157) (lf 94565114150956) (lf 11879637157) (lf 11879637157)) (node (lf 6107619411) (lf 963875879414054976) (lf 6107619411) (lf 6107619411)) (node (lf 3326231) (lf 16845045822) (lf 3326231) (lf 3326231)) (lf 810731504266543128)) (node (node (lf 11216124835161333678096) (lf 8486403092794760036404) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1843297) (lf 1026930673317609544) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 108863999754262) (lf 3293511) (lf 3293511)) (lf 1026904284635807768)))) (node (node (node (node (lf 106663500726404) (lf 1116976278525526040) (lf 106663500726404) (lf 106663500726404)) (node (lf 29140480991253) (lf 1035926877187555380) (lf 29140480991253) (lf 29140480991253)) (node (lf 195719848542244) (lf 125351037190220) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162463) (lf 101166210433062) (lf 3162463) (lf 3162463))) (node (node (lf 29139004465171) (lf 7896107269240841109532) (lf 29139004465171) (lf 29139004465171)) (node (lf 11732417495893935570990) (lf 8855401025763917086774) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 16108085478) (lf 126452293746778) (lf 16108085478) (lf 16108085478)) (lf 1026906483658555403)) (node (node (lf 3422871587) (lf 7084369473998944649260) (lf 3422871587) (lf 3422871587)) (node (lf 14027399367) (lf 126450683035706) (lf 14027399367) (lf 14027399367)) (node (lf 1720444884563640414) (lf 137999849668634) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 125351037190155)) (node (node (lf 90067113590792198824411146) (lf 9150611975841031946284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511405016791359471638) (lf 1026926275271098432) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260715) (lf 6272631650169745866760) (lf 3260715) (lf 3260715)) (lf 1026904284635545624))) (node (node (node (lf 11074117765) (lf 774704906270769180) (lf 11074117765) (lf 11074117765)) (node (lf 34638307581975) (lf 1080962875072053300) (lf 34638307581975) (lf 34638307581975)) (node (lf 16040911047) (lf 126450951569484) (lf 16040911047) (lf 16040911047)) (node (lf 3391851) (lf 12348751934) (lf 3391851) (lf 3391851))) (node (node (lf 6641530511650192507012) (lf 1116978477548535836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5033746499) (lf 1026920777712959542) (lf 5033746499) (lf 5033746499)) (node (lf 9445818464107209818288) (lf 1117015861346893920) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 94566456066055)) (node (node (lf 10773348923200854310916) (lf 1008900880973905964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436448837) (lf 126450951569466) (lf 5436448837) (lf 5436448837)) (node (lf 3318163) (lf 1130496976098770982) (lf 3318163) (lf 3318163)) (lf 6641530511643681980440)) (node (node (lf 130303739125901) (lf 8264961099116549947444) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287234073) (lf 1008916274136842312) (lf 53332287234073) (lf 53332287234073)) (node (lf 3359031) (lf 1071931485487349768) (lf 3359031) (lf 3359031)) (lf 900803493458673688))) (node (node (node (lf 221195) (lf 7896026204447548293148) (lf 221195) (lf 221195)) (node (lf 136902151184567) (lf 7896071254737473241142) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040037) (lf 8412724221582542372950) (lf 2040037) (lf 2040037)) (node (lf 3375481) (lf 130854232637534) (lf 3375481) (lf 3375481))) (node (node (lf 10268876937) (lf 8412724189696705167388) (lf 10268876937) (lf 10268876937)) (node (lf 15369576645) (lf 1008911876090232890) (lf 15369576645) (lf 15369576645)) (node (lf 8523817079) (lf 131949851967594) (lf 8523817079) (lf 8523817079)) (lf 1080963973643681803)) (node (node (lf 125905692565637) (lf 900814489514475564) (lf 125905692565637) (lf 125905692565637)) (node (lf 62127843418185) (lf 8855337980866691924032) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162383) (lf 138000520953904) (lf 3162383) (lf 3162383)) (lf 9150359763266782461976)) (node (node (lf 7449600047) (lf 864790090541957172) (lf 7449600047) (lf 7449600047)) (node (lf 745501) (lf 1026930672914874440) (lf 745501) (lf 745501)) (node (lf 3440961) (lf 891813891221798932) (lf 3440961) (lf 3440961)) (lf 1080947480969445400))) (node (node (node (lf 5435957261) (lf 1035913683047759900) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814563866) (lf 8855337975369133785142) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 62129856929895) (lf 1080981566769725526) (lf 62129856929895) (lf 62129856929895)) (lf 774702701744422923)) (node (node (lf 103364630315148) (lf 85770363551772) (lf 103364630315148) (lf 103364630315148)) (node (lf 44535120453701) (lf 6040420410) (lf 44535120453701) (lf 44535120453701)) (node (lf 2039929) (lf 1130494775330652172) (lf 2039929) (lf 2039929)) (lf 105561572507659)) (node (node (lf 11879637129) (lf 8486466138791496826924) (lf 11879637129) (lf 11879637129)) (node (lf 1761491) (lf 963875880487796800) (lf 1761491) (lf 1761491)) (node (lf 3293467) (lf 138002668585034) (lf 3293467) (lf 3293467)) (lf 819738700165857304)) (node (node (lf 16174817457) (lf 963869282075770932) (lf 16174817457) (lf 16174817457)) (node (lf 17248821457) (lf 8855473093253559795784) (lf 17248821457) (lf 17248821457)) (node (lf 3162443) (lf 108856349278230) (lf 3162443) (lf 3162443)) (lf 83571340165144))))) (node (node (node (node (node (lf 286725) (lf 9150593950447406153752) (lf 286725) (lf 286725)) (node (lf 3557187619) (lf 98963160662068) (lf 3557187619) (lf 3557187619)) (node (lf 6778806307) (lf 1080973870188331080) (lf 6778806307) (lf 6778806307)) (node (lf 3244369) (lf 93463454760986) (lf 3244369) (lf 3244369))) (node (node (lf 1812111379) (lf 7379562406379015110684) (lf 1812111379) (lf 1812111379)) (node (lf 12685058221) (lf 1008906378532192310) (lf 12685058221) (lf 12685058221)) (node (lf 69826572574799) (lf 1080987063388209242) (lf 69826572574799) (lf 69826572574799)) (lf 1026904284635267083)) (node (node (lf 1843393) (lf 810742494819418156) (lf 1843393) (lf 1843393)) (node (lf 48933166964745) (lf 131948912148538) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130745) (lf 16844537878) (lf 16712130745) (lf 16712130745)) (lf 123151745384455)) (node (node (lf 1450149) (lf 1026915279752085548) (lf 1450149) (lf 1450149)) (node (lf 1720468) (lf 1026926274868363328) (lf 1720468) (lf 1720468)) (node (lf 3260709) (lf 16845095000) (lf 3260709) (lf 3260709)) (lf 8486322012608304431128))) (node (node (node (lf 4630585349) (lf 6715389547731715719196) (lf 4630585349) (lf 4630585349)) (node (lf 101716973740181) (lf 8412724202890844700724) (lf 101716973740181) (lf 101716973740181)) (node (lf 15906676933) (lf 8456454220) (lf 15906676933) (lf 15906676933)) (node (lf 3375461) (lf 1071947978161766438) (lf 3375461) (lf 3375461))) (node (node (lf 10268876947) (lf 900805694495195164) (lf 10268876947) (lf 10268876947)) (node (lf 175926223028272) (lf 100062672404534) (lf 175926223028272) (lf 175926223028272)) (node (lf 202317723713584) (lf 131949851967578) (lf 202317723713584) (lf 202317723713584)) (lf 810742494416699403)) (node (node (lf 12013887651) (lf 8264961094718503436332) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 1026943867054456890) (lf 13490495625) (lf 13490495625)) (node (lf 17249018049) (lf 16844931098) (lf 17249018049) (lf 17249018049)) (lf 8456454151)) (node (node (lf 11544125602) (lf 1080958476085968940) (lf 11544125602) (lf 11544125602)) (node (lf 16510542034) (lf 8855473088855513284672) (lf 16510542034) (lf 16510542034)) (node (lf 3457325) (lf 882806691161735176) (lf 3457325) (lf 3457325)) (lf 7379562404179991855128))) (node (node (node (lf 73735) (lf 810733699934355484) (lf 73735) (lf 73735)) (node (lf 101167352135846) (lf 963870381587251254) (lf 101167352135846) (lf 101167352135846)) (node (lf 16711999717) (lf 8456585292) (lf 16711999717) (lf 16711999717)) (node (lf 3309935) (lf 107764488273988) (lf 3309935) (lf 3309935))) (node (node (lf 84023517546404981246148614) (lf 8486466129995403804700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15235326147) (lf 9150620988537844842550) (lf 15235326147) (lf 15235326147)) (node (lf 679987) (lf 1117018059967381604) (lf 679987) (lf 679987)) (lf 98961147199499)) (node (node (lf 99517413499043) (lf 94566456180780) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449747535) (lf 136347495776314) (lf 7449747535) (lf 7449747535)) (node (lf 3547567) (lf 137999850127398) (lf 3547567) (lf 3547567)) (lf 702645110793535512)) (node (node (lf 8707655931444491223180) (lf 900818886352912436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12691900407449987498008) (lf 1117002666804346952) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3440955) (lf 738667307118805004) (lf 3440955) (lf 3440955)) (lf 8486403077401597247512))) (node (node (node (lf 81000833945388945089052676) (lf 819740901202378780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106115288703129) (lf 864791191127326774) (lf 106115288703129) (lf 106115288703129)) (node (lf 2040009) (lf 1008923972731666518) (lf 2040009) (lf 2040009)) (node (lf 3506553) (lf 108857959956542) (lf 3506553) (lf 3506553))) (node (node (lf 50031738707987) (lf 1008892086894460956) (lf 50031738707987) (lf 50031738707987)) (node (lf 56630687899719) (lf 105561572507706) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523800663) (lf 1130493675550572552) (lf 8523800663) (lf 8523800663)) (lf 125351036928011)) (node (node (lf 56628540203047) (lf 9150485875051465343020) (lf 56628540203047) (lf 56628540203047)) (node (lf 101553901283135817486237712) (lf 1008911876090331200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178773) (lf 16845832266) (lf 3178773) (lf 3178773)) (lf 810731500911099928)) (node (node (lf 35737416605713) (lf 8855301945472603127860) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332690034775) (lf 109959619231816) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195205) (lf 81369766543380) (lf 3195205) (lf 3195205)) (lf 8412679151501408124952)))) (node (node (node (node (lf 286739) (lf 8855464059666025971736) (lf 286739) (lf 286739)) (node (lf 12282405043) (lf 963869282344288308) (lf 12282405043) (lf 12282405043)) (node (lf 15369789603) (lf 1026938369496236108) (lf 15369789603) (lf 15369789603)) (node (lf 3424599) (lf 828753601907441700) (lf 3424599) (lf 3424599))) (node (node (lf 3422740499) (lf 8265006121918684200988) (lf 3422740499) (lf 3422740499)) (node (lf 35738356244535) (lf 1080963973643862070) (lf 35738356244535) (lf 35738356244535)) (node (lf 61030076833839) (lf 125351439925338) (lf 61030076833839) (lf 61030076833839)) (lf 810733698323546123)) (node (node (lf 15101075609) (lf 7896017206044386557996) (lf 15101075609) (lf 15101075609)) (node (lf 48933703852041) (lf 1026938369496236090) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056429) (lf 16844832790) (lf 2056429) (lf 2056429)) (lf 7114162187)) (node (node (lf 1450121) (lf 1116987273641672748) (lf 1450121) (lf 1450121)) (node (lf 52232775721031) (lf 1116998268757950528) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 6272523563778688778248) (lf 3227943) (lf 3227943)) (lf 819738703521300504))) (node (node (node (lf 4630683653) (lf 774704903854850076) (lf 4630683653) (lf 4630683653)) (node (lf 846777897163571364) (lf 1008905281033994292) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 61029808136231) (lf 1080987063388209228) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 891813893100847152) (lf 3506533) (lf 3506533))) (node (node (lf 10537345173) (lf 963856087936237596) (lf 10537345173) (lf 10537345173)) (node (lf 12953526449) (lf 8412724203990356328502) (lf 12953526449) (lf 12953526449)) (node (lf 132507191877809) (lf 9150612004428334268512) (lf 132507191877809) (lf 132507191877809)) (lf 900814488306286603)) (node (node (lf 55528357404707) (lf 9150404810258172526636) (lf 55528357404707) (lf 55528357404707)) (node (lf 99739700883462732043010058) (lf 1117015860944044090) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1157561459784024256) (lf 138004682096666) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 125351439925259)) (node (node (lf 26941055131661) (lf 1116987274044571692) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348809) (lf 1116998268758081600) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244337) (lf 101164197330952) (lf 3244337) (lf 3244337)) (lf 8265006119719660945432))) (node (node (node (lf 1122313) (lf 8412526031313100505116) (lf 1122313) (lf 1122313)) (node (lf 135252279746726) (lf 1035927976698921014) (lf 135252279746726) (lf 135252279746726)) (node (lf 1974503) (lf 1008923970718351446) (lf 1974503) (lf 1974503)) (node (lf 3457393) (lf 1071965575314260038) (lf 3457393) (lf 3457393))) (node (node (lf 13745439023113) (lf 1008892084881145884) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530236715075) (lf 9150666024534118629430) (lf 55530236715075) (lf 55530236715075)) (node (lf 2023603) (lf 1117018060370149476) (lf 2023603) (lf 2023603)) (lf 1026919677798285323)) (node (node (lf 11611185285) (lf 864785692495446060) (lf 11611185285) (lf 11611185285)) (node (lf 6375989319) (lf 900825483691229248) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 138000118300714) (lf 3227913) (lf 3227913)) (lf 6641602569237720039448)) (node (node (lf 4228259887) (lf 1008905279020417076) (lf 4228259887) (lf 4228259887)) (node (lf 6107586635) (lf 8412679177889687191624) (lf 6107586635) (lf 6107586635)) (node (lf 3162431) (lf 828753600296828940) (lf 3162431) (lf 3162431)) (lf 900803496814116888))) (node (node (node (lf 11543879812) (lf 864776894657544220) (lf 11543879812) (lf 11543879812)) (node (lf 12953526425) (lf 900819986133090358) (lf 12953526425) (lf 12953526425)) (node (lf 1630363545429098538) (lf 1026938371241181270) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3416479) (lf 130849266401342) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 1026930672914726970) (lf 127008023044291) (lf 127008023044291)) (node (lf 7986667575) (lf 137997836599304) (lf 7986667575) (lf 7986667575)) (lf 105558217064459)) (node (node (lf 12282290339) (lf 1008900880974053420) (lf 12282290339) (lf 12282290339)) (node (lf 16107839688) (lf 1080969471202000960) (lf 16107839688) (lf 16107839688)) (node (lf 3227927) (lf 138001997414462) (lf 3227927) (lf 3227927)) (lf 8412526029114077249560)) (node (node (lf 11215908654132681342992) (lf 900818887560986676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825364418639) (lf 9150593976835685220424) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162439) (lf 101166210138134) (lf 3162439) (lf 3162439)) (lf 9150548914451132366872)))) (node (node (node (node (lf 1597573) (lf 8855473066865280729112) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 8855401024664405458996) (lf 12282388627) (lf 12282388627)) (node (lf 1876069) (lf 1117010363385823308) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 828759099599880230) (lf 3490139) (lf 3490139))) (node (node (lf 1220629) (lf 8855301932278463594524) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 8412679167994082541622) (lf 69823350956087) (lf 69823350956087)) (node (lf 16108085478) (lf 126450951569498) (lf 16108085478) (lf 16108085478)) (lf 85767946993675)) (node (node (lf 2885984291) (lf 8855247897879028072492) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 117656200593466) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941693) (lf 16845094934) (lf 1941693) (lf 1941693)) (lf 117653784674311)) (node (node (lf 32438613270563) (lf 1008900882987483180) (lf 32438613270563) (lf 32438613270563)) (node (lf 52232641372183) (lf 9150593972437638709312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162411) (lf 101164196741128) (lf 3162411) (lf 3162411)) (lf 963853888912834584))) (node (node (node (lf 11074084997) (lf 774704904928591900) (lf 11074084997) (lf 11074084997)) (node (lf 846777897163456660) (lf 8855473082258443518004) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 13208400242012120989734) (lf 125351439925324) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424615) (lf 108863999754302) (lf 3424615) (lf 3424615))) (node (node (lf 10537312389) (lf 1035913683047907356) (lf 10537312389) (lf 10537312389)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 17248952529) (lf 1080987063388291168) (lf 17248952529) (lf 17248952529)) (lf 1008900880973791243)) (node (node (lf 55528894275589) (lf 94563100737580) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921869) (lf 1080989262411497530) (lf 44535388921869) (lf 44535388921869)) (node (lf 3227907) (lf 138001058660388) (lf 3227907) (lf 3227907)) (lf 131949851967499)) (node (node (lf 1351104630041640972) (lf 819754093328646196) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106505241) (lf 1116998269160849472) (lf 48934106505241) (lf 48934106505241)) (node (lf 3424565) (lf 936823494652968968) (lf 3424565) (lf 3424565)) (lf 8855301930079440338968))) (node (node (node (lf 13490135177) (lf 7084369465202851627036) (lf 13490135177) (lf 13490135177)) (node (lf 101717107974297) (lf 100064014319670) (lf 101717107974297) (lf 101717107974297)) (node (lf 16175112393) (lf 1080981565830021206) (lf 16175112393) (lf 16175112393)) (node (lf 3391859) (lf 114361558089808) (lf 3391859) (lf 3391859))) (node (node (lf 1261056275853262868) (lf 1080949679992815644) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11953832472922519257092) (lf 105558217064506) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1728691) (lf 9150666050922397696102) (lf 1728691) (lf 1728691)) (lf 900819985864507399)) (node (node (lf 15369281669) (lf 864785694911365164) (lf 15369281669) (lf 15369281669)) (node (lf 62127843434573) (lf 8412616123096857378880) (lf 62127843434573) (lf 62127843434573)) (node (lf 3195149) (lf 138000118562858) (lf 3195149) (lf 3195149)) (lf 8412490000317058220056)) (node (node (lf 7449468971) (lf 7379562419573154644020) (lf 7449468971) (lf 7449468971)) (node (lf 12765570287405265141786) (lf 9150548940839411433544) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3350935) (lf 81368021385236) (lf 3350935) (lf 3350935)) (lf 1026904284635693080))) (node (node (node (lf 9961593105863934033926) (lf 85767947239452) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 34638576050203) (lf 8412616117599299239990) (lf 34638576050203) (lf 34638576050203)) (node (lf 16175177901) (lf 1080981565830152278) (lf 16175177901) (lf 16175177901)) (node (lf 3441023) (lf 936857580453101638) (lf 3441023) (lf 3441023))) (node (node (lf 10537312397) (lf 1035913684658733084) (lf 10537312397) (lf 10537312397)) (node (lf 126458200129735) (lf 1117002666804314170) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781943) (lf 137997836861448) (lf 16577781943) (lf 16577781943)) (lf 105560230330379)) (node (node (lf 12416508069) (lf 94566456328236) (lf 12416508069) (lf 12416508069)) (node (lf 5839151171) (lf 8265105220901695832128) (lf 5839151171) (lf 5839151171)) (node (lf 3490073) (lf 16845094974) (lf 3490073) (lf 3490073)) (lf 819738698957897752)) (node (node (lf 12953460909) (lf 8855337974269622157364) (lf 12953460909) (lf 12953460909)) (node (lf 6510338137) (lf 9150611991234194735176) (lf 6510338137) (lf 6510338137)) (node (lf 3342663) (lf 114361557975062) (lf 3342663) (lf 3342663)) (lf 83569997987864)))) (node (node (node (node (lf 1089541) (lf 83571340296216) (lf 1089541) (lf 1089541)) (node (lf 169328347856932) (lf 98963160776756) (lf 169328347856932) (lf 169328347856932)) (node (lf 1603336999258325028) (lf 126450683035724) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211615) (lf 936849888703545382) (lf 3211615) (lf 3211615))) (node (node (lf 29139004497941) (lf 900805693421453340) (lf 29139004497941) (lf 29139004497941)) (node (lf 11732696719620923899950) (lf 963870384271835190) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1958118) (lf 131948912394330) (lf 1958118) (lf 1958118)) (lf 1080949679992307723)) (node (node (lf 11476967587) (lf 7379517379178834346028) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 7114276922) (lf 114912455614601) (lf 114912455614601)) (node (lf 1720444884563640382) (lf 138000118136858) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 126450683035659)) (node (node (lf 90068884478223274941366282) (lf 1026915281496997932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215052822) (lf 8855464081656258527296) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309867) (lf 6493992579054663139336) (lf 3309867) (lf 3309867)) (lf 1035911484024504344))) (node (node (node (lf 13221601413) (lf 6715425576528734748700) (lf 13221601413) (lf 13221601413)) (node (lf 65424633159703) (lf 1116991672091082804) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040911015) (lf 1080990361923141708) (lf 16040911015) (lf 16040911015)) (node (lf 3441003) (lf 12348801086) (lf 3441003) (lf 3441003))) (node (node (lf 47832447000599) (lf 85770363306012) (lf 47832447000599) (lf 47832447000599)) (node (lf 5570650179) (lf 8855464076158700388406) (lf 5570650179) (lf 5570650179)) (node (lf 974947) (lf 1035953265735155812) (lf 974947) (lf 974947)) (lf 94566456066059)) (node (node (lf 10773348927599370608644) (lf 1035922479140782124) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 44535388872717) (lf 1080990361923141690) (lf 44535388872717) (lf 44535388872717)) (node (lf 3326211) (lf 1130500274633703462) (lf 3326211) (lf 3326211)) (lf 702645108646051864)) (node (node (lf 97318390243469) (lf 8412535051706494795828) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769369) (lf 1026930672914759752) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424567) (lf 891787498916200456) (lf 3424567) (lf 3424567)) (lf 7896107267041817853976))) (node (node (node (lf 352267) (lf 819740900128636956) (lf 352267) (lf 352267)) (node (lf 12416639129) (lf 864791190053584950) (lf 12416639129) (lf 12416639129)) (node (lf 1876169) (lf 8486511197877514797142) (lf 1876169) (lf 1876169)) (node (lf 3408249) (lf 891820483057057854) (lf 3408249) (lf 3408249))) (node (node (lf 12416393365) (lf 8486511165991677591580) (lf 12416393365) (lf 12416393365)) (node (lf 13490495621) (lf 1026926274868150330) (lf 13490495621) (lf 13490495621)) (node (lf 8121147495) (lf 136347898544234) (lf 8121147495) (lf 8121147495)) (lf 100064014286859)) (node (node (lf 125906229436549) (lf 8265042159511796252716) (lf 125906229436549) (lf 125906229436549)) (node (lf 62128917192781) (lf 9150485886046581620800) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211535) (lf 1130512369932877872) (lf 3211535) (lf 3211535)) (lf 774702707247513624)) (node (node (lf 1450033) (lf 8265006135112823734324) (lf 1450033) (lf 1450033)) (node (lf 794701) (lf 1035937872303833160) (lf 794701) (lf 794701)) (node (lf 3473729) (lf 936849887495585812) (lf 3473729) (lf 3473729)) (lf 1116976278525280280))) (node (node (node (lf 3288473609) (lf 85769020981276) (lf 3288473609) (lf 3288473609)) (node (lf 1414162721943142426) (lf 9150485880549023481910) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69826572574827) (lf 1117010363788755030) (lf 69826572574827) (lf 69826572574827)) (lf 819738698689216523)) (node (node (lf 1581213) (lf 9150666010240467468316) (lf 1581213) (lf 1581213)) (node (lf 48933166964805) (lf 123151745384506) (lf 48933166964805) (lf 48933166964805)) (node (lf 206716307161176) (lf 1130496974353940492) (lf 206716307161176) (lf 206716307161176)) (lf 963880277192015879)) (node (node (lf 1450151) (lf 963864885371519020) (lf 1450151) (lf 1450151)) (node (lf 1728707) (lf 8855401031261475225664) (lf 1728707) (lf 1728707)) (node (lf 3440925) (lf 16845045834) (lf 3440925) (lf 3440925)) (lf 7896026202248525037592)) (node (node (lf 131954281685164) (lf 98962086920244) (lf 131954281685164) (lf 131954281685164)) (node (lf 17181712592) (lf 1035937873914544200) (lf 17181712592) (lf 17181712592)) (node (lf 3195211) (lf 5906087958) (lf 3195211) (lf 3195211)) (lf 8412724187497681911832))))) (node (node (node (node (node (lf 548869) (lf 1008889887871205400) (lf 548869) (lf 548869)) (node (lf 3557187603) (lf 1080962874132234292) (lf 3557187603) (lf 3557187603)) (node (lf 7181492323) (lf 1117002667207360584) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 12348637210) (lf 3342673) (lf 3342673))) (node (node (lf 3422724115) (lf 864776895462899740) (lf 3422724115) (lf 3422724115)) (node (lf 12685058205) (lf 1026920777310109750) (lf 12685058205) (lf 12685058205)) (node (lf 69826572574767) (lf 1117015860944044122) (lf 69826572574767) (lf 69826572574767)) (lf 1080947480969019403)) (node (node (lf 12953297049) (lf 7084360466799689891884) (lf 12953297049) (lf 12953297049)) (node (lf 48933703852101) (lf 136347495530554) (lf 48933703852101) (lf 48933703852101)) (node (lf 17249018041) (lf 137999849668630) (lf 17249018041) (lf 17249018041)) (lf 123151745384459)) (node (node (lf 1515685) (lf 1035922479141044268) (lf 1515685) (lf 1515685)) (node (lf 14094467220) (lf 1035933474257322048) (lf 14094467220) (lf 14094467220)) (node (lf 3309861) (lf 138004682096728) (lf 3309861) (lf 3309861)) (lf 819738702179123224))) (node (node (node (lf 2483134469) (lf 7379472334386467536924) (lf 2483134469) (lf 2483134469)) (node (lf 103915996995733) (lf 8486511179185817124916) (lf 103915996995733) (lf 103915996995733)) (node (lf 15369543845) (lf 1026943867054456908) (lf 15369543845) (lf 15369543845)) (node (lf 3391845) (lf 101166478983210) (lf 3391845) (lf 3391845))) (node (node (lf 10537312403) (lf 8855337961075482624028) (lf 10537312403) (lf 10537312403)) (node (lf 21475369022) (lf 1080963973643976758) (lf 21475369022) (lf 21475369022)) (node (lf 202317723467824) (lf 136347898544218) (lf 202317723467824) (lf 202317723467824)) (lf 819749693805658123)) (node (node (lf 15235113123) (lf 8412535047308448284716) (lf 15235113123) (lf 15235113123)) (node (lf 14027399305) (lf 1035951066443415610) (lf 14027399305) (lf 14027399305)) (node (lf 17248952545) (lf 138002668584986) (lf 17248952545) (lf 17248952545)) (lf 8456454155)) (node (node (lf 1400994) (lf 94566456573996) (lf 1400994) (lf 1400994)) (node (lf 135254360342726) (lf 9150620994035402981440) (lf 135254360342726) (lf 135254360342726)) (node (lf 3522861) (lf 891813890416492552) (lf 3522861) (lf 3522861)) (lf 864774696439644184))) (node (node (node (lf 188423) (lf 7896017197248293535772) (lf 188423) (lf 188423)) (node (lf 1107986675685277862) (lf 100061598400566) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504023753) (lf 1117024657037197388) (lf 15504023753) (lf 15504023753)) (node (lf 3375473) (lf 1071964475802632260) (lf 3375473) (lf 3375473))) (node (node (lf 10256777044238889312262) (lf 963856089278496796) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 14161600707) (lf 1035927978309894198) (lf 14161600707) (lf 14161600707)) (node (lf 1666396739890462770) (lf 125352782151780) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963869282075574279)) (node (node (lf 125905692565667) (lf 7379562415175108132908) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 8456585274) (lf 5302214727) (lf 5302214727)) (node (lf 3383707) (lf 1130534359494672422) (lf 3383707) (lf 3383707)) (lf 8412417942723020161048)) (node (node (lf 8707709976289488437388) (lf 98961147248692) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376087635) (lf 109959619117128) (lf 6376087635) (lf 6376087635)) (node (lf 3473723) (lf 765688905285681164) (lf 3473723) (lf 3473723)) (lf 900803495471939608))) (node (node (node (lf 81000834017446539126980612) (lf 8855256896282189807644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 136902151184565) (lf 8855301946572114755638) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117024664420122824) (lf 8486529212276024311894) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3539321) (lf 5906186302) (lf 3539321) (lf 3539321))) (node (node (lf 10404224881745549475850) (lf 8486529180390187106332) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 98530627489893313900199942) (lf 109956263641146) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523800631) (lf 1130494775062216712) (lf 8523800631) (lf 8523800631)) (lf 7114014731)) (node (node (lf 10846928735012479320070) (lf 900814491930394668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132506252353737) (lf 1026926274868248640) (lf 132506252353737) (lf 132506252353737)) (node (lf 3277077) (lf 16845832280) (lf 3277077) (lf 3277077)) (lf 7896017195049270280216)) (node (node (lf 62126769446957) (lf 864790092957876276) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825498701915) (lf 8412724213885960978504) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227973) (lf 5905793046) (lf 3227973) (lf 3227973)) (lf 8486466127796380549144)))) (node (node (node (node (lf 548883) (lf 9150611964845915668504) (lf 548883) (lf 548883)) (node (lf 12148170915) (lf 8265105214304626065460) (lf 12148170915) (lf 12148170915)) (node (lf 15504007363) (lf 1035945568885194828) (lf 15504007363) (lf 15504007363)) (node (lf 3178841) (lf 936849888569327652) (lf 3178841) (lf 3178841))) (node (node (lf 5570256915) (lf 8412580074508629049372) (lf 5570256915) (lf 5570256915)) (node (lf 35738356244527) (lf 100064014467126) (lf 35738356244527) (lf 35738356244527)) (node (lf 69826438324303) (lf 1080989262411497562) (lf 69826438324303) (lf 69826438324303)) (lf 85765799510027)) (node (node (lf 123158188490904) (lf 810742496966901804) (lf 123158188490904) (lf 123158188490904)) (node (lf 12101460473106039095364) (lf 1035945568885194810) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2056381) (lf 138001997414422) (lf 2056381) (lf 2056381)) (lf 131948912148491)) (node (node (lf 1515657) (lf 94566456442924) (lf 1515657) (lf 1515657)) (node (lf 52232775720983) (lf 105561572720704) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 6493884492663606050824) (lf 3260711) (lf 3260711)) (lf 864774695634288664))) (node (node (node (lf 4630814725) (lf 8264916049926136627228) (lf 4630814725) (lf 4630814725)) (node (lf 846777897163571348) (lf 8486529193584326639668) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 13208400242012121219142) (lf 1117015860944044108) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539301) (lf 936849889374634032) (lf 3539301) (lf 3539301))) (node (node (lf 99516071190661) (lf 85767947386908) (lf 99516071190661) (lf 99516071190661)) (node (lf 17248559289) (lf 8486511180285328752694) (lf 17248559289) (lf 17248559289)) (node (lf 16175177937) (lf 1026943868799320160) (lf 16175177937) (lf 16175177937)) (lf 94563100622859)) (node (node (lf 55528894275619) (lf 819749698637578284) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385855918090) (lf 123153758814266) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3162371) (lf 1130494776941264932) (lf 3162371) (lf 3162371)) (lf 1080989262411497483)) (node (node (lf 24741897609229) (lf 819754092120686644) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769431) (lf 105561572851776) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309873) (lf 1071957875511640072) (lf 3309873) (lf 3309873)) (lf 8412580072309605793816))) (node (node (node (lf 9739988966106397196292) (lf 8855247889082935050268) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 135252212596902) (lf 100062672142390) (lf 135252212596902) (lf 135252212596902)) (node (lf 2040039) (lf 1026938369496268886) (lf 2040039) (lf 2040039)) (node (lf 3482023) (lf 12348751946) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346069) (lf 1026906483659063324) (lf 48929945346069) (lf 48929945346069)) (node (lf 55530505150531) (lf 1080963974583681078) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056403) (lf 1080990361923174502) (lf 2056403) (lf 2056403)) (lf 1080962874132037643)) (node (node (lf 15369347237) (lf 8486367059599694495788) (lf 15369347237) (lf 15369347237)) (node (lf 7449731143) (lf 7896107289032050409536) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 138000118399018) (lf 3260681) (lf 3260681)) (lf 7379472332187444281368)) (node (node (lf 7449485359) (lf 1026919677798334516) (lf 7449485359) (lf 7449485359)) (node (lf 6107586587) (lf 8486466154184659615816) (lf 6107586587) (lf 6107586587)) (node (lf 3244351) (lf 101164465717260) (lf 3244351) (lf 3244351)) (lf 963853888912982040))) (node (node (node (lf 11544002701) (lf 900805692213379100) (lf 11544002701) (lf 11544002701)) (node (lf 16711688377) (lf 7896107283534492270646) (lf 16711688377) (lf 16711688377)) (node (lf 1630363545428901930) (lf 1035945569153761366) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359103) (lf 107758448476228) (lf 3359103) (lf 3359103))) (node (node (lf 1946378261) (lf 1026906485403975708) (lf 1946378261) (lf 1946378261)) (node (lf 117661167575234) (lf 1035937872303685690) (lf 117661167575234) (lf 117661167575234)) (node (lf 16712130775) (lf 137997836697608) (lf 16712130775) (lf 16712130775)) (lf 1026926274868150283)) (node (node (lf 15503646887) (lf 1026915279751970860) (lf 15503646887) (lf 15503646887)) (node (lf 16107962577) (lf 1116998268757835840) (lf 16107962577) (lf 16107962577)) (node (lf 3277079) (lf 16844931134) (lf 3277079) (lf 3277079)) (lf 8486313005409049673752)) (node (node (lf 11216124826914795126800) (lf 8265042163909842763828) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12913153249393756520526) (lf 1008916276150272072) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3211591) (lf 792726996127137814) (lf 3211591) (lf 3211591)) (lf 963853891597418520)))) (node (node (node (node (lf 1597587) (lf 1035911485635477528) (lf 1597587) (lf 1597587)) (node (lf 819754100241744018) (lf 1008905279020679220) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 55531981545509) (lf 117656200593484) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178845) (lf 882806693175001126) (lf 3178845) (lf 3178845))) (node (node (lf 15944596496403) (lf 864776898818342940) (lf 15944596496403) (lf 15944596496403)) (node (lf 69823216705591) (lf 8486466144289054965814) (lf 69823216705591) (lf 69823216705591)) (node (lf 16108085478) (lf 1080990361923141722) (lf 16108085478) (lf 16108085478)) (lf 1008892084880637959)) (node (node (lf 3422855203) (lf 810742499382820908) (lf 3422855203) (lf 3422855203)) (node (lf 13490512069) (lf 123151745499194) (lf 13490512069) (lf 13490512069)) (node (lf 140754267504828) (lf 138004682096662) (lf 140754267504828) (lf 140754267504828)) (lf 117656200593419)) (node (node (lf 58827831877675) (lf 1026915280154820652) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215151174) (lf 1008911878103760960) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195179) (lf 74770951618568) (lf 3195179) (lf 3195179)) (lf 83568923983896))) (node (node (node (lf 13221568645) (lf 8855211860285916020764) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 1035926878798266420) (lf 1499191) (lf 1499191)) (node (lf 16040911075) (lf 1117018059967332428) (lf 16040911075) (lf 16040911075)) (node (lf 3457383) (lf 12348637246) (lf 3457383) (lf 3457383))) (node (node (lf 12147990677) (lf 85769021128732) (lf 12147990677) (lf 12147990677)) (node (lf 5033730115) (lf 1008906380545622070) (lf 5033730115) (lf 5033730115)) (node (lf 16174948529) (lf 9150666047623862812768) (lf 16174948529) (lf 16174948529)) (lf 1026915279751708683)) (node (node (lf 10773132750418740527108) (lf 963864884029112364) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5167996997) (lf 1117018059967332410) (lf 5167996997) (lf 5167996997)) (node (lf 3260675) (lf 137999715647524) (lf 3260675) (lf 3260675)) (lf 136347898544135)) (node (node (lf 97318390292645) (lf 7896026217641687826484) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882073) (lf 963880277192048712) (lf 66526426882073) (lf 66526426882073)) (node (lf 3473717) (lf 74772696776712) (lf 3473717) (lf 3473717)) (lf 9150449835259330035736))) (node (node (node (lf 109961364447364) (lf 7379517370382741323804) (lf 109961364447364) (lf 109961364447364)) (node (lf 136901614297269) (lf 7379562420672666271798) (lf 136901614297269) (lf 136901614297269)) (node (lf 1974501) (lf 1117010363385856086) (lf 1974501) (lf 1974501)) (node (lf 3424627) (lf 12348801112) (lf 3424627) (lf 3424627))) (node (node (lf 1261056275853262856) (lf 1116978477548650524) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 13490495683) (lf 963875879145439290) (lf 13490495683) (lf 13490495683)) (node (lf 1126035161941164210) (lf 1117019159881777254) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 900819985864507403)) (node (node (lf 99517413499013) (lf 900814488574951468) (lf 99517413499013) (lf 99517413499013)) (node (lf 62127843434569) (lf 8486403099391829803072) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293453) (lf 1130534359763107882) (lf 3293453) (lf 3293453)) (lf 8486276976612030644248)) (node (node (lf 4228243495) (lf 864790089602433076) (lf 4228243495) (lf 4228243495)) (node (lf 794715) (lf 963880279876485192) (lf 794715) (lf 794715)) (node (lf 3375425) (lf 828753600833699860) (lf 3375425) (lf 3375425)) (lf 1035911484024651800))) (node (node (node (lf 1140957193) (lf 1008892084880883740) (lf 1140957193) (lf 1140957193)) (node (lf 1414164371814629418) (lf 8486403093894271664182) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15906676909) (lf 1117010363385987158) (lf 15906676909) (lf 15906676909)) (node (lf 3473791) (lf 108857960104006) (lf 3473791) (lf 3473791))) (node (node (lf 12684861589) (lf 1080949679992946716) (lf 12684861589) (lf 12684861589)) (node (lf 126458200121538) (lf 109959619084346) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577650871) (lf 1130534357481406472) (lf 16577650871) (lf 16577650871)) (lf 1080969471201902603)) (node (node (lf 1368229) (lf 963864884297777196) (lf 1368229) (lf 1368229)) (node (lf 5839151123) (lf 8412679173491640680512) (lf 5839151123) (lf 5839151123)) (node (lf 3195163) (lf 138004682096702) (lf 3195163) (lf 3195163)) (lf 7084369463003828371480)) (node (node (lf 16174686381) (lf 9150485879449511854132) (lf 16174686381) (lf 16174686381)) (node (lf 6510338129) (lf 1026930674659786824) (lf 6510338129) (lf 6510338129)) (node (lf 3457353) (lf 12348751894) (lf 3457353) (lf 3457353)) (lf 1080947480969560088)))) (node (node (node (node (lf 872488965) (lf 9150666008041444212760) (lf 872488965) (lf 872488965)) (node (lf 169328347856916) (lf 1080962874132348980) (lf 169328347856916) (lf 169328347856916)) (node (lf 195719848296484) (lf 7114276940) (lf 195719848296484) (lf 195719848296484)) (node (lf 3277151) (lf 101166210547750) (lf 3277151) (lf 3277151))) (node (node (lf 29138736029701) (lf 8265042150715703230492) (lf 29138736029701) (lf 29138736029701)) (node (lf 11732696719070832541742) (lf 1008906378532306998) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1974385) (lf 136347495776346) (lf 1974385) (lf 1974385)) (lf 1116978477548142599)) (node (node (lf 12013838499) (lf 819749695282135084) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 131948912263226) (lf 13490512009) (lf 13490512009)) (node (lf 1720444884563509310) (lf 138000520839194) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 7114276875)) (node (node (lf 90068884532267569981440010) (lf 1035922479409578028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038389123694614) (lf 9150611986836148224064) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3375405) (lf 828753600028393480) (lf 3375405) (lf 3375405)) (lf 83569997725720))) (node (node (node (lf 11074183301) (lf 810733698726395932) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544503578662) (lf 864791188308705334) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577781959) (lf 1117019159478976588) (lf 16577781959) (lf 16577781959)) (node (lf 3457387) (lf 130854232637502) (lf 3457387) (lf 3457387))) (node (node (lf 47832446984211) (lf 963856088204754972) (lf 47832446984211) (lf 47832446984211)) (node (lf 6644392003) (lf 1026920779055136822) (lf 6644392003) (lf 6644392003)) (node (lf 974899) (lf 9150621013826612281444) (lf 974899) (lf 974899)) (lf 864790088797028363)) (node (node (lf 11611185315) (lf 94565114003500) (lf 11611185315) (lf 11611185315)) (node (lf 5436465227) (lf 1117019159478976570) (lf 5436465227) (lf 5436465227)) (node (lf 3449251) (lf 138001058676774) (lf 3449251) (lf 3449251)) (lf 7379400274593406222360)) (node (node (lf 130304007577741) (lf 8855256909476329340980) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426767385) (lf 1035937872303718472) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522871) (lf 891787499318853640) (lf 3522871) (lf 3522871)) (lf 900803494398197784))) (node (node (node (lf 614411) (lf 8264961085922410414108) (lf 614411) (lf 614411)) (node (lf 16711622839) (lf 8265006136212335362102) (lf 16711622839) (lf 16711622839)) (node (lf 16712081609) (lf 1008923971389489238) (lf 16712081609) (lf 16712081609)) (node (lf 3424633) (lf 107758045659198) (lf 3424633) (lf 3424633))) (node (node (lf 12416393353) (lf 1008892085552283676) (lf 12416393353) (lf 12416393353)) (node (lf 15369543813) (lf 1035933474257109050) (lf 15369543813) (lf 15369543813)) (node (lf 8121147479) (lf 1117024657439916144) (lf 8121147479) (lf 8121147479)) (lf 105557411708939)) (node (node (lf 8412526040113556504708) (lf 8412616112101741101100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62127843418129) (lf 900825487046672448) (lf 62127843418129) (lf 62127843418129)) (node (lf 3244303) (lf 138000521052208) (lf 3244303) (lf 3244303)) (lf 810731499703140376)) (node (node (lf 35737416622125) (lf 8412580087702768582708) (lf 35737416622125) (lf 35737416622125)) (node (lf 794653) (lf 109958277054536) (lf 794653) (lf 794653)) (node (lf 3522881) (lf 101165002588180) (lf 3522881) (lf 3522881)) (lf 83571340050456))) (node (node (node (lf 5435957257) (lf 1080949679992553500) (lf 5435957257) (lf 5435957257)) (node (lf 12953559221) (lf 900819989488533558) (lf 12953559221) (lf 12953559221)) (node (lf 62129856929871) (lf 1026943867054456922) (lf 62129856929871) (lf 62129856929871)) (lf 83566776221707)) (node (node (lf 1843357) (lf 1080949680932519964) (lf 1843357) (lf 1843357)) (node (lf 40136939708425) (lf 125351037075514) (lf 40136939708425) (lf 40136939708425)) (node (lf 25233924214) (lf 137998105034764) (lf 25233924214) (lf 25233924214)) (lf 963880277192015883)) (node (node (lf 12416508041) (lf 9150548925446248644652) (lf 12416508041) (lf 12416508041)) (node (lf 1728659) (lf 9150548936441364922432) (lf 1728659) (lf 1728659)) (node (lf 3178789) (lf 16845094986) (lf 3178789) (lf 3178789)) (lf 819738701105381400)) (node (node (lf 1466419) (lf 1008905279020564532) (lf 1466419) (lf 1466419)) (node (lf 6913040483) (lf 1080973869248757832) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 6308741142) (lf 3244363) (lf 3244363)) (lf 8486511163792654336024))))) (node (node (node (node (node (lf 286727) (lf 8486529178191163850776) (lf 286727) (lf 286727)) (node (lf 3959873587) (lf 1116991671688069172) (lf 3959873587) (lf 3959873587)) (node (lf 7181459523) (lf 117653784674380) (lf 7181459523) (lf 7181459523)) (node (lf 3277139) (lf 5906087962) (lf 3277139) (lf 3277139))) (node (node (lf 5570207763) (lf 7896071240443822080028) (lf 5570207763) (lf 5570207763)) (node (lf 12684992669) (lf 1035927976699068470) (lf 12684992669) (lf 12684992669)) (node (lf 69826438324327) (lf 123153758814298) (lf 69826438324327) (lf 69826438324327)) (lf 83571339624459)) (node (node (lf 15100780697) (lf 7379508371979579588652) (lf 15100780697) (lf 15100780697)) (node (lf 44535120437257) (lf 8456339514) (lf 44535120437257) (lf 44535120437257)) (node (lf 140754200477880) (lf 138000118136854) (lf 140754200477880) (lf 140754200477880)) (lf 125351037075467)) (node (node (lf 1351817) (lf 94565114265644) (lf 1351817) (lf 1351817)) (node (lf 1605780) (lf 105560230543424) (lf 1605780) (lf 1605780)) (node (lf 3162407) (lf 138004682096734) (lf 3162407) (lf 3162407)) (lf 8855256894083166552088))) (node (node (node (lf 4630618117) (lf 774704902915325980) (lf 4630618117) (lf 4630618117)) (node (lf 103916265447573) (lf 8855446060660679245876) (lf 103916265447573) (lf 103916265447573)) (node (lf 1062975421309026468) (lf 1035951066443415628) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424613) (lf 93464394448938) (lf 3424613) (lf 3424613))) (node (node (lf 12147925139) (lf 9150485866255372320796) (lf 12147925139) (lf 12147925139)) (node (lf 175926223028272) (lf 1116992771199811638) (lf 175926223028272) (lf 175926223028272)) (node (lf 16175194321) (lf 1026943867457142880) (lf 16175194321) (lf 16175194321)) (lf 94561892663303)) (node (node (lf 8338730055520019054755) (lf 819749697295401004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829174317131) (lf 123152416636986) (lf 58829174317131) (lf 58829174317131)) (node (lf 17248952513) (lf 16845045786) (lf 17248952513) (lf 17248952513)) (lf 1080987063388209163)) (node (node (lf 1417261) (lf 9150666019036560490540) (lf 1417261) (lf 1417261)) (node (lf 16510542022) (lf 1035933475868033088) (lf 16510542022) (lf 16510542022)) (node (lf 3178801) (lf 936849886690279432) (lf 3178801) (lf 3178801)) (lf 7896071238244798824472))) (node (node (node (lf 319495) (lf 810733700873879580) (lf 319495) (lf 319495)) (node (lf 135252279746738) (lf 1008906378532044854) (lf 135252279746738) (lf 135252279746738)) (node (lf 1892581) (lf 131949851967564) (lf 1892581) (lf 1892581)) (node (lf 3408241) (lf 936857586492899398) (lf 3408241) (lf 3408241))) (node (node (lf 10256777044238822162438) (lf 8855401011470265925660) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15235342531) (lf 1080963973644107830) (lf 15235342531) (lf 15235342531)) (node (lf 2056439) (lf 9150666049822886068324) (lf 2056439) (lf 2056439)) (lf 1008905279020367879)) (node (node (lf 125906229436579) (lf 864785691555921964) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989323) (lf 1117024657037197370) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 1130500274902138922) (lf 3178761) (lf 3178761)) (lf 8486204919017992585240)) (node (node (lf 3288719403) (lf 963869282075623476) (lf 3288719403) (lf 3288719403)) (node (lf 6376087627) (lf 963880277460566088) (lf 6376087627) (lf 6376087627)) (node (lf 3506491) (lf 792710503452557324) (lf 3506491) (lf 3506491)) (lf 8855337958876459368472))) (node (node (node (lf 94568470126724) (lf 9150404801462079504412) (lf 94568470126724) (lf 94568470126724)) (node (lf 12416622745) (lf 9150449851752004452406) (lf 12416622745) (lf 12416622745)) (node (lf 61030076604459) (lf 1026938369899003990) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 114355115524158) (lf 3187075) (lf 3187075))) (node (node (lf 10404368996933625331722) (lf 1026906484061798428) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 98531217785703672605851654) (lf 963880277192015930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798679) (lf 1130500272620437512) (lf 7986798679) (lf 7986798679)) (lf 131948912001035)) (node (node (lf 10847144907794593103878) (lf 963864884029259820) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131956429430984) (lf 1035933474257207360) (lf 131956429430984) (lf 131956429430984)) (node (lf 3162391) (lf 16845832286) (lf 3162391) (lf 3162391)) (lf 810731501850624024)) (node (node (lf 62125695672337) (lf 900818886621462580) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825498701911) (lf 8486511190180933402696) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293509) (lf 765702099425329174) (lf 3293509) (lf 3293509)) (lf 963853890255241240)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904286380720152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148170899) (lf 8412679166894570913844) (lf 12148170899) (lf 12148170899)) (node (lf 15504007331) (lf 117654858416204) (lf 15504007331) (lf 15504007331)) (node (lf 3277145) (lf 101166076330020) (lf 3277145) (lf 3277145))) (node (node (lf 14161191059) (lf 8486367050803601473564) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956091) (lf 963870381855916086) (lf 69823350956091) (lf 69823350956091)) (node (lf 110621361578709332299202606) (lf 1117018059967332442) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 864776894657298443)) (node (node (lf 1335331) (lf 8412526040109193527340) (lf 1335331) (lf 1335331)) (node (lf 12101460469257547055112) (lf 117654858416186) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2105581) (lf 16844931094) (lf 2105581) (lf 2105581)) (lf 136347495530507)) (node (node (lf 828759099600830600) (lf 8412724198492798189612) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48934106488855) (lf 8486511185782886891584) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 828743704423596040) (lf 3309863) (lf 3309863)) (lf 900803493190123544))) (node (node (node (lf 9463472261) (lf 8412490002516081475612) (lf 9463472261) (lf 9463472261)) (node (lf 828761849185206420) (lf 8855464075059188760628) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 13208400242012121219110) (lf 123153758814284) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359079) (lf 101166881636400) (lf 3359079) (lf 3359079))) (node (node (lf 10268876933) (lf 1008892084881031196) (lf 10268876933) (lf 10268876933)) (node (lf 1153027620096901296) (lf 1008906379203444790) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16175177905) (lf 1035951066711900256) (lf 16175177905) (lf 16175177905)) (lf 963864884028997643)) (node (node (lf 55528894341157) (lf 864785690750566444) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 1035953265466703930) (lf 44535388921925) (lf 44535388921925)) (node (lf 3187075) (lf 1130496975964553252) (lf 3187075) (lf 3187075)) (lf 125352782102539)) (node (node (lf 26941055082509) (lf 7084369478396991160372) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348761) (lf 9150666030031676768320) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375413) (lf 882780298319216648) (lf 3375413) (lf 3375413)) (lf 8486367048604578218008))) (node (node (node (lf 79791760533807327459983364) (lf 810733703289798684) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 106115288719541) (lf 1080963973643714614) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892553) (lf 1035945568885227606) (lf 1892553) (lf 1892553)) (node (lf 3539313) (lf 130854232637514) (lf 3539313) (lf 3539313))) (node (node (lf 48929945346057) (lf 1035913683048022044) (lf 48929945346057) (lf 48929945346057)) (node (lf 55530505183301) (lf 1116992771602710582) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056371) (lf 1117019159479009382) (lf 2056371) (lf 2056371)) (lf 98964502642695)) (node (node (lf 12148056197) (lf 864785693569187884) (lf 12148056197) (lf 12148056197)) (node (lf 7449862223) (lf 900825484630753344) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 1130517867088445482) (lf 3293449) (lf 3293449)) (lf 7895981166252251250712)) (node (node (lf 3154468903) (lf 1035926877187293236) (lf 3154468903) (lf 3154468903)) (node (lf 6107521051) (lf 963880278534307912) (lf 6107521051) (lf 6107521051)) (node (lf 3277119) (lf 1071933684510605324) (lf 3277119) (lf 3277119)) (lf 83568924131352))) (node (node (node (lf 94568470126724) (lf 85767007715356) (lf 94568470126724) (lf 94568470126724)) (node (lf 16711622809) (lf 900819987072614454) (lf 16711622809) (lf 16711622809)) (node (lf 1630361895557480490) (lf 8855473100950141190230) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3383707) (lf 108857557336134) (lf 3383707) (lf 3383707))) (node (node (lf 1946378253) (lf 1035913683316555804) (lf 1946378253) (lf 1946378253)) (node (lf 126457260597442) (lf 109958276907066) (lf 126457260597442) (lf 126457260597442)) (node (lf 16712130743) (lf 1130517864806744072) (lf 16712130743) (lf 16712130743)) (lf 1035933474257108999)) (node (node (lf 126456052375714) (lf 1035922479140929580) (lf 126456052375714) (lf 126456052375714)) (node (lf 1728595) (lf 105561572606016) (lf 1728595) (lf 1728595)) (node (lf 3293463) (lf 138002668585022) (lf 3293463) (lf 3293463)) (lf 8855247886883911794712)) (node (node (lf 91882494649641645491191824) (lf 8412616116499787612212) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12913288357932669026382) (lf 8486529204579442917448) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3260743) (lf 12348538902) (lf 3260743) (lf 3260743)) (lf 1008889885857890328)))) (node (node (node (node (lf 1597603) (lf 1080947480969691160) (lf 1597603) (lf 1597603)) (node (lf 1482805) (lf 1026919677798596660) (lf 1482805) (lf 1482805)) (node (lf 195719848542276) (lf 123151745499212) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195229) (lf 891813892429758502) (lf 3195229) (lf 3195229))) (node (node (lf 29138736029715) (lf 900805692481929244) (lf 29138736029715) (lf 29138736029715)) (node (lf 69823216705583) (lf 963870382929657910) (lf 69823216705583) (lf 69823216705583)) (node (lf 1966319) (lf 1117019159478976602) (lf 1966319) (lf 1966319)) (lf 1008892084880637963)) (node (node (lf 2886000675) (lf 819749694074175532) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 125351037190202) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438225983) (lf 137999715434522) (lf 69826438225983) (lf 69826438225983)) (lf 123151745499147)) (node (node (lf 58827831894059) (lf 8855464070661142249516) (lf 58827831894059) (lf 58827831894059)) (node (lf 103367511432038939215151126) (lf 8486529200181396406336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244331) (lf 74772696449032) (lf 3244331) (lf 3244331)) (lf 1008889885857628184))) (node (node (node (lf 10000375941) (lf 9150359765465805717532) (lf 10000375941) (lf 10000375941)) (node (lf 30239992635415) (lf 9150666023434607001652) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577847527) (lf 125352782102604) (lf 16577847527) (lf 16577847527)) (node (lf 3359083) (lf 114361557975102) (lf 3359083) (lf 3359083))) (node (node (lf 12147925125) (lf 1080949679992700956) (lf 12147925125) (lf 12147925125)) (node (lf 5570601027) (lf 8486529194683838267446) (lf 5570601027) (lf 5570601027)) (node (lf 141303419117745) (lf 1080987064327864416) (lf 141303419117745) (lf 141303419117745)) (lf 1080958476085461003)) (node (node (lf 10773348927599370608674) (lf 94564040261676) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 42336231399437) (lf 125352782102586) (lf 42336231399437) (lf 42336231399437)) (node (lf 3293443) (lf 137999715909668) (lf 3293443) (lf 3293443)) (lf 136347898544139)) (node (node (lf 97318390292621) (lf 819754094268170292) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769417) (lf 109957203198024) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522869) (lf 74773099429896) (lf 3522869) (lf 3522869)) (lf 864774699795087384))) (node (node (node (lf 106507) (lf 819740899189112860) (lf 106507) (lf 106507)) (node (lf 12953526455) (lf 864791189114060854) (lf 12953526455) (lf 12953526455)) (node (lf 16711983305) (lf 117656200626262) (lf 16711983305) (lf 16711983305)) (node (lf 3252619) (lf 130854232637528) (lf 3252619) (lf 3252619))) (node (node (lf 1261056275853246472) (lf 85770363420700) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15369543875) (lf 105559156588602) (lf 15369543875) (lf 15369543875)) (node (lf 2023543) (lf 1117024657037197418) (lf 2023543) (lf 2023543)) (lf 1026920777309929479)) (node (node (lf 125906229502117) (lf 7896107278036934131756) (lf 125906229502117) (lf 125906229502117)) (node (lf 53331750395977) (lf 900825485704495168) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326221) (lf 138001058758704) (lf 3326221) (lf 3326221)) (lf 774702705905336344)) (node (node (lf 7449468967) (lf 7896071253637961613364) (lf 7449468967) (lf 7449468967)) (node (lf 745549) (lf 1008916274136957000) (lf 745549) (lf 745549)) (node (lf 3408193) (lf 101165002375188) (lf 3408193) (lf 3408193)) (lf 83569997873176))) (node (node (node (lf 3288473613) (lf 1026906483658801180) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814629402) (lf 900819988146356278) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131957302001836) (lf 117656200757334) (lf 131957302001836) (lf 131957302001836)) (node (lf 3539327) (lf 114355518242896) (lf 3539327) (lf 3539327))) (node (node (lf 12684861581) (lf 1116978477548781596) (lf 12684861581) (lf 12684861581)) (node (lf 1646665) (lf 117653516156986) (lf 1646665) (lf 1646665)) (node (lf 1117028512710705334) (lf 137998104707084) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 105561572507655)) (node (node (lf 12416589991) (lf 8412679162496524402732) (lf 12416589991) (lf 12416589991)) (node (lf 12470404365078690807826) (lf 8486466149786613104704) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3277083) (lf 1130517868967493702) (lf 3277083) (lf 3277083)) (lf 7379517368183718068248)) (node (node (lf 132504104607917) (lf 900818889976905780) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690018385) (lf 1035937872572366920) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490121) (lf 12348801046) (lf 3490121) (lf 3490121)) (lf 1116976278525394968)))) (node (node (node (node (lf 1409359877) (lf 1080947481909264408) (lf 1409359877) (lf 1409359877)) (node (lf 1387137825643986964) (lf 1116991671688183860) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15369789637) (lf 131948912263244) (lf 15369789637) (lf 15369789637)) (node (lf 3318163) (lf 101166210596902) (lf 3318163) (lf 3318163))) (node (node (lf 10182728842672787832836) (lf 8412616103305648078876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581121) (lf 1026920777310224438) (lf 1581121) (lf 1581121)) (node (lf 62129856716849) (lf 8456585306) (lf 62129856716849) (lf 62129856716849)) (lf 1116978477548142603)) (node (node (lf 15235063971) (lf 7896026213243641315372) (lf 15235063971) (lf 15235063971)) (node (lf 14027399365) (lf 136347495645242) (lf 14027399365) (lf 14027399365)) (node (lf 17249018097) (lf 16845832218) (lf 17249018097) (lf 17249018097)) (lf 131948912263175)) (node (node (lf 11544125602) (lf 9150620983040286703660) (lf 11544125602) (lf 11544125602)) (node (lf 135254360342726) (lf 1026926276613275712) (lf 135254360342726) (lf 135254360342726)) (node (lf 3391789) (lf 6494019600652427411464) (lf 3391789) (lf 3391789)) (lf 1116976278525132824))) (node (node (node (lf 13221666949) (lf 7084360458003596869660) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503578646) (lf 900819985864540214) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 131407143297191) (lf 126452293746764) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244399) (lf 891820490707484740) (lf 3244399) (lf 3244399))) (node (node (lf 10256632912558071889926) (lf 8265105201110486532124) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13356277955) (lf 1035927976967716918) (lf 13356277955) (lf 13356277955)) (node (lf 811091) (lf 1035953267077333092) (lf 811091) (lf 811091)) (lf 900818886352863239)) (node (node (lf 12148056227) (lf 1080958476085575724) (lf 12148056227) (lf 12148056227)) (node (lf 5436465223) (lf 126452293746746) (lf 5436465223) (lf 5436465223)) (node (lf 3482023) (lf 137999849865254) (lf 3482023) (lf 3482023)) (lf 702645109854011416)) (node (node (lf 6936768500368374268044) (lf 819754096684089396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12691900407449987498056) (lf 109958276939848) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3359035) (lf 936823495592640520) (lf 3359035) (lf 3359035)) (lf 8265042148516679974936))) (node (node (node (lf 1155085) (lf 8412535038512355262492) (lf 1155085) (lf 1155085)) (node (lf 136901614297241) (lf 8412580088802280210486) (lf 136901614297241) (lf 136901614297241)) (node (lf 2040049) (lf 8855446079352376918102) (lf 2040049) (lf 2040049)) (node (lf 3449251) (lf 936857579513495614) (lf 3449251) (lf 3449251))) (node (node (lf 101165338624136) (lf 8855446047466539712540) (lf 101165338624136) (lf 101165338624136)) (node (lf 1026930679425286276) (lf 105560230330426) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121147447) (lf 137997836271624) (lf 8121147447) (lf 8121147447)) (lf 109955995090955)) (node (node (lf 1368103) (lf 8486403088396713525292) (lf 1368103) (lf 1368103)) (node (lf 62128917192777) (lf 963875879145537600) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260687) (lf 138000521216048) (lf 3260687) (lf 3260687)) (lf 7084360455804573614104)) (node (node (lf 62125695688749) (lf 8486367063997741006900) (lf 62125695688749) (lf 62125695688749)) (node (lf 630813) (lf 1080973869248626760) (lf 630813) (lf 630813)) (node (lf 3547567) (lf 101165002637332) (lf 3547567) (lf 3547567)) (lf 963853889181499416))) (node (node (node (lf 5436219409) (lf 1116978477548388380) (lf 5436219409) (lf 5436219409)) (node (lf 12953559213) (lf 963870381587398710) (lf 12953559213) (lf 12953559213)) (node (lf 69826572574823) (lf 1035951066443415642) (lf 69826572574823) (lf 69826572574823)) (lf 864774695634010123)) (node (node (lf 1581209) (lf 1116978477951549468) (lf 1581209) (lf 1581209)) (node (lf 48933703852103) (lf 126450682921018) (lf 48933703852103) (lf 48933703852103)) (node (lf 206716307161176) (lf 137998105296908) (lf 206716307161176) (lf 206716307161176)) (lf 6040420359)) (node (node (lf 1515687) (lf 963864886713696300) (lf 1515687) (lf 1515687)) (node (lf 14161584277) (lf 963875881829974080) (lf 14161584277) (lf 14161584277)) (node (lf 3195173) (lf 138004682096714) (lf 3195173) (lf 3195173)) (lf 8264961083723387158552)) (node (node (lf 3691421747) (lf 1026919677798481972) (lf 3691421747) (lf 3691421747)) (node (lf 7181475939) (lf 109959619362888) (lf 7181475939) (lf 7181475939)) (node (lf 3178833) (lf 108857557303318) (lf 3178833) (lf 3178833)) (lf 1008889886529028120))))))
set_option maxRecDepth 524288 in
private def p24174 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e40ea8043036e294c67f861f0b1e05a4693c429090e126c6c34cff808615bc05f80cf1b0506de02c81d5008609cc0708d53034a06840db810f034e33fc0b28075003a01847b1858e9a3308e47bb84c7099a34ec693828f1a31349e69c838d1a4d34e626384cd1a7134ee7bb84c7099a34b414780e110d203f455a83e31a730e8c54d4d2d898e13345298d1987d20e8c52141d1899e131c68c824d1a7e350c0e88f7903df3ddc1458293164107466a18f3d1a7e133c263824d1a3201640218f511a8a125c24e81d11a7206840d38d4107a233e40fb8d3b00f6072c0f74cf994b62e3414a8ad683a3350c69f8d1904e607447bc8ad683a334fc0e88f511a8a125c24e8d431e7a03ec67c8d3b055634f267ccd1900b2010c03d81ef034e06ac0d48cf9007234b27a8cd431a7e346428b8f511a7209cc5908f7987a235027a8cd431a7e145c0ec8f3d1a32016402181a1034e35041e88b8d1a7a0aac69d807b1df50136021804c8037006c00e806919f93c1e08781171ea10136010804c887f07440e38d58887710fc24d400b8876126a000c0430002187c2c781650016000c78340018086153c2b780008b5b16b40b44f7795520a3c5224f758a2e0a6a7b9c0730536157c2e7c6410b9d33de0db8cf69ee30d1c6874f0b9ab208e46844f09801e01cc78485308b37187c2cd4d319a623c2c6a34f6f9ede34aa0dac11b03693dbe1398d548bcb195c2f245f38ba617ca0dbc1b7034112a625484969edb156c0394f6b9a8e09cc6ac4f699ec20aa20dac1b5034502fe04480be8333016c0cc4f67851e0a8a7b2c6710b8319ac2e045998c8216627b1c61f0aa906ee0dd80389ec319742ec4f5f8b36003c7aec61f0a6d3b6e25584968b7f3b6c2df465d8cbe19727acc56100e53d5e100821c9ea735840c68cea9ea306946a54eb1853e3d4c7a88b448b27164c75881ea9eab08747a3c0930705345e6908f471a2e14342848f551a323d5c15782571eb13d56690850d0a1204847aa8f5d127a2694147894f04ae0aba7aec50d0a163d727aacd210a1a142c7aa8f5d838205cc68f4f5b9ea62b7a7aacf5512793d660818d031a5208e45648aa307ca2aba792c0471dfa05947928d1a9eaf346469084cf098e340c12682391ea629327aac9a5052a249a7a9cf5305160a545d64f5395920a3c5314ee385463b8c2df4f51852629327a7ceed04353d3627183e70a393d2e100821a9e93136427e4d179a2e069c0d08d1a9a2f345c0c28d1e9a2f345c0d48d1d1e8f062468f4f45840e0a5413b466d8cde19b47794f43840209dc7a0c5bf0cde196427e4f3f9a36119c6914eab9d56338279ec3471a813cee24d844b092d3ce632b858a8a97195c2a54f378cde16fa5d1cba1174611fc5d64f359dda13f2799c38d18a13abe0188eae9ddf3bbc27e45538cd2154a798ce8f0c453c162628f050c453cbe1648380807300e40334f2380b6011c08b8f2303363cb62c48f2b8cd216522d6c5ad0b153ca62ae80729e4f0c8c1c045f18b1e187c2f84f25821e0692791c11702cd001e02d81ab00ee001a790c34f1aa500060268001017d07be0f78072976319a42d445398a7201ca5d1cbb11752121c5d1456b8ad616b632b855c8a73157c75680be83df15840f7852f8a7216b2003c1cd03d63bec2d38007008a14bc68385930336119c6874f1f80b2016c68d4f1d890e244278dc0f31df1159e33385669e3305fc6a44f178c8215da090c12103493c5618982de9e273acc0f54f119df6192c6c34f0f8cce161a786c6690ae93c2e08d81a48bd7199c2f54f098cd2156a2b6c56d0c821632783c0bf009a159c33385469e0b19bc3284f038a72163a780c6710c7319ac31c4eff8b1e01cc29c85609dfb045c0b24efb83d601cc2d386670ab13be601b80668c970d1c6bf453f8a7e192a77bc4d90a8a146a749c2d9070116f626c8e928a87150c2de4ed19da216fa77acedf0a8b15143364ef389b21472765cecb0b7d3bc627f8eef843a3bb632d85b18cd616c229ec65d0a7a176415146098c1215162a2865909fd3bae27382e307293ba6105822c9dcf024c10e425989de148c12c85069dcb136427f4ee38a8a1752770c3791db93b7e272851c9dbb02d41c14edb8a8a17541524ed98baa16e633785b89daf0de476ac0ab070516ce2d982a50a7a1762769c66d1da319bc2d74ecf83fe0872766c0bb047d25b64c783db12d919561ee882e8ae7195426245418a8215ca765c66f0cb13b2629e85bb047d3b1e33786089d8b15ec761c65f0b653b0605d83969d7f07a41544ebd85a6003c2f086670a593aee28c84a11d7319b433786449d6f098475ac27d04553ace2c38eb18cce169a2e5c6670b953abe06c80549d5b19042b6411d823a047c26a46198cce18621d3c4c707462c3a1d0c3a709920e821fcc3f90a293aae67683d119e53aa61d183a109e23a9e1898ea5857e0bba751c32100a93a860ad814700313a7e14385149d3b0a0428a4e9b89fa106474cc65b0c4b19ac3124e9789a6132412d8e9582da0922749c4fd0a363a4632c8e8f8cde19b2746c4dd076a13fa745c5211d13097c2834e8789be13fa742c37b06fa0062741c1e509493a06103828b04e905be090816e9cff39fc1d683b116a139fe5a683b716e539f673e8a6d076e2a4273ec3ad076229c273dc35906be30b273cc2e30619) (q (ReplayFast.packedGroup 6 0x74600081d0846f2144149886a83df145c55441d1831633aa0ddc6410ac906de24f8362836b17ac2a3419d854e17742ef864f1d0505c632785df0bba0aa207dc1ef19f1039603980390ab5031e2d6807280e3073c77e40398cd217ea00dc0730ad60302005c30706c1001e021830105cd0006005807b00fa000468e8d251db6031a000c00b00fa01ec0008039003601c40b880e51ae635f46c38273000d03960b8801b033a2c6c59080e50a2e03ea072c01b033a0004005807b00fa00e40388d1501ca2c241c68d84833b05c4000800b00f601f401c80710036131c26682731a1635d46b6846707463ccc6b841718002002c03d807d007201c400d81211a96341c6a98d550a2e039462b838d1aa1039626384cd074501c624b843b1ab612ac6bb401b801601f401c807b0002048426384cd037606dc0e88273003606d40388d7d0a2e0e8c6bd838d162501c601c8001001601ec03e801b036a04840db81bb04e6074426784c7099a0f442338d83074e033c3ce80ff02022b7c5938eb1075a091c12f8b428037125c21d801b1aed00e60008121098e133417083a9007201c40b8819d04e62c6c584823708ce039211bcd87072634520cec4cd098e0b841d48d731a1635d41c980fb18a105c626684c705c20ea46a58d071aa635541c9851718ad01c601c800b00f6000409081b7037609cc07283d100e2357a072cd7f1afa145c07240718002048400581b7037609cc0e88089007201c478f82b907a2361c233819d02e234da01cc4cd098e0b841d4800b00fa01ec0008121092e00e411b823b053a12ac7b5829b1abd0a766b78d8104e60a6e1c98b088477002c03d84970476006e255801b1abd08ee005807d1b020f446bc42379a8e12ac6a7419d808600840898f5f0339074668983d11a1d06d60da8d86837735cc1e88d6c836f35341e88d5281f7119c6b640e98a2e0a72005c00102f6002a072c4cd098e0b841d48b2116260f441c98d0e818f00040908d171e7e34aa005c00b000205fc6ab400b8002002c000812101f63c7c02180c701ca34ac7b78d151b0e022432580730ab619a42ba80e9036b0f446bf40e58086000409080fb018e06d40db8467037607440728d2283a3145c6be41bb869e35f2072c273164200040908f1f008601cc2ad86690aea343c04483d901c906de78f8d1b1e4201cc6838d530ab6157c33486410aea18746a6851701120f4407383dd07dd06d668b81b51aa6145c64f83d11a9906d61398b450a2e35f41e78b1a818f048478f8d211aea352c6b980c71a1601cc044855b0cd215d42fd8d6d08ce0f4407383df065905a62ac807281f710fc0e58d4a818f0d1c6b6401b87a23572003c4671635000600080431a0634146898059000e3dc400d8d07034a005c0638d1503ae03ec05f807b00ea33dc68440fb898e1334214842b1a1a0e8c17a40c78002340c689801b1a0e34140d08f71000e0164021849b092e10a401c80bf039207d468440bf9dfe059a00dc0011a263dc468280071a06016402181cf0036345424d84970852059c2c7861f0ac201cc01cc07b00fa34242558d10803700046898d031a1e0f442338c9f0a2e342a003c10f022e06946834001899e131c0e88001000e08e412681b5003602fc03a8239036e022411c81d5008600e413980c702d20594214810f0222126c0d28d311a5e355467d8517037603ec53440c78b1e162c30f86570ade1734063829b07ce0fa467c8103153902fe11c81b5011201640ea8043036e02fc08881650b1e162c30f86570ac215bc2e68073018e0fac14d41b79ace357c1558cf9036e28f200dc1d10002001c11c84cf098e09340da81d5008601ec00d82371b0e01640ea823b1aa609cc5298d27149908ee0d081a71df60d246be42378086075411c807b003606d402c8039046e145c1a78f72846f3c447b781a70341006e24d84970852127400d8168836b07546948f250b0e162c33386570b4e173414d85171a56125c24e84a91a3a01ec0f840bf807209cc69880bf055633e453480e107ca214c07e8a5c817f35240da8d32807334b452240079a4207447838d730002010c05f8d61000e00e46ba84a91e1601ec11b40399ac2348402c8f07069e00e40c48f0a8073075c021807b00e615642ae86670cae169c2c581f102ce127423c84291745001e69080591e0e010c07d82ab1e1601ec0e482371aea0d3c77d81a70342352c00381a919fa00e469a42378392126c24b8429093a059c00dceb303e100060008d21000235cc0e880bf003607240e781d719fe3c2a00dcf070112016402182371ade01f41a080730ab2156c2ae86670cd2195c2a385310aea162c0b38429093635d42158d6b1ada0f4407380eb00360ac400282ef05ee014200dc0430036003a11bc0bf047608dc783808900860aec0b3858f0c3e35b41a383d105410aee26384cd0852126c6ba842b1ad60c641d182f28543016402185610a6e15e403980e700f603ac00d82a1001e175c15d82bd0ca719ac32984c4817f3c1c0218d0102ca163c30f856f017e033c6b84d018392073c0eb8d5919ff352c6ba81a103ea125a000c1d10086143426784c70a16075411c824d1eee3ac468c8d2900b233fc6af807b0002032c6808d2714a609cc0708d5310d206940d080f302360712693cd2702d2163c30f856100e6123479d8d8699ff) (ReplayFast.packedGroup 6 0x3d222d4c52d0b5138fe23985149bbf137c6d6cf351d9d089e11385149b57196c2d88ece9b0f131432c4d858aee198a6c1c5b10441360617e8e409aff130c25e83949afb35142804d7b89b21462072c0e5065535e61478ef29aef0ae41954d738b62086a6b8c3fd082d346e68d85009adf36946b6c301060e38fa6b5c4750a2912ce0ff84b29acf345c20b4d638cd62912298c53105a5357e6d58df70196377a6aec2931dbe356e1518d598b1619da6abc54d0bde0c041728005009d35560e480be9aa73b641524d5185660bec1724d4f91820eb446c4d4d8222180e0eb81668a970d842a58602805f00bc02a4d4b8026005c2fece850709179619e832f06560b4c2f285fc81d307640744d49808a3d626a3c61d0a01351632d8625082d350e26d84fa9a830de427a84d49a7f13bc69dc25d0a0d34e61ff84169a6f0b3c20b4d35841e029c1184d3188f210142344d2f85260a92037c03b00dd34b67228dad05fa392a695cd9d1c2a0bf470b4d298b2a1922335c66b0c59349e0a481be9a4b05241194d2186b2128268fc4c90a0d3476747851a9a37196c2d88f569a330dbc7974d178aca16d229dc1ff01360872247c349091e14ec7ac4d15852a16f2689c65b0b623d2a688c19508d513ae2758ecc9a1f0ffc0ca832908dd10d621a84d49a1b14fc2504d0b8aea1712684c3ff0831341626f8d049a0f3b2433945438a8608fa682c23f09fe150e2a186649a0715cc33943a385b217da092c3790745048e091812509a9340602d81c71eb133fe0ea8f2899fb044409a4cfb89c2146a67cc03300a919b6336865899ef107467ace9909f933ce1ff841a99e3183c2354cef894633b629f866099d718747434ce987fa101455c4ce786f20e92672c2bf070100ae015809e8037011400d4ce38356045c0cc4ce180820062150c1c703d60a840cc4cdf838e044c0d4819a9927082c142822c84ab13bc12a850697633b0c2ec4ba3852a3bd2522c3fd083128f6217886b8abe188a3cec1490455098e058826304591c6e23d851a8e13147c28a466f8b26191a335c58504350f4e1f483d28ccf199c3844279851e09e2334c05700b61852333c3d70e35197e0ab82308caf13d41d4465186f20e12326c2d9070d192e29483fa8c87149428a464183fe0a4c11f463d86f20e0a31bc27d0a2918d6105822e8c6709f411645618ac21672317c5c31d863d5a236c47b08d918a627a83a28c0314c430046278cb613fa310c40b0812006230fc05d00b611b230ecf610549185e05a82308c2b07940d8461382a208aa0cfc20104f5046e08d819e8c23017402d86048c1f197431d460b83e60aba303c65d09fd18161ff846e8bf700ec03442c7858e0b1426a45f9850a08aa2fbc379070106f60de806a8beb082c11544b7896e12c428a45f186d20dac25883f88b03044c0cd8581027117a615982e48bc7080413a40638676018a259c21b0b62175c15144ad896612b428a45df802e0b7a2eec1bb092d174e15f82f48a97152c02845d1898a16ba0e1c2b7082d06fe0e18513037d17362ff836080cf03dc03345c9857e0b7a15ec05b0352044c15e45bb8b160a92160c2c3058213522dbc5b90b5d16062c08596865b165c79c8070806f00dc196424b89ea0912121c2430996092a173c5f105cd0a662e7829882fb011c0be42bd838e0af205fc047017d031e02380c68b5b137c7a1400b80fa002a003c33f000d16960e78f2280a3010c028404f8086013a0b2c04702c9019602b80648337016c0cd40e780b2039a173c04905cd0b9602482e48183011406040c3808a030a062c04501890cae02e832a80c7015c03145738cbe15ca2d1c65f0c65167e32f860a8b33197c2dd45958cbe189a2c9c66b0b3d10fe32b843e8b03195c2c041698cce05a21f5c66707d5163e33385f88b17177c2ee45878bbe17222c2c5df0b6d15fe2ef85a48af3188430945778c4217da2bac64d0c7915be32686348ad719342fa45658c9a18a2262c66f0989158633786368abf19bc317455d8ba618422adc5d30c0915662e985e88a77187c32145378c3e16121bbc64106ed14d6320861c8a67190430744ab8cd212aa21dc669087514c633485e28a5b19a42bf44c58ca213121f0c61507c112ae30b83e086ef181c1bb400f8a76003a254c537001d125e29a800e887f14cc007443b8a62003a1f5c52d001d01c60238070879f3ac47ad43a789da141a000c00119e10d8e0008cee868f0004675432d81e601a215ec59303350aee0d985b5056319342d142ab806e01a2153c27f03810a865d88594853b00bc034429b8b3215da139c61f0ba109361f3897483a311fc649417d9dfa0654789406180ae01dc0d7802500c105e60078f5d0b1d05de0008ce882e700040e8817319c205f468f417383a2000412681d1030205e4139817703a20484000829b053a05cc674429d8002339c286850b19c6070414e429b80023aaa0bcc1d102423c620bbc1d102f200040bb8ce8849b33ac0be8d6083a3074468f8001031a33820f7c0351d4507460e880011ea50746000829b03a200040f78cf3031a359a0f7c4cf098e0f4412680fa83a314240e8850d055e3cec0c6825703dd0a760d4893682cf011c0b3429b99da06346b140738abe01ca11dc02f00d507460e884cf098e0934254818b03df00046728cdf19ea3aac679823903dd))) (q (ReplayFast.packedGroup 6 0x2a741498c86a0c704bc831507587b625a2839c3e507ce314a126c3e504993b4e7b18ed31f710aee09782baa0e30f941f387de9ef73dec837c3ff08d53e2e0978f8b036505c60b884a4833b07940ce506da0c20a8a835cd29094941a65d8821ca0cf0f6c5dd506585820b7a831c1ff1ac5413e26e904ea0c314fc2ed501d88f640827c7d01d1f1d01ae03580f9807603e282fc47b1f2d41762708bcca0b7079425150598abe191282bc47b09ca14622cbc113087e165c0cc406b80d603e282ac47b0941414e0f2853c99e333c427e42bb8576086a6c3c4db080a361c6a1505183fe137c11e504f880a11e47e6504d89b2137c26d8ac48817102c0a08426a0970eb44f45049880a11e4235504789be13744da5045816a0e1a821d0430ed20ed4506504387760eb43b249fda08627f22a2c47b0a89410e1ed83d513f541061dd83ad076e1eea81fd03f076a0ef45e4503f8f7e0ec43f0503d8816049a81dc4df09ba296281cc3db07aa2a0281bc1e5054540d61eb8c82a0671fbc1eb87d0a0630f6c624502f87b63112816c47b1af53bfe77f8ee4a0570f6c6034ee786de130c773502988e21c22813cd5b0a35343633083591a1940961b78380a0470fa46bd502199de3d2280fc47f094140767a486591d1e0f1c7e8501b8352128a80cc3e90a313b9e7738384a02f02ac326496b93020f5c4b55015953a0f5c5414f8b9f161682809cc4307be23e2808c2e31db13aee1af84e108fe0f9c75d500f825e136474dcf491ae73a6c32d84c11ae519ae25e866a990332041ed83d51839320664083d71851402e05583869fa73f4c805500d87b62efa7e9c3dd1fa5402e61483df11b940261d683b7179d3e961f28fa4a00f0f6c1ea8c18a00b026c7c84c2da00a0f5c1ea8c2ca00b32141ed8c209957323c1ea8caa942b0fa41f28c6093fb27f41eb8a14a0073fdc1ea900187b6308a7ffc1ff1de13ff65558ffb87aa2a7a7fcc3db15193fde61783d7190d2d8e7fb8b6307ae2e027fbc3d507b62d827facc2507ae31f27f9ce8507013fc61f48c589fdf0b2467a4fed9d3213ea7dbc03f05bd3e3e7c78fb69fd7024c7674fe9840a08727f3c4f109a93f9604983849fc73f8c45c83db11c13f8e1ef83dd18593f861498f9d07e60a946ac8ede9fbb3f741ed83dd11613f7e7ef8b6307be222a7efc3db07ba22127eecc2507be23627edcfdb185e0f7c4714fdb87b60f7445d4fd9995a0f6c61b4fd79fae27f41ef88489faf0f6c1ee8842909727fc1ef884a9e03121c7db8f0119f514f629e84fc89670a4c2594cf599ea34e27eac1ff15053f4e1ea88d09fa3121c27085188c4f07fc32986269f9b0b8c1d88fcd09fd3f3e2af86589f9b19842b7842c8ba313a42e84fcb87fa136c74d4fc983fe13a42624fc7880a121c7c24fc583f20aba7e1cd1704413f066ad8f969f7f04bc7a7cf4f1d0d3ebe7d789e49e3b3c7448a4fbd89b613f27ddc12f1f7307fc10d4fb7880a121c2344fb59a2e087a7d9c1f503813ec60ed81c09f5f121c4ef4f9185263e427ccc4870a350d961b28f988b7716ec33b4fad829a07027a7c1ff1e9d3eae280865b0b623d5c10e81ff14993ea6070889e9b07360c27f4fa7876e0eec3e04fa587ce3132303c4d90c0d3e8e12b82429f430edc1d88c5c9f3f0a2c6754f9d852633aa7cdc5210a293da67b484fe9f3314941fd4f9789ca0a4c28d4f25880a136c7924f95851e3d2476585e29ddb3d5c7768f489e87136c7a18d309f273e347bccf790ce517460ff85d11d9d3e462d98ece9f1f1364356863a9f1b138423f85189f173b0c1104bf988f6121c5fc4f8988f6121c5194d839b06196a7c3c3e918b53bde2438ef69da3067c7688f4a8cdb19b427f4f8585c610b25fec28f166915b62b68bfc9f073a3c7bb4f8188f63bda7bfc585043936ae6d58e869efb16147674f7b8aea19d428d415982b2109a7bcc65d1e913dde23f8cfa9ee7136474d4ec59d8a08827b8c60f08d93dbe23d8d149ecb3d9428d4f6b9466121c51c454b80fa152a5d1c4e517453b662708ed89aaf01f46ab45e5856a179267fc04719fd019601280649e17011c7854cfd804233f2031c07900c50f4e1b883d284c709f41314f6385263b7a691c05900ba348a7afc521074d3d761ea83db0e011586238849d0ac21c1a7adc6e31eb3016402d819e8e1b04bc0d946ad8cba13f22b0c70d00ae016c356812f0e1606cc2b086108e1b11cc3864f539a3e0e027a8c59508313d0e30784fe99db129467685009e7f134c1244f3d89ce13742718cd49e7715b45fd847917fd15b623f847b17ed03162b680c49c7f04440ea8164881f103c00c454589b2151221cc43905dd35461438a3d8a4a38fa300c3fd148a11fc51e45ed8a5a1622298c3050676009c19f82b30c02354429885ec8c030c1419d802700f20ebc169860106c13cce01a832300a9351626d83fd1a8a13f2792cd8709f9180e21586028a8b151428c4f238b120592790c58902cd3c7e78181669a0306642cd8d009e33024c1c34f1387260302788c3c901cd18260f282a8872b137430483949e17016c08b843a9e0f13441c24eff99da1282032c1af00c93bf633085009deb04440b24edb832a3a0276cc47f0859361623f829319f50c366c2830c9d930c047284eb38616391a758c12f04423aae68b841c9d4713d40924e458cda) (q (ReplayFast.packedGroup 6 0x3c861c783c0803b00740274d2d840e09da210c4211a590a8608981a905413a6e0e78e9a842b005c00a821505813c6e42d83d710ad3c4670b82391c653c2e454889d07ca226a774c045008e090274dcf0b1e4135ee017818e854f11cc1534d73816208ca335cd73097619aa6b9cd7309f934b6020815c9a53024c31e4607875a181a681c3bb19d5324e05a8c9291c3136c243851891bb340c28e43ed87da039c786861a911711fc68a484986b20b3c416c4a11a52105a238cb23052a2aaa0efc88b03be11c4470845f11be143c289882d03e6127422c8476905b09b415744719092236c0ef847111be237441688ae91b33a2c810482d9e92196c33086390a7e34c4198901e88e311cc238882d11b223742438d2d0cb63d22424c44b109134b631c912920dd212646f844d11c2136422388d91e92196c33086390a7e2374457869588f633d4850832f094119261a09084848b057c12244998ade19d2201c359203d0c3618684fa85c309f488f41df91160b8432d86610c4a14fc0ef844d04da148c46d845911b2117c46f847f148a128c0ed82af04fe44aa0efc87503be236447084030b7a115424c88de8807077c46c845511be100c24cc47f088e236a201c88b03be2364170865b0b620a5442e840310923d2c22a88df0402238477682970cb23a3c330853f0d2e1a546bd849909423bec81044998b821284810834103ce06a47b6827b1e1a020c788440384fa054488f41df9116238426c82e10cb23a3c330853f0cb6189434b86950932237c324882d1d362124130827d1a5a12846bd84a30682077c0f38f6d0aa621d468a885d223e3ba40948f1b0832291467b840311b602fc031816d1b9534b624c88df08f62372324c88b0932237c170866104fe07cc46e847b1e0d1266170865b0c4a1184225889d11b60ff469b88ae85c3448446f8f4911c21134136845908c6236c46c889d07fa11fc89181db0316128c32386490c4a168c20b8ed905920b8424c8d2ca2473d24470844d11b6116446c83fd0a4609b4892912b2246106413e862d10ea21242c28f4aa25720b4097884904fa0aba890c45f224144a60ca8874a24f3ddc7988a44a24b07cc13f8f4911c2448e1368523055d44867a488e09dd3093c774511f849e17d277dc07f06823bea783c3ff0aca15d478384188b6f13942db41b780fe06da88ec38d21e1446e1a282b905c9446670e82391c710a3614682a29a0f138c6838f4ca22f3564838416382c610ba88ac20104ed444e10084c4a22316c41008ee70989443e103828b04793c1e837812903220702745c1db055d38fe23a8f07084d048e09181a482f304440bc8e3e8c0313843004d57867e355a054c2850151019603b80648a7313bc745448f80ba123a0cbc0450a7105f60cb817c85cf10ac1738602a21b0c1c011804e806300c402a479d85061e72885c61d09f94426100910781363bc2882c86322070f7c5445069a0d241c26eecddd1b52032c6fa510187ca3b7a87fc28f204d3bce1e48ef2a1fb080414790ee812313242658090a1cb0a3c4e150e389a20e02870c28f0ee5321616e90e4942b28548708c84a193438c5d94f3d9e7a432287dc3291e0143e60d482a2a1ef0b5c6a550f5a1ea2c541eb8afaa1eb0f541ed8af8a1e706a42f1509f9c4a38bc0d58dcc922f0a4c147891680c7009c0314c7598aa427c63a50f181020302877c5b3043543a687489aa8c83139432050e396920a2c5675071851e0a922dbcfb90b6e19022a1c4d90a863b926f1d0711bc5434686890e2a1db0a3c51f50eb85162d12820c2bf21cd40fe820903ea1d3336c0ca8b48a1cf08341078018a1cb0a1416b90e4842708441098018a1cb02d486f50e395c20a5453350e187ce315286fcd350462083400c4faf94c6121c53049e19f5e278286ec0b50465436e1b883e91dd543667428019014a0e0a054c0a90465435e1478293148541c68388dfaa1ab0d6473c47a185161e82838c0cb1b691f8683887ef07d21f82869c7f907c61fb2868c293051e2942867c5990ce543366898f48a1970a3c7bb50c989b631c27bccf791af5431e63c83b1180543165ae83b116fd430e7f78386a18319c43128d38a17f42fc4ab83bd0e9d42fe1d883b50e9942f626983809d573aac10d50bb87ae2f0a85ccb4d14aa02ec3d150b794c61ec405d8b78a16b25541eb8958a1672efc1eb8bdca16327ac1eb89e6a15f0ffc69b50ad988e42ae1eb8ca2a153136426f8acc9d3704bc74d4a1b943a0f5c5024a0394060f5c50d50a794420f5c50450a58a4234fa3edc7f707ae1f6a851c2bf05e142861ff8468a13f0ca46094ec187d23b0284ec52908ee18da84dc0bb1be9426683f822aa12f0a4c151509588f633bc7724ec186e23b027c2c2c91a8928de23c8f84934f269c0978a36a127079481350919ab2146a847c7fb076a3162846c3ad07761f8a845c3db13fd41d61ea90748cd719ac20c440f89e21354206c40d081d42261da8804944b351451250879ef240b2336c4d90cd93a6674c8418a10b072c03f8efaa107149c7e246079e9a181c339508185920e1a15dc1ff057541fe09f814f003141f62c985d69dfb0f5c61a4e998aca3bf2680c1c71a01189e26f86269a3b13ec74c8d088c8b34743224fc1852611ec7e0453580e614d41f6507b87ae30226adc1e51ab541e61f48c08a0ef) (ReplayFast.packedGroup 6 0xa2c4344adb84ba0e9a090c17b024206fa525ca4b15b5434614791149e9b0a547a64f75852a3b7a79ec4df09b22a6a760c4dd09b2315a6e2ca15194935de1af916e815f028c057801899c713846e247758392338a301c1d522b116ae13f913a836f0d0c0db4591868a35da210c33f21a10a9e14187748153099c054411f823e108200ec075003907de0fb82a6893f033488e406189f20182215c379225d08ee26e8fcc83db138c760406189b23cf2012cbc717c60f9c5eb400784de3d7a002c007000a3732003c1110c063c3c2a3802522b636a4030818b1c5d001608886031e7216ac0eb812902be0014717818f00fe127c0f6823a800b10ac6a68f0f0a8e001c002915b1ee9001e2158d4d0b2217cc0038f75831636a20ecc1d91ee935be6b78e46a36f14841fd4f15857e3c528dac0b10c79463e8388f61231d46ce2398e9ea3630a2c8d55179817645e28d7c0af05b60e128d6c5210a0d46ae10384eaa3530b541c04cef99de13f27d1c16d1f45469e23f84e10c89426e1da909aa33f0de48cf8380a34b0ff469b518da31a3a327d6c47504fe07cc7d651a386d60fea68bc4db1a2e35126b1c35f1cf1345e1648fbd0cb6444432c4419825e358a10fc4191a2e087a8d0d1a119a6121c66b51a188f611fc667512399aa337423c8cda80c316242a9912300c137162028487085d20b629486368c8b191425041ab88fe20b202fc05f035637128cfcea907f5467612c8944843f080410f4fc39f8629128cdc52323353a6e08b8e9aa33709f413291998456465e2658506844f132426682270a0d3e0e7c18622873f0de431e8381007e0b7c15f839ea32b0a544a05193840e194a782c12f0c4a16c478284188087011402180d4a3233b948c6d18d0cc9463e1dd8ee4a31b162c838518b9a263b928c4ced504de347a860c28f1e993aae6028bed075a2f526f6c7bd07ae1ee26f3c2011d55017e02f81ab1bce06bc6f642c7858e0bb282bd0c120ad461e23d906ea30b0a2c14a8b5c849705ac1255183832a41228c0c26722ff02c48a6c38309a60dec1be914c9a1711ac6858274a2fb18840ab9160a1bf0a0c0ab90dea2f70b1c1785175a1ae29628b9ca1519713a5e1ac8cec9afb0d640b84253851644fa056c20b04a602b4117462989ba136c26f84d918ae2aa464c8d7d0ff23a5c3144d7da2ea13648b98c9109ba315c25d8dd71af945e628080d30a82198a8bbc44b193145d626c84db19320ef42278be2a2e7136426d84471931197e141865ea0db41b42515171850605242fa516f86b2305a8b6c8cb07be305a00ac015002602e28b5c50f0a260aba8b4cdf31bb6032c6d3516787c631e26eecc4f07ce31fa6e8cc8320e6328a6c9c3d507b2077a6c7cddd1b1e37440688d929b1f033c0668d8e848f1324269824688670b8c219482d87fa20b28b2c1ff220d458e23c84a0a2c311d4213515f85ae0e0230bc2850c2d457611f838d1dbd0a6e8958f4503360a6c0734543852a081c05d83b50a851e860ca912a8eeb055405b823082d30d040b444378eea1e8414982950f19008e0118307086d07b60d381eca2b70c0421b454f8a6e153a8acc23902c93ca61a181d91e51352e15f8d4aa1a30be42f4455d8ae215741e050c9893e07b218cc31905d933861608ce0886f01f40284435886e10d26f4c3d918312ff623981f5228506b67de8fcf03592cfe5fe8b9c95bb2b7459f828b15892b6e55e8b9f05162cda525ca4b14be0a5456d4a4b85260a3c524491995ba0a4c1478a4a922f245c48c892f052a254a48bc917125a0a2c4a147a18eea1e843db47758eea1e2a6e3d0d12191370e52e829515b106b61fe8430835706ac0d681a91b8d06ae6e181ab1bd10bd617a85d322af0b141c051558fe20f5c3e941978102065a2c1c1bb0b05438600682e48eeb43843ba51539372248c0978aaa948f0a3c1498a46a1db0a4c8764b1396262a6c1458b7ea2a329fc1ef8858a29f2fb41ed8bc4a0bb138c82e514da0fe08ba8a5ca6b07be21527f3c3791fcd45262c58f66a28f07947714ecb9d0e3b2c740512189a60e0a834c07f05413d8e8908f629baf0b242fb4d9f832a3b8a6cdc1951e6e3a026c6c0cb1bad362e10090689b13362c6cd8d89035236326cdc1ab035a366a6ccc5270c6d182e13f860a9b17362c6cc81af1b3d02a60a480a88e1311cc3844f7f9a7233d431684bd1efd3fb626e8b159fda34e243ac875162a0f74439487587b20f5443a514591ae0f74643415988ea0b740ac5143850605240e05141851e424684890708133081404c821c8187020406141198222046410d4f3589be3cd47dc4f058982086a0dac1b52235238e782841683bf077c471510d80fa443289fc4df2215434e2388cac8fc31f84869880499e3101423c8cf0a27b0984841513b84da182a7d8c28b1d020a8c0c88fb0a2730ffc27e865b0cb244de67a906b859244422efc12f0cd5004600885de809b01ec0264fe59fca087a20ed06b083944d6101821c838f01ec0e38113004206a40f585a90269195e1bc8656a2670f5c455513189b233d2897c63d225b00fc1c0512b852a081c13a512988f611aa892c2a120dd448e1ef80648beb09442fa4ba789923cfa56ecba715ba0a545304ee39d020a2c77144c389860e62890cd591a5d0b9e1a682e6a23f0084027482b87ae20aa842c0890181)))) (q (q (ReplayFast.packedGroup 6 0x16b6084829a83ef06440fb429ba1da0a6c2d68a6d0b6e1d345a88607169a3b5c3d183bb17460f945a7474da3221d3476b8e450f7700941f283e917911d363ba863d012602d43a68d8b0ec11d368c78d8b13d916de14d8a6d022e43b42d68525020e16dc3d18543233e2d322dbc5250f8246448fb82711ac246cc8cf9211178e1d343dd812f0b6e0e347694bc7840e150c4ab812f21dd1f063e08543233e2f2a536c11721da0a6c2d68ad114da2ba43038ae71dae340c3c74a6d95a21494083878f1f3a0ed48cf8ae68b5b2bd45ae85ad17da3e7c452c3bb1d563b5c3e545ad95ea041c3e58f9f076a2f54770863d13ee024c8ac43f38b6217047dd8f4b2256256c094819108e60a1c7d9429ba1da045c53e8a73147e295414d8a71231e181c3bb8ed714d90a6e8768525020e47dc1388d611aa2467c68941cf8176341a08bc11717c242ec08bc1cf07e62b9414d914b11520a54913865b0b8234b44528295244e196c2e08d2d0b62081c08b83d901da08744f5429b97ea29cc4f782951f5216b20e7c0eb07e6073c5e38ce51e16419c9058117852a081c26f92271a2a196c32c84850b823a3c2dc912b1e8a08fc11e8089022e0a6a833cbc507ae2f8a785c109240933960849066978f04247b441cf81d60fcc87691f9244e196c32c85c11d1e16e45e3918509be081c6968275047e08f40e78089022e48bc14d913f16b10a6e7228d2d09be1c6c1e489eb201e0a6a5e3d0ed147e44fc56843f3a45a47dc9108ce507e60a5445443f391523c2c1f98529040e137c7a48e450cb619642e08e8f0b720fec696915d1d520f245e34f0b89be13ec336865b0b8234b41e491cb113522a645483d917c5339691691f721da48c21f9ce4507e633947855231a27e485a452c8a501c22f7a917d13f16b948b68fb914aa45706548c3522195ca28fc26f922115d548a613088dea44302d48f4838702524882828c5a520a145260f291489f533ea45ec522789fa3d2426f8a7ca387079484b518594fa29ec7b08a54a1db43b452a90ed230a2b42876d1c3051643b453e522587be2ed244bd1cb112d345e1fe8d16a44706548374e8d876a2b9a689c9b1123628fc746812f1a25362602f80cf1b11486690c88a4a4430b2467b4e8d94f61ddc7468a6ca43f3a141c1521d97e63e9c5f2489791360f5c44b439786e20f241cb521b832a18120aac89d07b6225a0a1c283070a47841be837b02aa050c00c4ae590da0f7c572521987be2f02453cbc307be229a90bc883242b0f7c5a551ff87060e1c1bd91fea427475469c521193ea1d841da89e8a41f2f0c1eb8be0a41b2ef41eb8bdaa4172f7c1eb8bc0a4130b24903cee70c4d47ce1da8bb4977747cc5dd520594e20f6c5354f699ed22ba2901cf191ead48065a583db16a147fe07c82dea097412c4f651fd97860f6c5f551fb93da0f6c4f3496392c627d28fccaeb17e62d4c1298a7292c704bc4b151f7816a473c1c15067a0ce2f92318c6390c6147d614582a480cf00ec03351f387ae2f628e5c3df07b22eda830c64720b51f26304906120b51dd63e491ca865b0cb43ba4d0d9a1a13ea51bc405146d0ace15982d2a3e3055c0e251ef9f9247b6049836f070547ae890822ca3c3478411851e3816a478a8f4c0b52242185a8f3d1210461479623c905aa3c7185c8f0c4d307093a7e23a8e9ea1f30a2c87c8e80a2f30ed48bc4cef89b633ba8e9cf471d9d33be23c8cee9bfb474c6fe51df8592402a8eec28708ea3e6a88cd1191be9476e1c78e1c90d70ff4171841710d63b626fdd1d31bf503e601f80f884c702c489082629ed30f6c57240d79ed201ec06b51d9840e08044dc4e8989de3a228ebc47d06aa12828eac47908d311a42504dc980ae01746e44f3d89ba3cf28e9d1d307260e3473051d39cc60e3c734446b89fa196c31c8cef035211aa8e8c4db08f23ef46788fcb19de1984150853f00fe12826c6c6250c7234e419a8d3099e3136c67841df87b60f7c0ef4d25877a0ec43f44cc9995231a41f38cc88b0300a42c04aad822e073c0cd4a919b1a368246fc2831a49180e46f88b707ba30aa062c239018a180a440c38d2109214e5388aad05c62a420a5c14b10a622027f8cff119593a461f283e317a911a619784689a873a1c7488f968c1f350c3079048913f2eec1ef889e857b01dc15e51a1871e446a3e4c389207e2fac1d787c8800b395c7078e511c92001470e5123a342448a8e7c4d306f60df483f8616a39b16ec7bb51cba07e1fac5e983b918c147261c5838d1bf145be1eb88d4a2b70a1c8ad916f024a3f8a8e3c25d10b5117622e8451238904962768124a38b13b41cf51c1889a3f8a8dec28b0b7e44728b7c28722de46e61ee91bca2df47048b782011a52456c1438eef0c520f648dc4ce587b22f5a32bc3790c7a195c67280aea38743b457a51c1a2b60a1c1418fd6a37f0a3c7b051bd87aa0f6c45651bb87b622ca8dcc3d7115d45be143915b10e9456626f915890cf219c1ec8aa6a2b714448cf5159840e3bba6e9cd91019e374a7b0c2a51ec23d2289dc3d71175445659083d911012c6643c83d91631221688a888907ae221288ac3d907be2d8211bcaa907b221a20a5c853046d04f609e814b0031214e88a8895052a214a897c3d917193aa61bc8ea9070106b626d81ac91bf0f6c1ef88dea23b0a2c6965115851e) (q (ReplayFast.packedGroup 6 0x2b7c84b893c85a313ec32c8ec70cb617047cf8f4516f242dc1cb8b8681df3cf423882d101de2b2455e8b15059e2a32077c0ef0212404a077c26104fa13ec32d85c10b2603bc68e81291d6e06c6267909c81df14a44cd8b37040e065413d8109055e23b40ed80ef03610b4679e84fb0cca162c87982d1125a182453442d189f619942c586590b72196c31c89531ffa2c5468e83ff0c220b4430487b70dee2b8c1ba8b7e88e30ec41de87ed0f261dec3a787e30fce081c14a819508f60ffc68542a1889e181c81f82a112720a7c92c8383016a11c249ccf3d09f619942c586591d1e079c49c8aaf0f0a298c8c78a4c927324e45c88b791e9a2b7a49ccf9f1fc2425c49c42a1854249641c180b51fb50a8679e84fb21e60a845648ffd975a19942c586590b72425c4a942a19a3a04a48f4907e83cf3b9432d863909b23e0423d90951496245c83781e71a3a07940ca82a09047293492f89268c0f13c41bc863d08560e0405383a502e6103e820840e88e33f4c43a84711fb63b94303865b104618e491544719ffa137c743865923863a3c23888ec90673f6c42e8fdf1a8620ca1bac20723260dd4927507f9fbe21d47cf885c92472ba483f82329047208c1ee8922a4bf298c875c1e51ecd254e4a989430eb646c44bf509783ca0a8c84b90eaa4bb0a3c7c0460789be13ec330853f0cb618e468e83ff1f0211ec84a9129052a181a92dc47b0c8e3a2c25144c38176130c27547bd94961ef292cc26104fa134c1be925786f642628e1c8751ede3f4a419d25707be218c4198891238623e292bcb69188625c48e18a88a4ab22c469c9253a4a223441eb88b4a4a30f641ef8c1ca19f0b6c16a8ae9243d423e867871aa11b401c7fa48a5914a1fea656c097249d329e846908e88e30f746538cad08e21c6a591c87707ba2c8a921d2431181203e40487ad20be203a927c5b9017613ac120811103aa059c2c4843b080e0dcc2624d4388f6350a926ca0313be417c51a523186e6194a0adc0b523c60e140ad9230a4971ecc84d8b7aa493121c6a14f6b9ed6280a923c54318a5491643288f5106a224c76d887c916322c46f4c3df1bd1490e1ef8c0a915f0f544575185a30a27fa920c0931b5548fe6f780cf1b413e967428fa4a46f48dc86c45fd9d0a3e9405c801905aa17f27d2cfa5070548de16a8ff29f4b46a40574e8d9f4a3a3256ecadd0b0a199427f8b0b89be136c55b4add9e963ee4524491992322b72521cb0b126a3eec52149c79406275c4e3890b1db626d27c3c4db246d37766ee83e51f0d43ce8798abca47b0b6c16a90e6a47702ac06f499392e60f6c4c94b51965a0f6c58342e989e20ba467347dd8fba30548d88b0690bb2d4442e523995a61e845b4485d90ae0f6c42e523789ba137c54a508987ae0f6c63f4747a1121d1a91ac86107be2a1a919c45502a948c60a38e84a45f44ac8014ea1816a43dc8f4838306fa3a827ffc4df1e8e3ffa916c4f902a9489e91388b707ae234a913c3df07b2307a910c3df1f3a311a599cb6b07be224a4cbccc11576265c59990ef1735481654583df10c947e616b820d15d147c642183d7108d472e1ef83d915012d461ee83df15050bae5a882eb074946ee54283d7153d462e52f8aab157a1e048c78a48a29f453c3a2518587ae285a8aecfa91645456626f9165229f0f7c3e9513d90be0f7c542512d8526425c6ac871aa203292c71c50f3973e33144cd8b3721df065476550bb85ae4362627cc0d07ae313a845cc0d07be230a844c3df0fa940360a885f4a013054c0a080189c8b3a147224ff188ea47c2755c3d907be306a46dceab11b53fae77286650b16196c2e0828f231643cc7b34c3191ca0f7c6184fbf87ae32627d9c3bb075a1f927ccce8f1f313ea61ed8afc9da705ac86c48db9da6236a785c3db18193b4e1ef8c269d570f748dd4e8d9fe231f273ed00917d128ae50483db14550ea626983a895d302dc5744e45815e0e0a689d12d0705341e30e8ee49a070e0c1c080151f6d2f961de8bd4917f22fc1ec8c4a97c32f8463183bb0fd92f861d6908897bb422c5114bc787d235e25d8c3d90fe92d4621582df0bed2ba60538018916323341eb88b094e32234536c3d91705258e7a58bb11ecd25661eb8c36914f02cc86c48a587b61f4a3e0c3db18151ef65cc871b173d02b60a780ac8f1f2efc1ef88a28eef40345f4474d9a321312303d06909410e7e278839e8b6f3fac31e429b82aa229c0aa829b23f90fce09486168537042408bc15523fa0554453829b02aa27d408b8525180a2d6c5798a7b040e2fcc14a810704e235848d9896321dd0a6e0aa91f7114d05568e5815483ef3a343c74155822e07dc14d83f30b6e21b40aa852702161cf42a1919f113116de0fb88a88b5b09f489e43f383ee452a14dc1f7115243b47b0921683ef0a6c14081170b5a07dc1f986070b6e1d3405591fe8e9b0eec1ea87bc8b6f2ba45f285b713da345c2258be68b6f02d4131863d0b6d181e5388e7d07763b5c3bb43f3914a2fb20fbd14f1dca196474792051ed20a5430383f322021d3414a8ee50cb617044f5918b1f7e178c09481f712b11d3614a8ee50cb23a3c880865b09b22f741ff874d23250fce77284d90cb62fa41ff91930e9a0fcc4f6474d86de02d41c282c91629181e14a8ee50cb23a3c5f2910117b116de3df85431791) (ReplayFast.packedGroup 6 0x351c8849107013635fc24480e90916034c06b82731a91203e27d865b0b62203c42688e70a762ec2473c8931f3a23f2426c9e31f3a28e2407c14d09f6196474786610ade1d5c333924d1e9e36ac845861f0e8d1d5e2028cf108f233bc0c8842f03b606fc0af8d7a8cd33e1c27d86610ade280c3348a7710c62afc5638785152e0b8c8838ac909823b62334cdab012619a43628e3f05921d5c407881702ce23d2407c6610ad643543c747578fae059c45a441f8dae002427c814d050613dc37982d705ba107c86f90e706fe08ac26a818d00011bce1418d3522fa02dc8f046f191ce202429d8a028daf13e400484648d8b23bc04d8810882b3d3c1648415240d19a6462809b0fcd17b68ab82f08b572e641298b308a5b46945b444e7a34a1f5a0adcc8502b512f629185aa82f301646e44047808e05e20b3c4df22c905561d88fec817f139c51b4009889e0022050c5010cb216e42ef86f3129d02163a58edb0eb90026225844709f20a6c05f8155010a02840048abb152613745428d0d08f62af2004c0bf09f20a6c0aa80850142140432c842909be3d3c0b380090dda1eb430f8b74801310a400486650b161964747865b0b2614b42f684bd0c3f00a42dc81ff1dd232b22f6c6690e5914b63048c6880131d4c004897682cf3d3c26f84f90536028428081a702ce1eb40048b7482cf069c7a784f90536028428084df0cb23a3c0b38009097b203c4054009805219642dc81ff1dd2196c31c80970176493c12080090c3e35341aac5ed0271059e6348d4318d50286280865b0b62189432c83ff1a72342485787930592086477384c509ba29fa042c15509f20a6c05f85010cca162c33185410cc214fc32d85b11b56346c89a821d098212f40428abb14be1e048eb80d70142182449240a18dae140432d8639034e2af484a8d0122510216280865b1a3636ac31290af1481012604986591d8e196c31c862501d60ffc69c8d090c220b2c164802d070a0dbc2628115010a02842b183eb008a01241cc86c482ab13e414d80bf02aa03bc30341558a02196c31280bf215e03bc1d480bf888e13e414d80ef14061404332858b0cb216e4330853f0cb616c4214884d02aa2e64633872b1572202466084dd03fe3d3c05d8ebf013a13ac12082910232059c05f858906aa14b4741813882ab03bc0aa84f90536213450185010cb216e432d86250852177c3358133025a086416586f111da1bce3ab892712f646c449e46f18a0219642dc903b216e1ec453186f30de2341412080970952075478f48ed812621f614391fe85970b2c200841690f70f5c64f484f87ae1fca426ca030a02196c2d886251b56087455c84c11a6e2a220aac44f02a920d61ac8e828fbb26ec85789b28f27140432d85b10c4a0ffc9048d38854320fc4268d43109d083e8408d3882ab112c3c9820f0f26111c27c81170fba292c1508f8102a9083e077820f1069215e04d88c5112246c443d420f8a021964763820e8f2703bc22384f9022e1e4c50148359f56280a411c2c90ded1f761ff85010cb618942d890af1a720b2477386272396215a3c9d04709f6196c312884b08e342bc2384607946226ec5178d4313b9083e107809b07b21fca238c843081f0f644fd43a9940a27544d98d4314110e5e1de860682430ef41d887e681df03bc09082d184ce0a0c0a48d72841f23e43a48863118a07b446841278fae0f7c3a4412181de049c227806983e648a41308149072e02dc3ee80690241049e07781270f3a237c05b82d1041e132c26784d30702103c1d442d181de45c479e812711be02dc0a48397088e113c27c844b05361e4c3ee81db05a234941de83b108e21dec3d3912d0fcd1f760a48055031d1e4e077812711be052401b8120824f111c227839f024d1bde6408d3921190a9e92888b4824f03bc0a4817f088e112c8b8844f09f20a6c79e84fd0cb618948f487930dee0e0415392551162134474282cf024e0ef41d887cc824f049c0c89227046e3cf427e86590b72196c31c862524aa22c41678823230e1f745b742d19e7a13ec11b86650b160aa41758b33212a0b4456f48239e7a310c58082d115111e4e164839f1e7a13f432d862524a91bde2698223070903be22380ee8cdb433c1c0463396d20f7c448447188e222a2303c3b10f4d11c61de83b10fd908de89e82370c0e0f7c2388a568c0f21644318857059e3fb2238c3df0ef229fc8c68a4082970bac48b814b07be48e2175d12f112906c6278837905d20baa077c44b2302079c07741559a8e2e6a077c6070cda03bc854815509f6196c2e084710362024c05a86f707be2c0c9028bb107b2491c8bc8c78836309840d8863288e3496423883dd1dba1bde43e88f510ca20d43d088fc82ab13e4692844f02a919b607790a909f213f432d86250c0e113c14d8d25132e19b405a91cf070a0b2469c86f7158d19b685484fd0cb61704922866d14ca293c8c88acc8def33641688b408cdb48845994471932232cc5588cb70f422ca21cbc28521b903be0f380ee86eb0f6489d42a19a8e2e7a0f3c20b09e6094474a40efa302181c2278429054213e414d8f3d08e213ec32d85c101de079c13e82610a5204241ba8543072e44122a1c87b07be2c021cbc2951e8a19b41e487f30a8631421bace8b2129079e79e84fb0cca162c0f388231e7a13ec332858b05a2))) (q (ReplayFast.packedGroup 6 0x19642dc86610ade13e4143804d02b62d5c5aa8b4d21721e8c20291f704e2274c0ff8fc904820dcc0b0837108e607d422a80fb16a60b9c7834371a45a2d640a6875682b7013402180091f0e13ec32c84f906e248cc32c85b90cc215bc7c384f9245a05340ad8271083e1d5c3e38bd113e602ec3208c02883f199c4f887c3083e2f321b8c5b9179e1f1405d91f714060c463208bfe809b010c0048f8709f6196c3128659009a06648fb831108aa0dc420284c305c63f3407d84870f6d130e5ba90af16bd0dc67c384fb0cb20d26333834913bd0c4627c80091f0e13ec021804d033247dc13886610ade18640ff84c31e4a0c4405f837117110c461888b7a898700247c384fb0cc215bc021804d033247dc30c86590cce0d263d780d316ed06667c384fb0cb23b1c85b8b7917420b8c1cc8371170d013602180091f0e13ec32c865b0c4a01348fb819908aa0d2420284e707de0b8c11d84870ee203ee76385b901760e64261837101f5139e32d85b1073619621f7ca0f215e27e21a4c455069211547c3866709f6071420f8f9d14690716508879318c906660048f8709f6196c330856f0cb2010c02691f70b620714202819909ce0e6e8f78ece8333071427c8009008601348fb82711f0e10140d384fb0cb23b1c2dc86610ade187c17180bb23620e64218839b06e2058429684050476122c24484870cc215ac32d863907b60fbc30d8f2b033211bc19883351cf11b166a582f08c3f0c447ce8c788623101427d86610a7e15bc23c91630eae10b46868129029a0be467b8c0a838b002402681c51026350c40a41c5838a002433384f91f0e13ec021804d23ee09c420f8a330622280220fc65b0b6219647dc861f1d9d0c467c384fb0cb6189485782870cc214fc6a18359094a076c65f814d08ea02f20e2c009009a31bc6a18c708377201c63291b1165d0136021828700123e1c27d865b0b6213e4026847303ea47dc1388a031f7204a405ec1c1038a05bc6bd404d808603ac0048f8709f619642dc8e8f0cc214fc2b5865b0b6213e420f827114063ee476780290cd21b1417186d7017602f404f87d7102e06ec1ac854d094a013418846d78cb23b1c32d85b107323b9c8518df08d8b31cc6c28c768cd331b440880bb0c82334220fc6590b7219842b58009239e02d40a4838502b60b2420f8d451866319c86a8cc0883f31b420f88108c33275c4ef80bf13c5139e3b780bf0ec90f1648580bf12250d263b68793100d034e7a7861f1b55010e004804301a60d247c384fb0cc215bc88183df14d629fc54380bf08aa48121a4c0d300122164430886310aa101411d848710d1034e1a4804301a600247c384fb078a139c90a80091f0e115427d86610ade0f7c5998b67017e2d7a273c6610a7e0f7c22a84e70c3225548f28bc08c330f7c330856f1f3e139c296cb03017e2bda1e2c34901a600247c384fb0cb617041e28883104a3b6c43643498c320d242968b568c330d2445144e78cca162c61d860912dd0f161a480091f0e139c4478887080a0f12273c0d300860d240048f8709f6186422a84fb09ce198230cc65b0b8220c476d8878869300247c384fb0cb23b1c2dc848f06922de43d890b705c6130c1cd8399097e3f3428b8bac869300247c384fb0cb20d24296c0091f0e13ec332858b07be47d4580448f98da20445d0841fa3622ce21a4cec70b7222443a488ef118a0b8c261829311f1010e021810c846f22bc4564043808608da148ca5f215e295a11bc237245903968d28a888087034c004841f245a010c1a48a6d1f0e13ec32d8625215e1e9427d865b0c4a34e416490af07fe2b4c8c9836f070a024c8bc8b5e808748b402182531f3a2cda021cf8709f6196c33185410cca162c1a483df0c72189468482cb07b23e7c3c886111a8e0aa4021829101ca245a0d4cd4705523e74021829103c606a4302848f20dd0f167e6848711290d267c384fb0cb60d2491684fb0cb618941e28745215e1cfa1e2c4fb0cb23b1c2dc865b0c4a0f148d286c4878b10141f888ab05c602ec11d839b0732121c24483c507de18641f043498c4a228447290af116503960f181a90c0a41bc1a480e489cf139c29f856f08f202fc82d882889cf13ec32d85c12489107e0048f8709f6196c312841f16ae2e842968b98883f3e1c27d865b0c4a107c7c384fb0cb23b1c27c825305362ce45988b0f1a8a0b8c05d917905920e64049836f0709107e40887c509ce202206acccd03ca2672069c0d308aa0352139d0250c4d035613980091f0e13ec32d862509f20a6c06a841f0cd21f741ef86d70ee61e0468b87828daf3e1c8848a408cd320ec430885f1a2e214220fca0310c61e148848a4c81ab13e4069829b04e609c40048f8709f619642dc841f0cd203540948d1d15ba273450789dd23621daa06ac0d502ce1e4c3cc8f9f0f59035627d83df03ea198c2a086610ade1b5c20286f102be063c025802f037e06444ea8ecb0eba351c11c80d48de310c417189f88daf277c12989ce8cd319a43c986c58e8a230444691b110ed19a6422883f0e7246c441e441f89f619642dc865b0b62189450186f11b561b1442b84e684e7034c08680d788e60a0c0b9864281a713e420f82710dae05340048f8709f6198c2a086591d8e19842b78669101e48d4202875714f229944de886515321e1c36c82e31f9a) (q (ReplayFast.packedGroup 6 0x47944b34043880a0284678847919de458c089846b00fe07ac2d481368013010c22d8049012a00245649191149900260048049008b472c78d4009a3ee13e41388049008600247c384fb0cb637d4230804509f6198429f865b0c722adc5428abb011711e469883310941011602282f70c72189468483ff1a72184401682c907020dbc3298e4d022a022c15a83eb0bc20cd416940958092010c0048f8714c2298c67484fb0cb6189452f8d390cc214fc31c8a6114ae47542308a648093010c22d8048809b272c1ed89c48093012402180091f0e13ec330853f0cb618e431284f923ee09c46fa8461009a42dc92580cb21361ebc3d680950f49032e5bb8b7516be02562029212809b13e48fb82711f0e13ec32c85b90cb616c4312804d1bea025484d80cb05920c5469c8e49100e1dac1c884051f91032e1c380931d9e39343b183290ecd025604a82c9064634e46d487e3141e032c7674095870e024c7678e4d13f20ca4505404d94063b3c04983870cd20b241918d451b1e2022024c04308b6010c0048f870092013404a80d514e213ec32d86251a720b242028381070e0dbc049919323a203b48bc83d90f5103b6230889281ab221c1ef8b5e812b02540048043009201347c3815b01aa13ec330853f02ce0f7c3e980bb22f203b46f24167905e479423088e882c7058c1ef83d90f9d058e3a183d70e7d058642283d91415056e07283df07b2301a072d1331179025607284f900120124026809504e23e1c27d865b0b6203ec84d874522b21daa07dca0f118214ec3f140e589f20024024804d012a09c47c384fb0cb616c43128d39082a039484d80e98e720f7c3b140e580123e1c27d865b0c4a34e416484050086198429f863908c209cc50991d513f102560a48283012a03548a791e7012645e206acf8709f6196c3128d39059210141c0838706de024c8c9917901a71e541ec873a812b3e1c27d80950cb50286202848b02c5025620286251f0e490c69c82c907020dbc8c9808596120f64438404d8b5601241fe80091f0e13ec32d8d4505920e041b791930a8501260048f8709f619642dc848f009a012427d865b0c4a18e433185410cca162c0428c3109f6196c3128d3905920e1c04991790e8d02164bc8b770fca31946848609035101367c384fb0cb213e4138804d01aa1e4c84d876c809b230c50881670fc901260048f8709f6196c31286590b72123c33382830292422c024888f0f5e1bbc5cb8d091a7200b48bc8093012a08c40fe924e809300247c384fb0cb619642dc848f211606ec0a482830c4a3e1c1ff8d3905924784049838106de464c8bc879a8087010c0048f8709f6198429f856f09f201240268a5514ea29dc9168ea104e2021448d91e508aa29e2042c14d08aa1d5c53c404d809200247c384fb0cc215bc07d8085009a034c0508a59017e115453240a18012012407d8085009a034c22a8049010a013420280091f0e13ec330856f09f214fc02180fb04e2034c050816105c610c411d848b02b6196c2d8811902ca16342e78f03091202fc49486d901d203920b0c91f23ca115454c415b936a02fc22a89bc81433e1c0a684550eae2a6405082e301d3428c72440e584760b8c27d86591d8e196c2d88ee722223bac1cc8d4901d2078c29e40d389f209c47c384fb0cb61894069815b01ca0a420adc2c9214634e40ad8a9281cb101432c8ec70cc215bc32d85b11dce194c889820301ca0b8c11d8eeb0862122c0b2858d0b9e03a46a340e58c4a2a4c8578a7e81a718943ee404d810a012402180091f0e13ec330853f0ad6298c54b804d01a6249c0728455158d039682d847f1591034e050845505922b1c86a8a88809b3e1c02684fa810b01240048f8709f6196c3128085157e3e1c27d86610a7e11545608a871a4211ec56240a188ea05348b08e3f081610244534085957e2adc8578a86809b196c31280e51571012602180091f0e13ec32d8639009a01248fb808513a62d5c4a28b550f262d4c22a8b5923062b42042c0090086013402491f71f0e13ec04280a1245a115420286610a7e196c2d886590736241c8f289f281433e1c27d86590b722f3c3e28a0301760c42042c41f17ed0126026804300123e1c27d8659009206648fb8349010a06642028f871f9a27842028f8709f619647e4836f1ffd021632d86390b8225240b08b7515aa11548c18b7a8093012422a80fb0142034c202804d00123e1c27d86590cb616c4042823b073619842b780bf1ed502162028f8709f6198432d85b10cb20e6c29f856f142647941e2404981f602840698405009a010c0048f8709f619642dc865b0b620904024839b0ed646c44e6404989f6196c2e08793009245e404242418cb617042d8816112ee283c76d8a42838b0f5c62641618f26271a07dd1f70085034e050804d008600247c391f701f6115433384fb0cc214fc32c8161038a034c40987551d060d643ea41c58cc214fc51989111d060d6450041618cc214fc4bc8c6f1d060d6460640fb89f619642dc865b0b82071406a8793010a46c44e740d58cce201c0698a2c8143013402180091f0e13ec27c91f704e2280c6d580a10126035407d84550cb216e44048c6723622cc207dc6610a7e119487b82f101f6056e1718e4881f725ec6398835181d035665d845501aa333474b8c38809b010c0048f8709f6) (ReplayFast.packedGroup 6 0x2404383b5077a026405084df09fa19942c580bd01ca255a074d2251131039622a860917a102f60048087076a026405084df09fa19942c5865b0b6219340498ecf08a602f407480e507be182460840e992ea0f6441440bda3ee0902050c09900120ef41da808709be02841d1894516ba13f432d85c10f422b42050c4df169a19340498b7109fa196c2d88ecf13ae47dc1ec88868133137c27e865b0c4a07148fb81bb001207148fb83b502b5021e0438283033202640ab80ec8133026405083df0fa6026426f80bd040e0f643ca40a18132066426f8745017a081c39d409981d200241de808709be028412984fd0cb23a3c07d809901de035c5788af51b0a2bb207dc4df014213f4332858b0cb6189407d83df1a5e05842fb82c91a7230da0b0c0fb0142002412983b507b22c2207dc4df014213f432d86250012094c1da8199037621c2050c009077a021c0cc80a10132485a050c4df033200241da80a109fa196c31283df01f617dc1648d3916c903ee00483b509be2dd405e820715a9028644380a1111903a600483bb077a0ed4043819901d202645dc83df113903a626f88bf01423f7204cc15705b21bca043c199001203ec074400f89be13f432d85b11d9e3cd401486590b7207fc774863907fe184467a812d010e194c04c83df07b20adc24b800f06ee15641d882d281d303a426f84fd0cb618940ff8eef012618f41c382c91a72453c326816107be080e3e683b10f7105863a083b10e7903ee00483bd076a066426f84f909fa196c2d880fb02c20e8c44b416188b6484429d889881f7137c27e865b0b62189407d85f70c7a0b240498d391d9e212a07dc4df09fa196c2d880fb19ea0b241c380931d9e05820ccd1f70332080c1734087805213f432d863907fe184467a812d0ca6021c15b85dd00550b9e26f84fd0cca162c32d85c10b62189417382eb8ece0f5c3b142e7850e3ee4767812901260e1c1648d3922aa11d47d882738f220f5c3ca420380120ef40cc81c5040643b489f420385b219341c080b309a23fcc0a29160838b00241de83b509be13f432d85b10c4a13e4101829b06ca071431e85f705d2024c1648ecf1a7228c47c48d15139907160e2824193f20f5c50541c589be07fc05e81c51815080e1dd84df09fa196c2d8862504060de431e838101260b247678d391445080e1dd83b509be13f432d85b10c4a410c62c8ecf0126083a0ccc00903321e3427c827109be080c12087b31ede1eda120cd51086e3582101c7ab076e0eb43d187a7074617dc7f787ac833300241de84df0332115427e84df0cb23a3c22d8b5921da1c6c5ae4199833200241de84df09f20a6c101836509fa02f432c8e8f048106660ff819884831ef45cd420380120eec1da84df13b62b648ec8b7302cf18f4087c0931ddd02f627e865b07fe33d468c865281433fbc2fb4095816602943104043888e053423a845b01790026021800914c60f3c6a34009808601140048ee10086028408784f904e200240b385010cc2111c29f84931cae080c04a83d7154a11e455042039f5e29a20f5d0392029043e00480430a02196c31285f708aa0b242258d39156e2af47c78a9e8143002402180a10a02196c312915b034e13e413885f708560b2469c8167029a11d4223845b05ae383c05e8493031605ec72b90d91b5238740eb810f00420d5477a41678a02196c31285f7059234e488040a1a2b613e4138847302ce112c27c84550a02196c312915b014204a4684918a819711ec84a8f81205a192425040438086080c0f580cb09be13ec332858b04823e7430489a484833e7466c40cb81960524077800922b607ac021820309be13ec332858b0cb23a3c32d85c10bee0b2413984751f620902139c4df09f619942c582910cb23a3c6a28272852334bc6684273998232ec6c28cc484832d145a08d851671080e0048203046314948cf420380863f4c0048ee1019507ae02186330196010c0778ba11d4241140a5cf851731032e26f804309f6196c2d880090b6e280a021c0cb09be07ac27d86610a7e010c07782030296489c6a183750481052e0f580cb09be13ec32d85c104062ccc175814b1f01032e06580430012456c0a8820301db1bcc16e82d71a6a439c84c81890bf63fc2021c2030196002402181eb088e137c27d86591d1e196c2d880ed1a8618f40498ecf214d03b62d8823101da0f7c76788b701361f62101c0cb1d42080a120c98d23ca3262101c20303d6032c0048447092613e413884df09f61964747865b0b6218f472b80931d9e08c423c924c84633dac7cb8a388407032c750804383d6032c00484f904e2137c27d86610a7e15bc32d85b10826137c31e85f7012610942238ecf1c1e278c02189de83eb124c72b41eb88aa032a0ccc2071381028613884610141032e06580091d0e196c3128199037717dc1648d39116106a67ed924911b50666770800881db23f492488f0819703b4004819909be13ec32d85c10b62032c2db890f1db627320ccc4df09f6196c2d880cb0b6e2772076c00901da032c27c8271073e13e4232915b08e602840948f3513fe0f6c51181679aca190a065c4df019613ea076c00908c203b208acf2f1a7103b626f84fb0cb616c4312863d0bee024c1648ecf1a72181a065c65b0c4a375c69c40a183ea11cc05e4095951624748f28a868093))))) (q (q (q (ReplayFast.packedGroup 6 0x3b246d443e18a9e33f21e7ce3b1bee08e470f43c58fce1fcc1f4881a875313e40778464858f10f416340258f7600947488bec86eb3cec1ba43998eb20ecc4be439199f2015405b823286ef11ec32243319ade0cc46c08da686ab0d541dc83ab0fd50d5640183b318c10b461688da705fe3692168c3031d65099613182650a460b44283434986920d52116cae9045902f605e8753100e1e64318918286eb2fe4601437386ae31121b8c3671ca10d5662f8cb707d237421a4d07322ce3742198cd6d05f2368a0fad12303e90b4626382d0865342f475a431187b23272173c56d17fd0b4613285230a0e13248cd83810c6e10940348476854318841098d4083a73f3c27e41a9912e03940e981c5052206a47e383d911750a4660383d9115508de042911515ca3f1c58c4231a112306c1ea8c2683a70f5c1ef88d7117a3f1c46741c59d5622ca0ccc199037708dc1ee83d9182d06a66118bb71f8e306a0b1c405090e3f441c5842c82af0ef41d887e2827304e41ef882a8273209c1ec896881f703ec1ef816281f72be41ec886e81cb137431483d9226502f640580bf100d02a626e907b0c5102661f0858f0655003e09481b28013003c0048099020e011204fc1290cd5026600781ea80530a547bb400f801e494c04c8c81001f003c00491b5001e027c01480a90179027e0078231013d02f600780290c7a024c07d40a989be13f432c8e8f0cb616c431e80931d9e489c82f90a6813f003c00491b509be13f432d85b10052003c1bc91d31fad00a60048ed7001f00a4004800f0152041c04f80b10c9a225c1d8815a8153027c014800f001202c47508138813f00a400784df0012027c05890c30521027e26f80b102ae430c0e240878c22428430281d30b2d00a600780bd001200a426f80b1070e0b2467a829101ca041c7cf808707be0f6457c408782c621bc87788268053002426f84fd001e00a475080b101ca19942c584551066180a014c0bd001e00240588029010e0b4459190ef0caa263a043c4df09fa196c1ff8b1505920e1443a836f232500a626f80bd001e00a40dd80090152003a014cb15010e3472007c029013e003c00481a9020e09020d4c1a92096405c7eb41a9876e0ec45064029801e027c01484df09fa196c2d88ecf012607fc1c1836f1e4a193444b83b1088e422a09cc1990c9a04e20ccc3df07ae0f6c465413982720edc1d88c0882732ed41d68bb8805302f4004810709be13f432d85b11d9e3cd401481ff0cb216e42e08ed506de43d47928653223a3a04887840701063a6a04fc009013e04e408381990351090612091f083530a841ef83a883331154007413993fa027e007841309be02f427e86650b1600240648139020e1154913809f07be0f648fa8af8813f350c04f88bb02c70f5c4394139817a04e40b186031a863f6a0b1c139017a003c22081a88273003c05e80090192104c07590f5013f3cd426f84fd0cb616c4767802903fe19642dc85c121de0a2c88e8ecb047e022408981390b06027a007c00902c6066408388b10012058c0cc810709be13f432d86250cb203240078161040e0b9a120c3df081d0666064824102af137c0ab416382c606640048291820e22c20b1c00902c6137c05e84fd0cb616c41ff8b1505220b241c380ab244e350c853419983324232173c83d07b227220b1c00902c60b9c45884df09fa196c31280c9001e118485883b107dd0b9e45884df09fa196c312879308c211c485842919d9e47b43134241838a003c7eb41c59a9e0f7c61283ad1815058e26f816283774574877896c83331e4c4fe41638012041c0abc4fd0cb61894411900a817b066405e414b88f6348205ec0bd0296116c0b1844709be13f432d8661242e15bc30c80d503fe0ec40dd83df02ae2d9c1b78d868377224c05f888e83334604004416388aa052a0abc5b10706055c04983df1d9e20fa0abc38301263b3c4ea414b82ae02f400480b1070e137c0a54157817a055a0b0c3ff0e9a105a0abc4df01f6024c1c3814b859233d453840fb89be13f432d85b11d9e20fc1ec89d881cb055c379865f21ee0b7487340bd96c602660838008810f04a416491e28013002404380990f0a0ed41de8a9714ee17dc17483a305922afc6a28ab88133021c04c884f0fad026604c8009077a021c26f80bd09fa19942c580e51a5e2ffa072c5f70592137c27e86650b160ba41d182911a8a34bc66240bd810e2d5c17485f717420e8c0a540a1812636b204cc009076a021c26f8b7909fa19942c58d2f18ed021e04c80870ef20f5c3be4099813200241de8087017a02841d1914a817b026400483bd010e02842fb82c9017a29cc8988a7c817b17dc16482e9209a33d489e40a1876a454204cc009010e0ed41de91f7014202641d1863d136229f40498eed147d028600491f7010e028431e80930bee0b2405e89bb157a3bb452440bd99ea3dfc26c89be81430ed404cca7f07ae2a3a043c09902c6028404c808709be002475080bd09fa196c33085b10a7e0394076863d01261154767876f0e961d8c41a876081db37b41d887cd07ae1f7a072cea10c9a024c76782ea817b3a8426f875f03fe02f43d18167072d02f6087864c814302640b18099001247dc8aa800f05d5026626f8009077a0264050825309fa196c2d880bd0c7a0e8c0498ecf112e0e8c8fb89c2817b) (q (ReplayFast.packedGroup 6 0x3ddc33b858b054607940284193888e005a0a4c0091756299c111847b09ca3d9209ac009158614b44cf82931ab50236004852d1ab234bc5614051933e11fc09a40218c8a0d645b6401784c202f413482270012448c6e3801719ae334c5658cdd168e101478084e119f619c48c983cb1941005e13080bd04d200246e382272246124c00b82f7042e02340d381491c2201440108bb280a3089c1308009017a09a48918dc70926005c04681491c22069c17b8217032600860c4817f031a38c47118db903d200841f08050832709a4130821717562e945ce84e11ef606240c68e31038e36e2046c009011904d609a87c9125504d614991cc811b0bdc10b808d026a47dc47d413587b23282046cdc7026a2d2466a8737199626ac39a8bb3159e0ff40f2819d09d23b8c15181930bae18942e09193148a35c469682b702620ce40468ebc826b371c141822f05160b1c270847f1eee0ff489386710ce619d432286250b4614fc6b8842f085a416c016833902220acc09a85370bcd0b1e561899f040e07947b38d5d0bae170413b83c9192d0a2e59e894108fe3ddc75c905a845f14f459a822f13310a0e5d28b9d14ce2544570847f1eee449c10386710cea170429f901b04e908be8a48676844f113c00b422380122eac53389510f422b820d2c00913562d2466e8bb3159e43a48a341a190fe0f7c582406f85aa2ba200bc0bd04d2119405e818d23ee005a02fcefd191d005e05e8185031209841348267002e045c31e91e7070e0a0c164801100de00240d183110a9e017c69c8623008a03ec6cd8138802f02f41348261022e0e7c0048dc7034a005c00882ed0341069613080bd04d2099c0c28223031200246e3834706220e7c08b82c703420b241bf8227086a0aac11781a51a4d08be0d184671b120e62113c819103a2034410878906ea415a112cb5107b62dbc1458a8c841b126c25c40bda2fe453405e8461017a117c1068511017a08bc113845506ae0894286803f233e13dc8324227841a089c13080bd08c202dc0048dc700aa133c3ed43c58bee08b201ac03500a908be22580bd845e098405e846309150d5e130820d050a043211bc0091356002466d8b4917663b6c567422f889e02f206fc0b71fe502f613080df017a43b426141a1881a15b423840bd817a0544106822901be1444232813b9a3e0e0a05ec49902760d5c06f822f08b20984106828309263d7c85182c9050a14440588eaf0a0e135c2c784cf017a165c3118f370abe06848db8351095e101c1e28467046e472423587a10e9d02f605e88088b2f34e46b888108b1f246421e84370b070b8c273c3b31c9108be1ab820d0a2208bc106822706ad103672d8daf06063972113c5110a26089c1c0435781be098424540df81be0834114914c81bf0834223844d04c2037c757849881bf00246e3840d01be0d5a206c40d0162139a2b6c30905f636c22a7cc35198e26645ce81e51af9150e2a1829505262b4a2a1ca41051e295a261c493098504ee106813b045204fc0a7921e845f465c117413b82761266890822e881b08942868fe7016e029c206413b84c2083414280b10219017e53387b512a2017c5be413789323dda001c137000604ea2a0cb2d172a0a2c55a420da3ee083221ecb1322ea0a5486b8ad4885710f4215453d966a331c5ce8ccb219632f2296c009224633545d28f971585099673d8264841b083405891ea899f48fc71c446b8f6e1d6c76d881a841b11ac10684cb829e04fc263d0cf1fe508ae7468fd8841b08ac10684d30cda11ae1c8846a89870b9c71e44af8c46189474786470a3a1edc3ad8e83103d119e7328e2708ce39aa05ec7e3017a202a245c493001211de6e391231c7911ae130846b08ee1e740a488df09a6133c26580b709160e0482084af022e17ec09185f102f6131c21b84c2898f130c6e383bd22320112257c5212331123e1ac864488ef47ac2358261014e02dc2478381095e0b7c15f8173098e139c7cd845f08ed139e00481170fb6371c71c83b318ea38d2263cf5f1d52045c0048dc709870b447338db506023982257d1f90c25123e269925686af0d5c3ed448b89a647e41c04489901a3e9c3fd44719b6a0bf4730446b84c204321adcc4907be23fa13ec8b907b23082130c26106b609f48f5445387de39521adc35b027e0984020827d24b2029c8d48922887b377464c83e318e110ae6ee8cb087df28548b98dc507c631ea1d4c3b5077630221adc2611d6a010491e90bc837f3f4c3018fe3212a3f6a091c123037d0d5e5488dee86ab37cc71b82391c350ca62728376808347dc020426598022f0c1ad8bea80830984020405f8176017a119c7c70f720d6c3df414785a20fba034c35710020d643e8404184fa01a4132852900823ad411984cf105a051c8fc8fc508ed0c4618888f6828f0ca4020c5ad04fa0d54020814700d2099423b817310590cb60be832c86eb1fac3fb83e91041099613e82651d6a133c1ba8d990a4e12bc157437584fa099475a823306ea47e48cd83a91fc50dd619482658b5a09921aad259070109961aa826502a211921aac0ef238108b61aa8774828f051c16b822c80d3098c03442e786ea0b9a116d0e704590d5e1ab835f0fb10d5681f8354883f0d246bb835f20f1105670e80cf1bd5103e5fd8bcd07d22f6a203c77b0f160fa43be43ef9c92) (ReplayFast.packedGroup 6 0x39247288da9060200920a8c203077a47ca021c28703e6041402140ef81de05440f5418993660f6c4dc40ef82a203bc0048fad0322137c27e865b0b8248bc87a40ef82a203bc00482810006137c4fe81ff09fa36b432d8c81012616c403584471dce3c941184167a0ea25aa0a8c0ef021200220a7c965077a1d6a050c4df0141052643d8c42824f458404a8e3e81df115400180ef08b6049c1208045027e137c0ff8166824f090402283df07ae137c0ff8167024d04fe14883b1112d049e44d83b1117903be913844708b6000c077411781162282077d04d01be18f402292410481037e44b80df054e0714827829081bf0f7c1eb8d0d119e11e446840bd86be2fb41ac8c2e816f34945e883b50f8d02b67578382814f10f487682e3123102164b98b6f187e4794621407196c2408c5af406f80e23cb45564051859a021a010cc5d076a1ffa001c00303ce47dc01080bd1d46008405e805109de082c1248175004202f402885f50a220952028c0ef016e02b409f84c704c201bc056815101de02c401080bd22e21f6c08d822902523be40a78fe300a20e4409c8897010a0ecc29280010a2a0fec258909e80a3014405386250c8e448c08b40ad824e118403780ef024e115405882610292053c05683ef078a39b2056c021017a03bc0938149015a05ac06f40ad81de02c405b8021017a17d402a8511015a0fea0a7c051112e0b3c13e4149804202f4037917101de049c22a80110162068c3ed82611d5e133c0a4813901f6021444b8195076638920a4ccdb17560a3c5a14127804202f407780b722e2082c130812708ca06842634127817a17d4288806f08b6049a077c021229901460778050824f468c7f140ef967e332a070c27d07be45ba053c41b19e60ff4667408598260f5c62a406f80de45c4001406980d208ca037c06f088e01bc0a8800304a2403428980850816109c31a840915d1021603781510006094431a80b100de054400182510c6a00fc806850d0a22082c2fc8261014e0b6431084551a82468c81f814880df01bc2258084815b12d40c7408580063a8c093802100de000c0568c93010a0d94076408580de000c09380ad207e132c130802100de000c09380ad19262f840c98ca700c203842648381059235c47e98623010a3e62070c0030bea1434010820b01de0922056c0ad01620e0c1bd80e1070d049e1308021000601848c084fb0cc215bc32d8625192601bc23088b10352049c3c78189029e2da20c4c3df234a23ba0a7cc43181e463458040ef800605ac010820b031218d2070c46105bd0216042828f110901be077800300de13e401080e106f20e0c09f80a709ea082c2fb817319c103861bc820b04c217d42868d4107020b0c208816b03f61194191818e80df06740a7813f01c24604001802119263a141c1838100de03b644b83bd01d906761308003004213e4105819d034305ac0fd824908ca063c2648f26833b13e401080030c6a037c037846483273ecc5c78c5b164a46343fe4189814e02dc00c82c101bd05fe1228600826b0a3c82940e181de0084001813504c204a464980e1116105260a48fde826b000c0108c9304c217d428881348293018427d86591d1e3f6c7e988751af249741a441359d4613e403084fb0cc2489c44281390a7e079474181bf06a20fea08bc139244e416c44240e181c213ec68e865b0cca18942c58a4519a2333459c899d21d62e82070c4bb1d31034e23f905a810b02141da80d280430944001c00308aa098401080bd04d2035e0048dc68043008400180d70292098405e826901c22d2466589ab046e336c62485c50aea343c65240e1a3ee02f4134814910ce05fc09a80bd04d2052400180210a4a0fc40d080e111ee1a7434f8837022e23aa070c2a5237a176407085992356467c62a417f826a052405e826704d21e7c3ac8789103216fc3d04149800604d42258149227e2b1430e8fbc82933d8409ac0210006035c13080bd04d204d45ce895114ce2b841038bb300062eac1ff81951a16121c2258ba4826b09840044117840e13943d081950b8617142c38ee31ef616642ba867703c6077424684eb0c0a3b7c1e38534804309840a4800300422ff40c880bd04d2098409a811716562acc0ce8b92822f04d4001802117fa0644130817f022e2cb40ce8ab4822f098405e826704d2000c0108bfd032204d40bf8d070312045c0c9419d8b7e3a020c9c4d90efe3d047404189800602f4133826904c21e5c08bc3bd08c2045a0bfcb9515b2297426c8f41225504d605e8269026a02f4134826102fe0edc08b8461000505fe5b18d0719d63fe20a4c1490a82291c6e14149844a0f6c2a1413587b60f546104021a3ee0082044c08907d9023683b8b80804302f413482610006099c230844b1fc6413401084fd0cb619947ef80fb10ba08c409c85c10b1643e47e540218042292c8c58ceb14e101466618c35197a332c87d8c8e804348741de8488802f0e0468985c8800702f41348261002e00240018baf159633742728b47088e448c8a04003802e116c00b8ea104c202f4134800906b6085c00b841304c2054405e82690012371c0c984932246384402881a7000615f47878475004202347bb86710b8218e40c4817f1c62450c71181e10322412477a8e81168500860048a6716b6139401040518012371c0d28149026a))) (q (ReplayFast.packedGroup 6 0x3f8a0ecc10304b2079c12b822d005e37347d18465093a07e4717807703b1079e12c822d04ae36a47d18465093a07e4717807b03b338bc14f82351c72072c0f88e550b4e172c0ec849b1cad078e24982e7004a39620efc34906b2107a057c38105ae02ba0acc4d102b23a120e8ce451d0a457a0e3c4ef2359071622c80e08383407c1fa8f8c837f0ffc23d8848837700546a54137826e338a0d8cfb5148903e605980f9070906a614b8efa834b40bc65a41a189de3cfa0c8cf831ae106261ac841c82cf0ff410f416392ca04bc4fb415d9e6235c20a5c265196a0dcc6004149a06232e209fc03d02b90486108824a821f08440b5824881330ad404c402180060082065c527236501362f290a0804304fc8018121034e03bc01080cb077604141ed87630ef201343c840cb8242032c0d3802107b60f54540804d15f1032e01083db136627140a58ba2809b3d2432c85b90cb6170426c829522720622010cf490cb6189432c84d90242013409f80cb02ce043c010816102c63f52010c10f01de104c0a4810500422c9c1748d17195d0526916887d077a024c0558eed0f2d043e07781050291032e09f804d1e9219642dc8e8f0cc214fc32d85c10242069c14f810f02ce068454187050e06032c0c88afa8343013409f8121021e059c0b18f490cb216e432d85c1034e2abc5938191852a062668b90510bc5059e81a8c2a821f04fc0268f490cb23a3c330853f0242069c14f8a270d8e1b240658a2713723d2432c85b90cb6170426c89cb052a081c08741639e92198429f865b0c72136434a414b87ca0f6c4fd4121827e04820a4c41320861da41bc83bd070248b417482c9144904864fe85df02cd01360778527009a045e0b991b2809b04fc026811709be28ac09085df2272250a08bc117137d01362308413027e48b40268149089634547a4865b0b8213640a5900f2272345c4ce414b94061e8478e41499e92196c2d8818902923d2a026cf490cb61894026900f127a42bc4994149882606248a983db201e247209fc10901dd049e1fe823a8243177c4d241178bbe24b2087d12b1116169411e40ef800603ba07fc29320a503be12080e5813e037e04288b10006037c07288bb07b2308a072c0df008a3d24332858b0cb6196426c80ef07b20392077c8b5108621bc1ff913681cb22148388af881bf000c06f4087840a021a06fc24107ae03ec06f92530c5233d206fc2c9040217dc072810f070d0116022829f03be06ea05bc3fd2021011604288b1008a095c294860b01be02dc2ef897307be20e205bc04505c202da06fc04505c20902022c0df010a03b40d88f3d008903b6001824081bf000c042904d0482011627e865b0cb21894458804524a607fc0b040b79e92196c09c8f050481008601083ad07761f9a045c47b08d102261a78088810b111c038c45b010a03bc038808b1d4640fa045c0ed00e243d40d28b63051e400a042c4f901da037c03884550a563b5c03084fd0cc215bc29f808b010a39fc0ee816703c64794118408b82e63a7a042c07101da037c76b806109fa19842b784551902078c5b1900324ba43d2038c45b01de037c22a810701da021409382c91d46018427e865b0cc2196431c856b0ade14fc7478ec7011601c407f80b703a2079a05bcc7717fe334486a8c4280e3000c076806109fa19842b786591d1e3b1c045853f01be049c16e80ef05ae084c0388151022e43640b5903d032202dc38d814b051e07da05bca0302423e540fb407180c213f432c8e8f0cc214fc06f828708ea03b405b902d212a11ec0ed81c10322183c2078d2100e2071c60640b789fa196476386610a7e0712045c061016e0684855816301160f5c5ef8c951f8e314a045cc7319362f1c5d4408581be115408380ed07e203ac00181a900c213f432d86610cb218e42b7853f1d1e04fc0f1808500c213f432c8ec70cc214fc2b7865b0c7207142a2847b09420d0404581bf0296103a045c08b080a3d0c21682b901330f1c04c4085829202140e8c08b1f7d071685981c51a420f5c0e841e3a15a06841eb8bdf18a632547e38c9a827f018409f80b7217e045c173905a83533a8c07741a19822311c6208bc11f8e30ea0b1cb1116762bc486d8b1c827f0ef41cb83b10351045e86281a1169a2d5c0b18b5481bf03b422a80ef1d46018427e86650b1607ec22a80df01de3a8c09f806109fa198429f856f0cb618e410183df022e431c45488c9017e23ca08bc1e30296045a101c78f07be0ec446240df88b6037a0fdc2d9070213448b08139244e182444241e7982a30fc05f8bc483c723d490c88c71f8e23c20eecfa11cf9071e57f8bc71835071661c8c1d21b6303a0d0c3b1034106fe4b78aff14023fac5b341a98fd21d3c41a87cc83432dec5bb840316bd03fe07f83b507621f2a07fcbe50fd902562688095070903b622d80ed034203bc27c8105021240fc1e2863d05ba0b5c0528173054103b60d080ff01de3a8c076419d833a0eb41db8bd4833b06745f641a1834207cc0d484470a02196c31c9003190208c487a8487080a34440b341a98212111c06f41a1888e037c07781a10352143c0df90e3084d06fe08282dd00aa0b7416b8ed3031d06a60d080df05020aba0d2cc8120063bdc11840df81de3a8c030845501be489a0d1c3690419068612b80ee833b0ec463141939caa) (q (ReplayFast.packedGroup 6 0xbc6ce8e1d071e0c840058dd5010238641a2805d0026006c013836a805f386400980631c39007e6f580751c36386470b8345001637540098d3d0076384c0178d9d003e01ec70e8303071e013c0068546805f17ec07b8321005e12b41b3403b8bf603dc01d81bd096e0fe41b640759c320ccc1978dcb1c2a17ec0758e01001637540408e1900ea15a478680e707a2387a03ac00b1baa385c032c01323b643c2013c4b5094e009a02ac00b210100fe78983930ae217cc2f4403780160e0a011c18b1c25007615f831505d9002e6f580231c2e007470a8e1d00160c1470d85f707020dec18c400b9c3e380470e800b07e2004c1c6855d1101008e00e8e151c3a002c1f8801305f637ac790860d021e387a00ece1d00ca004c00e8e170bf6372c70c80371b3a01e40114037806e386c1908eae806f007470b803f00aa367401b8e1c80ab385c70e82ff00f20c8c045403f9c2e387417f800b07e2004c1c483c10c1a17ac88d8e18803b00fc005801d1b3a0c5c0808054803b007470d83131d4e00fc78a844106d5007603e8dcb0452004c70e830b003a15442ad807500160fc4117836080fb0aac032c0fd0015009e71081cd1c2500362f5856705ca0034060400b8126004c0138e1b1c3a023c0688e171bd601940798d9d00fa002c15f80b90f7e02c405589ed113a06bc1e0860d0a66159c2a69085003a447c76280f0835f0e2417640b9804e386c05c8e1c801703cc6ce80271c36387470a80b9002644342a8855b001503ce0478eae80cb0c2c03240d181a20e240138e1b011e37ac03280131aae3ab48428e0081a338740138e1b05fe023c03c808a811f38740138e1b011e38540798e1700f20342079c013063a367488685510ab602e4005c00b1c3103460478e1505ee38740138e1b002603cc70b831d1b3a4434068854c81e7023c70a82f71c3a009c70d8013084217bc068c533078202e61fb8e1e811f387419183151b3a385c01bc08f006e372a047c0790026008c70c40798716387a013c36900f2385470c82b500260bdc70e808f01560aac6e58027066e0b4c2f085590bd6154400e8d9d0636385c8d08dea811f01e42fb80130fc2387a03cc31f06d101967578d9c80470c0c011406386060e3c011c1b50039004e00984151b39004e0098e1b0192008c6ea8325006100ce05c808f0701008e0098e1b019207bc78c40138066004c14e80228067004c0798dd51bd6033470e40238026008c01b8dd48027004c70a80c9082a3ccc6ce402381a23672009cdcb00f2032419d802305ee0be41838e171b3a061c02a818b1c16004c70981af00ca10e42aa8e210a5e073486440239b9600cc6ce833b004e08bc011854b0a92154c1ee80628067372c11d80130066382c19d82370316384c03285570ab606dc7108439046508ee6e580c900aa08de18e82339c3a14c470b422f8682387a068c0d11c3908a61998e18844f13a4149847f204d08960ca847b04ea342c2c384bb0cee1c6a111c1690b99050e05a81428423325c1eb8c3c841b138c23d9018805f0a74083802e817b02f46fd42038006280a0fdc0bb03c737fc17b82f283b3281c1ed8a288383354c27541a986f213b42fb82d705de0e92045c08b03b103a60e48f34811706a45e5845503522f2c22c80e917a22f545e9808b179a3d2432c8e8f0cc214fc0f18b4d038204245e441e383c62f520fbc14d0109078e573808b20ba0a3c848808b179a121c5e741a981162f345ea8ae70352079c0f18bd083cf0a3c8e641e397aa2b9c0d491bf08be2f4a0d4cae70116104c5ea905d179a1bf437d8b4d03c62f4c14d84fd201e19844ab82570a7e09fc0d4908317a106a67c9847f094216f40d4902083c7079c22f8bd104da078c5e741e795ce022c5e6827f12ae04bc7a585b50aca29120f1c08b179a2f54291925b1b1a2ed20efcf0520c1076600189e8839304a4042408b889a2f4c04581c9088e2f2a0e4cbcf07fe3dcc5ea408b889a2f4c5e78129010a2f2c1ff8bd509b23d2432d866119ea18e429f844b17a2022c5da41c589ca423c11e41bb81ea0a220d0c4fd1e92136c5fd4193a1ca274a0bdd195125505ae0e48ef480d701ac1c3415d8042002209fc15d1f19048e7be862c80170cf4197800a821f159c2f583930696438478940bda39237f2059cde31ba603440668d9480d306ec1784025804a11340344025804a02cc034802508be06841c08eaf06ce04fc0f140b380d206841c14025804a40fc0c0816d02d602f409180b3021e3fca091c387021f428c1b48192817b05d406f4025804a117c034c22d08a500960e2810f02da11940c0817b02ea043401284ef02d602cc7428037024500961b3806922d2357c012834903be02f20e2c16d08ca13bc0c0816b038a134c742917b033202cc1b384ef02da076419881e283b301ac288850680d30d9c03487e11ca507160b6819906ce05ac0c081e3070602cc7f9813fa1460b440c9410f84ae01140878ba71d26095c022813f021e2e9c2238071084a0e02087c04508b601140b6810f027f011409f8109038a011209fc45904ae08b422a814b06e1043e0ba8070808b095c12181e703b2095c084810f0a52182c0b5813f08c60114070410f87060e1c264837d05b6043c2fe41f18bbe28aa0f3c2570486076412b824702d60e0c0f380b3246d079e231817501be) (ReplayFast.packedGroup 6 0x24a2031c1f30a4609fc157405583fe05341fe82c901a2359c10e404b829a03440a882c900c6012c0918d708097148c1d380ad08b2012c1158c4d02120f64460404b8a460e9c0a88067015a118c22c849d00aa1134851804b029a0fa417184e70fe102b6056814d00963e3433a853f08fe127429183a708c6116402a8d21181502b60a6804b1f1a19cc2d1859f00c611fc0a8849d0a46141c26b844d074e118c22c90a300aa10cc171815f1db212fc788839c80c7118c025815105920534056806301fa06aa031c523074e11340a890a300ce053412c806308b21e042c18a92815b1164025815105920534291844d074e0964056406780ce012c0a882c9029a148c22683a704b2118c22c810b015b02b41fe8d71027e06ac311855f1db20fd442940ad80e62a4c75d8aaa80cf148c28384c908c602b422c8463009605440338523074e042c22690a3029a11fc0ed82c9093a0d9c2518647028e18946b8805480cf148c1d3825902a21164082810b03fe012c0a680d1089a0a7c157860b00ce04dc0948175036208ac1e7413788fe12740c7815f02de124c43a82951c22373c7148e31026e0af2025c463009605440a6844d0a460e9c85181a9035e06d40db8c630b0620120dbc523074e113424e804b02a2428c0d481af036a05341af81b70fda0ee41b841b785c60eac72441b5811637b45f680bb075e37d20d7c1051fb606a608585230a0e132410b845903330424681404b88b2148c1d3825915360544164814d157a0ff420b862b0aee118c53e804b156a0eac6b1404b829a096455e83fd02a20b2429184170c46157c28384d7074e2a6c2318a7d05c610c40af862b0aee06640a68523074e096454d82e30096042c18783b30f15066612c8abd033204a4097818f03e624b20ccc259029a2af41fe80d1043e294a0a8c5231ea505360a6844d0461053608585230a0e1324084814d042e118c22c8d02829b000c226815108b2053417b85230a0e1324084810b1a05056e0018a1082a3118c4f8413b8756395207ec3510c9503460498523027502ae22c89ba804f009c28040a989ba25fa03cc0031435014603c80a9020e02ac02883d7015203441da8c0f01fa0b2467a84d9182903f61c39045012627e457b8eed182903463eb87cd09ba13f467a865b059216c41c3904501260bac7ab8272815701441eb80a900f202ac0838150815701441eb80a90156021475090170c9a04a404980d1044216143328f4909fa137460a40d181a227e2055c05107ae01e40548c0b076a041c3e94051815601e4054862909fa196c3128659020e056c0b08cf51a1207f41f984fd0cb61894684802d059219640b083ff0c7203f41da8a0b180e1c4c2ef805081fb1894684802d05920ffc31c80fd05d61a043e78051a222081419a805082b731441da87f2815701e40548107015631341da87f081a30ed417540ab810a05040a990bb1fe502a6054815b09ba13f432d862501a2494a054c15b0762225c22d88b080f3066403c80ab015240cc1da8c4b07ae0ea2054d0172016320405482c919ea3fd20cecf5721e902ae1ed83d5075a301a03cc19909f208b40ee819d01560e1c0d483b700f106a626c82c919ea3fd40428ea1031304a44fe90cd21e9053600189fc82433d2c87a410f9a12280a080cf050bae1822012c4ef09f2118c12e8459004a142428340fd9a12000c09782ea81ef000c13840f389be1ab2068c0371a11030616781888173013c7bb40b7852616ec82f40b188be482a032cf4908f6407433083dd0b7a3de40e583df0a7e0194250408f85c639c2040c457035101f612d812080f30eb404540739776018c22c8075241e01e422a81f700e501e69078079010a04a48668ae480f311540fb807d088e11549058079034101f60fb920b050214a412b8073088e0b9c46c40798cb616c403b8af515a224c40f2803b088e2bb203bc1c91e9501d68fe845503ee01cc2238f490cc214fc32d863924160b9c7bc84a107ea43d45f38be92306256a039d20b15ea25945ff8447032a33c45fd4063977629f40318a6a80cb01fc1a0822280c7116453d8f490cc214fc22a920b088e29d423f85bd0daa1b4c042803b203e04a40a681cb06ba0d4c866891b00e6416c14c4055913e01546728b5280ab2bac9058bf5051e01544ae81e51ece41b42ec847f0cba2fbc7a4844d17e501565fa828f2416069c02a8bf3000616f44f7848508f643347ca85811dd901565fa828f17e2000c22689ef17de080427090cb080a3c04339857307962f62027c3fd08fe19c433986750c4a168c29f8d711db20be4250403f89d211fc1499092807b0a54112401d86f2021431e83810146007201dc47f204100de09480de806708547db402f88fe02dc82c84a080570b64326803d0065009e32d85b104420902011c971090e25ba00fccf51405007616b9008803711ec77f401389b6074c217400d851e16f2005c00b001a015418a8e148017006c009800b0ca1006e00682ed058a00da009c00d001618f400e400d801a386470b80130ad200e42c88e1f07a23802009ce171bd6002c0328dd4801b002c6ea8deb0102386470b83450026006c70a83371b960034695803f1c3d00360058dd5010238641a28013053a03ac70e82fb071e00ac0068562803737ac03a8e1b1c2e007c6e5802f1b3a006c03b80228037)))) (q (q (ReplayFast.packedGroup 6 0x3c38583d70e39003e052800f0c2218ec2ca8d390592197428085f700a1003e052800f00ae016402d87311e92196c2e082790dc9015e052805d0c76197402b405d80ba199c05580d3088e1cba055c0a5001e0174333805900b602ac220872f1e92196c2e082790dc502ae052800f053e1ccc7a4865b0b82051a02ec05d00b61014237400f814a003c02bc4fd014a13640af8057014a13643744057814a136426e80ab1a521c52007c00f00ae196c00180fd0e320f5c3834057827a000c32d85c11eb2115450d400f815a03c432d800f00ae0294010872b014a07dc007405784fe0294010863900ba016c236872f00ae14a409b40579a4635aa007c00f0d4a196c2e0805b0d7644ac354400f80ae000c00740578cb6164c02d8057036604a42e08f59014a008404286e2801f0294010865b0b26015c02d86cb001e021405240f1815a196c07880f901fb18e430885c101f9040e751804481fb03f450140f980b201741278e0481e3000c32d80f101f2280c32d85c101fb3d6437240f9814a016c67884470ccd03c62e080031eb61b2a056c0a5015a196c7a486f881a7029402e805b1ee23d22056c5c1000605ba052c0fd01a602b405240d3823a034c07880030d4503c6069811d014a03c41ee86b281e3034c08e80f1029a1ada078c0d3014a047407c805900ae040c33c809b01e215ec761853b214a1a92081c0d3023a03e429c86a508c6113435d84590d56199c14980b90d69034e05280f900ae016c08181230c2a15fc32783dd089a199c06987288247029408180f907ba117c393410381f20544081812302ee05e4852867a82f303e402b815100b6040c091861502ee1134333859d1d1e3614343417780ae016c30a857f0c9e14e422684590cce416c23f86db02f21cba091c177024605e602b805b057505de0bb845f0db105de22f85390d09040e0a880a501f2015c02d809b02063e2c0914151800603e422f81030d9902960528151014a05e40bb869a82f3029402b80fd0d1e0474344805b0c2a167479b8f590d1905de08e80a50d1203e402b805b08aa112434c86670e1a04bc1fe8f510b410476052811d0e4a0f64350416f8d7a3d6436e411d823a0f641ef8700823b02940b7869702ee15e408e417781f2148405286931a46016402e83d301221a4208ec5c7023905be05283dd07aa1a4a0afc0030da10546001868a829b117c07c414780b2016c37382790de9047605280fd00b2016c34682790d1d02b61ef86ea814b029439080ad014b0474052410380ae016c0814137826e1ca2052cf5d014904de1ed8710823b016402e805b023a0a1c6918f9b02f206e4701411d9a4603f40018463023a1af436086a30d8604dc22f86cc826f015c02d83590c2a079433784a4823b04747cd8137028e108c2fb4147a38a04de08e81471f3604dc36f86dd029a168415885950bb6182437390290ac2112437191a50ccd053602b805b0e1a1b8c30a813d88aa1b9a08ec107023a06ec31e411d823a051c09b813d0dc20ecc36f414780b2017435786a91eb2171c2bc86b107a61aea09ec137089a1b7c37080590cce0bcc1718e08826f016402b805b1eb23b442e2812f0562048c30a84590dd9048e22f84590e59047602b805b0cfe19e433e8f590b8a0ac438686150d06115434241038c2a41f430440fd809603e639080ad87ae1c3a055c62f1eb1029638b83d70e09028e00181f10006403c4fe403180620e1a040c103089611840fc852722d6068a021c19d13f9006631e85f700aa0e8415f8fb680230de41c1808100aa3b5c75780331d46004407b80091b8e368471c80191bda206440e88210f120c2c19440199b8e133a008c08106f20e0402a8173016a00cc7518011042a0b5c278846480230de48ad80f9014a3a8c00c838100aa05cc0088e9f055a010a040d15b00aa3b5c7578173016a024c0198ea3019603dc00480811b8e38e46d0830b095a38da040cb5b180a29ec7c889f4806705cc2fb863d1d4613b477080550066110c0404091a2b601546b591c480ab0ba40518ea308c60154048802101c1028e2318ea300aa024401080a31859024604885f705b222c4051c10900ab456c0b980a3147a118c02a8ea301ee17dc1f882f7071200240fa912309260efc30685eb1c9e446c18a8e4a81473a8c004809108c6000c2fb82c91d4608440ec8d710c5a18f42c280931eae3b3c528409188c617dc16c80031d460de46558bdd01220f6c5858aab03fe3d1c7774091950a3d1c6ef40558bee3b5c048837900aa037c27680e0812305cc1bc91af012204747d240918156028c04840ab85aa04f2033ccf902ed015618a83a4809709b4025401599ce0054177404b88be000c025825900ce02ac02a804b04b2019c4df814d0a460e9c4da89fd08c626c407e802e80cf012c05682eb0096019a068c2f31ce902b623180ad009627f420980c90a46141c2648198815b118c025814d0a4611341d38459141e2eec031c0bb01a1015600180ad00c6012c0a6844d0a460e9c12c89bd05d602ec02a80d185c60ecc0f140ad8096098c033c10b13f9018e0258523074e000c509404b8096054202ac4632415012e22f805500960534291844d074e118c22c90a3177631a417184e71016018c0858cc91ce9018e29183a718d20eac0858ca880ab0b2402580d104b2015422f80631d62) (q (ReplayFast.packedGroup 6 0xc9c8504075813e11d401e800313ee00b44e989c3051e144c007850b0e122eec905912700e9027e01e800f0006270c48389f708be00b401e800313a60a3c007920b03ca0a8c2ea8e8f219601d622689f0807b00b404f8b5d00ea01cc289800f0a1601d45dd9029241600b404f8b570a1e35ac4a281ff007a2b4204fc5130a1601d45dd850f1ad642d404f85130a1601d45dd800f2052482c0f28073044e3f042268bf6813f144c007850b00ea2eec814920b0a1e35ac4b28bff03ca027c6cf8af4813f01cc03ac00f016201d404f8965005a04045ae409f805a027c5a5800f0162027c03a895503be027c23f800f089a2ef204fc00f0162027c1ed8075001e029412e844d016e04f40aac47f03bd04f600781c717cd02de00781c712b5029603a90b503ca04bc4b184b3147d027e03a802d0a1e003c4a2812f089a34fc5aa90ed224d01d603a809f17720f545db409f80ea0f6c1eb8bd6811713bc2878d3a80eb01d4852800e80eb144c007850b0e12482c016807514d62f145df80b7169501d603a8107112d01d603a83d7000101d620983d714de07fc00791c5011637b40168b4f05260702026c07f02f900b6025800fa41e000c03a800f177605740a3865b0c4a027c08789f7140634e401681470cb6189469c82c90cb23a3c330853f0c7217dc045804d014a482a04fd20f001e2eec0ae81470cb23a3c330853f0cb618e431280750cd604cc0aa80e5027a004404580a5013e482c0268b57237e2bba026cd3908f64154106804c827b483c0078bbb02aa13640ae85df028e196c312865912c234e41ff82c9222204f20aacbbb0cd604a406f8bbb02ba051c32d862517fe34e416483ff000619ac0b185b10cb20044773808b09ba444c57a400fa41e01d4007841301d201ca007c4552416000c35f8a0302aa210400789f682ab042400181f7120e280c22a920b13a6079480e89f680eb055403a8bba82ab483c0ae8777241e051c32d86251a720b241ff800323f61964751808b09ba44447b44121998e286c5a389a702cd03f687a91ab18b101c631e815680c304844fe403b82b600ec6328979025e01845bb807118de07946388963161901c622f803b18ca25e410880030bbe284201dc45900750186025815b04223c2c62d810b00c2042458687e500a24424461403b8422000c50880e9152a051c32d85b100763d2c586403b825201c2009c47f07fa08d40a3801300763f2c2de866102d615bc29f8f391db2407c19f807f01f9054626981fd1fc905360f2901d1405051e75180510a0104f6498800315e62eec57a900f1385019e0338d3280cb03c4791400f801e019209bc00f032d048e0078168823b003c7944047801e011a08bc00f1e11040e0078d5481fb003c67f40f9801e125a078c00f0875034e00783ea818f003c7b640af801e12a2056c00f087d02ae00780c6813f027c08480de814b112c0d086591d1e196c3128003014a27dc50189f11a723f4416485f701160fa44f540a5814a02ac292812f01be045c4af8d1712610296335800313ee3d24052865a8157000c094844b014a196c0d040a58c4a16c40878d091e962bba048c159015e0e0a03ec44d143101761d98d971b7602ec1718aa080b728744c485df191900ce43983df15f1007646683df1831001e4fd83df108d00060038ca50002118c5f1400780b6001c4c6801d0bbe324200ec00117c60b6478c81c900022f8c11085850cca13f426d84451931001e03e800117c619ac02a8ec109fa196c31c86250cb204cc0d387231846327c0288b1502c20b3419a8201010d00060488ca5000211646484001812232942268007012232940008aa90a72321c05282c9201602b2003cc9900020244652826f0006007402e80ab18ae001c0199144815b0f7446b40ab85ee0e241718e49013b174c2f640918122328c8bb809119460074280865b0c4a115464891a518450246000809d046a02442238c91014a0b3c6114091803a1404330853f01222e34055898d1d060d6461140ab83ee127427c82f708c902760018a2109f22aa40558f3503923242048c0010216400a03ec1f7192100060008ca50006007431484ff0cb616c4510807d192202140948f4b164101f6007800314421fe403e8097013a0004652801d0c5213fc32d86250e46308c33591a5059e42bc165812d193210fc225863f19460d646868ced061a07341a6849080fb00046528003003a18a427f865b0c4a28846c18ef1025213040428c911a6e308a000c07d000211348528c5719320b8c3fc801d03f62aa2000c0031442007422c8c91015a14847af8adb089a06345548c99000207fc20c8091131902b6643804b171a117c651835f02e207944c680111fb501f68008c86803b01f4648801d0ff20ef4056401d80fa324400e80ad88b2329200ec07d19220ec400e8c5680fb0bdc209807d0ff20ef41d98ca5238a315a03ec07d015a2aa203ec07d194a14e464383ab1d46315a03ec3b118ae01f432b40ad846a02ac0018a21089a32641fe80ad1ae20b241c0838706de024c2e840ad9932188c3168585073501765108235015626340978fbb0b6a1594522805c8157057465240a5955202946528ea318ae055464f40a585ee3a2429c825f0a3e3a8c6438ca318ae0d7c1d5837080bb113464c405b8006288202cc0030205015e049806a801f) (ReplayFast.packedGroup 6 0x2263f987f508f600541ff8849016101d6015908d00d3116400a402ba14a005200ec45f002b000400a802b003a002202dc0331f75007602d849d003a029400e8015028e196c2d8802b00d23d2c0948085237e2e0a034c01d000601d402d401d800601a400a81470cb6189402d8089011600744fd408b80d200540a3865b0c4a34e416483ff0cb21364888408980d200540a3865b0c4a016c57c801da15e0072034c069002a46fc58d4087a37e43d2034c02b170d016e00a805b03ee01a40438003142d021e00a800109b200ac0348009028e198429f865b0c72021c0018a1d0d2a27ea043c20300d3016c0d38015005600240a3865b0c7216c43128659000213640348b890e3e326c646866b07fe34e409982c9183e3b9c8df82cd066a021c262406980d22c6c0158015000201a456b901d03d22c5c02d80150002407426c802b0012051c32c8e8f0cc214fc82a902d0682069c32d86390cd604b434a91870dfe3402034c015000213640158009028e198429f865b0c7246fc5c18b870d2a2d8202dc0150056016c04580690112252c4c3800108f6003449b4089802a00ac2ef8b830112322a034c0910002016c00a802b0012051c32d85b101163d2c58d901d002a00ac00481470cb616c40458f4b042e016c49b81e500d102460e480148117016c00a802b00062764501890d0113079480e800080b7016c0018a1c80b7005410b805b039200ac00a8009028e196c2d88f4b163901a601589d91e962b5a015c02b00d2001c044810918f90226015900700d3001c084800313fa43d400a8021005600540a3865b0c4a196400084d91902044c37b404f820a0162015c0150002000c0158189010900ae0848006803b118400740158002001c00a801118aa138c0018a1f163e080400e8c8f193a0ffc01585af1eae024c7a38387008b0dbc16488e2805700746478015000e32741ff801118aa138c0018a1f163e0804889836f1e8e3d5c2da856502c100560018a1f163e080461083db185a0074647800701d6262c0978001020e1f6c10d85af1d1e16e479b802b002a2a9a015c4e5052a3dd40148f450a36022411f4015809e0004616800f000e041c0018a1f003a323c4c5812f163e00ac16484610bee328402280148057000c50f801d0056323a027cc21003a323c1678003143e00ae4c5812f1bce2c7a00ecc9d003a1154650401d803a111c10880071842004422d800118aa003c05f905908050076003898b08aa328458f8001193a000c50f8201044a0a3c5c581091859005650f8b8b03ca258a003c01d01c2005404f8539000e216c1ef8a80800f027c00a800702ae00040158033852616ca015cecf01260e0c13784c92359005600a874307be1f3a00ec0ef00060904314801d119a021422a812911a613f432d86610b6215ac11080930c7a19341c388bd088e003c16483b1119e4354456401d9bd2007406f814507be005404887ce803b1154019801d028e19942c580b707be04e43048b60803b03a48e540158006032400a800f009e037c015801c80c704bc7e1405d953e1144552404f81c202c400ac01501c2013c076809b0c520ef401b8d82809f013c00a88d50006211c22380e51199013e00a88d5077a013c45e88d5119e017411a82e3013e0fc431484ff0cc215bc32d85b10c4a000c4238063119a0ff469b8127035a075c08c816509561622031c45511a602fc468405d8006211c045801c809f005446a862900060ef427f865b0b62211c31e8ea301263b3c42d4015813e00cc00a8889089a233c02e8f5f08b22334000845f04ba234c027885a80bb005445e83b305ee113417988cf05c639240fd91c6802b04f404f8157002a18f417b844d0d8a017200ac157013e04f417b80030192113400a806900bb4294290805d000240145478aa107660b8c2818e4880bb141c22f818d08b2018c0009005151e2a84552805d10d60c1c0174063953e31340318c88802b13b400a41578066221209ec13d214a027a09ec45f000626dc01989d9143a11642268a1714320004027c04f1b09044e1ff906a820711643f840b787be307a058c463001d029658e8455162d00ce003804b01c2000406f8129219a00ca003c003000d027e8dc916c811703a442d401d81de007203ac455142d01ce626845118a500f607788b0805b0c14007402989c60a54766400f801e00a4906400f889a003a014d067005200f40078003120e117c90584bd13a6064c8e64029801e117c039802d241600a433886250b623d5c049800f070e11641648d71177500b601e893100e62b9404f920b08fe08d42148f69050e00b40078f9b092612f48768d7480e701cc04f920a80e700f400780731236467401e807303ce24c2039c47f093a10a4016800f00e601d41438515092635d46b4825d001e12f48764075a29634fc0074073801e148c2908f6903ce480201ec075013e482c01e800f00e6106409781fd040228fc277825d02fd01d6001809f241611fc01e84e1001e26c44e1807504b2274a03ac1e521fd00f604580751776000c00790630079027e22f800e8117003c01f80b080eb1164007403d8096274a016c03d005a144c285800f013e1c2423a920b1776000c4e989c313ee280c4f38075011626c40528fc08117022c00740a583d211ec14784e5040e417c7bd81c50ce2044c31c8d8d0206))) (q (ReplayFast.packedGroup 6 0x7c0a3865b0b8219942c580231286005407785b11eae010411a8625008a19ac099812d0d7226a402d8065015a198429f80eb022e0174034806b09420d4c4b9406b801a03bc0a3865b0b62250c7ab80410d7219ac099812d0c4a0114057859b01f23c5c04989a90b8203ac1a7848108fa0d344d08cdf02da067c005844f01ce096c0a783cd072a18f44bf406989460474252405d80b61ae41008117015e166c07c8f1701a6178413b827501ce066c1eb8d3923ae0b4a02dc1e10519011604984012102105a020c097020e1d6a015c4010386444a011c01f028e19942c582a9001a007c0a3865b0b621964747866b237e04b449f86a7002624ec0b684d90266189411a81e903c200ac28c84830156031c227800b001e096c1658273022e008c7f4402b803e051c332858b054a003400a83f1003e051c32d85b10cd646fc49f81e103d2004c49d816d0d4e136409681330cc214fc31282350a2e128409183410bfe02ac063800b04b609cc011821d0982081420b80f106720b2c1b040238d4e04b409980930432025c078863d080248c449a401f803e245c885401f89b2137c4964015810e264a006c44b002a00340004015802a3c1400f400d87ae00ac4b989330046003200ac4130cb6051c23080148057007c2ef892f0896345c4a6401f8006429c020802b08c2136400782cf003d00ae8df89c4805303bc00190a70052051c50d86610a7e004c015800f008a01040a386650b160a3c81b802f1211011648189c1106a2712015c041005600bc4e24041805e2752015c1470cca162c1479037089e2442014c10723ee286c175805b09b200a448089ad026a26ba014c4d9143600a448180ff138100a67a486590b72081c0228029120a00ac020405b93a2279412989be805700041eb8413002a3b842fb82e90592351401540458526000407985c30ce63bcc696404181aa069c2ef89d7050a02d4035403f8926002407b8476807726744d1899500262692013c03b002a109401f803b0252000c1c385f701260144013403f801200fc001810913f900fe00a80e9001204240f5403b810a0052017c3d7000100ae4b785df1401005600a8008803b0fa40004015803a0054010800f00560ef403880a10f0100ae010800112b2005400e80211dca00ac6d5809300021964763863d07ae302c0f687d2805700848dd401d820a005401080df02523cd489e4015808200848c2400787aa000600a8459007e0244007802b002a001c000801d020e2e041af845f17110076000803f00560244007802f17120d645b04001807e00ac000801d171100be017845d002900be01d802b007e296c3d48b710176024400783b3002a11340f182e31709000601f802b1706000404d8b848003000401f8091001e00ac01781ab1bae2dc201fc04b002900ee00a804b005600ec5b8801504ba117c5c4809b170a024400781c717023aec000403b8056005412e845f1712026c5c28091001e3d7c5c0835f08b200045c18dd7035500ce16b82dd042500ae001802b002a00cc22c8a168067000c015801500fa00ac00a845f143a000401980b9016100ce015828f139100ae00a8033000200ec14984e503fe00ac003803f2312148476a836f008a23741ff8c80808b001c76b8015089a10aa01fc033000200ec27281ff0056001c1fe8ed5008a402a01dc01508be00542318015005600ec29c803f04be001c0078ed71906314c1a4813a807f00ac01d8033002a097c29c8001000e3b5c80582c908c61134007805b007e06ac43583f51895016e6278c7f1bba04ea01dc0330056005401d845f154900ee00a803b089a2a8201dc03b153a0004003803f07ce3b5c547403fa3be04fa01dc107000d00ce003802b002a402c76b807500662a3c045805d08a2115c0838443001e35dc1b38a9d1542428c1d5808e8067000401580071dae005408380331ec608ac22883488067001c0158ed7006608ac7b140338526005422b800f1aee110c8d382308057005422680690056000409790fd0066007458e403380d20404015c089005601a40d38001002a00cc0ff82931f2234bc0e780930baa18f4747803b1eee01ca019c07500d2000400a803f00b900ae0348001002a00ac03a803301160174221803f954211fc3e44033805601a40d38001011200540ff8293013600cc0e08ecf012618f401d803f00e500ae046801d000201a400a805b005611340348001154a0554550408d80d204bc000801d190607944b190f4811701d454f40698116001c0088069042e00540128069013e312c044829f153a02340ff81c0813f000404f902b07ce3d8c81c409f80d2085c0128014811701a40008217002a2604045824d1ec60094490408b800218f40498d8b126d01a6034808b13060054000809b130a00744c480b108fe0ff442489688137113400a408b80d200ac045809188c60052045c00f0116005422f800f000202441498aa5150206fc5514091801e0004048809b154a2a045518a8f06b2138c1bb409b811207fc04d81c118a5026e0ff80010112005405c81c1089a313a048d1c50029022e0008c8b153e30642728293011611cc646847b091d022e00a8007050e05cc7cd4089811602243a8812f0f9e005400e87f503ca0304058408b82060052044c1a70f9e1d4400a845f000e000400a83db0fde02243f8817323b9) (q (ReplayFast.packedGroup 6 0x34fc006402f8a0a0032015c503001900a600d810c804f09bc0064015801a118c006844d00463944723804f1b4e06040c38e0d06aa39440278da7031638b4005802702d61634756801501b237cc6ed838f0185009e72880271c8e013c0238da7006a3902013c017004500560068df31ca203346ed84630029008e004809c80430974006401d88c6003200dc04b0019006600c801b1b620124730401b808e014c6da40199cba36bc0278e5a802f113400640139ce639dc0278dbe8023117c006c01300220034004800107ae006c00c828f002d00460178010802700bc009401789c6445c00e851c801b015c0104009801a00241bc80170741003631e8125004e049476b803b00121154751800d005203dc1b3845500460052014c12500121154006802306ce3b5c01d8379070200540c6836308460ab474e40159be639440678eaf1b4d003602b81251dae11547518447007d00262308055024a3a8c1bc863d012600541d18009089e00ac02b800301ae00f4020800c802b113c1d1800306f23cbc0928009005618f404980551d4600e401480370322018c019400d801a018c00a40578212012c013400f85fe003a029c2fd001d0146180800e809f0c0c007404d860e003a024c309001d011e17d800e808b0c2c00740438766003a020cf2f03210026004805e807b0024090403b80121f6a01cc00903b100de00481a4806700240bd402b80120842014c0090291009e00480e0804700240a54021801230b200fc0090785006e0048c12803300245b64015801226aa009c009189100460048b04801b28ec004c00d0012008401340098012051c32d85b1001a000c120807701f500360068455001100360008009003202140a981411d0a04a40fb800d004e051c32d85b100060f5c0e88015003613cc008807700262c047c78b06802300440018a1b13aa24240a68a088037006c26a4015810a04a40fb800d004e051c32d85b10022000c01981510bee286c501801513a9006e094818500cd006604281f70006047c04a4015804e051c330853f0ade003c2238015017e012200ac1470cb616c40018012801b116c004c001002200240a386591d1e196c2e0800d00060f5c5b28afd13fe005461b40118032006c008801f0502051c32d85b10006015c021401f8002004414f8d928023007c007801b04ae04240a3865b0b6208d400c829f0006037c03681290236042c00883bd1b9a38940c38175030636a4005909f1c5e01ec196806e8043116c01e401b804e006c00fc45b021200f200dc02708b600348464019801a006c01381f700aa3cf400f80210212329c27f86591d1e16e44528023003200a47ec8f4d1ff500a600687c08047003486980fd1555008600681f71161007e00d802703ee0034085826b00a648ec7ee401b8036041401b801b0216051c32d85b10006018200dc1f700b100660068fa8802309cc7a582ea801b00bc00680110042104c027401181be04a4335800301be04a40068021028e196c312810e801b03bc0ae81470cb6189400684d303fa082c0088115140500460a3865b0b623d52006c0230022104c0a3802907e2196c31c8625001a03ac00c8051003e34e423d801b0a8a42841a0809880531964747865b0c720034209801900220144014847b00721512014c02916d1008e00f81470cb6189468481290c2e28240a3865b0c4a34e41648b07028e196c2d892028023008c00680ef002200ac225803b16de2d7c5b38f490cb23a3c5b4800107d2238201dc173019500ae077802308262dac0278020804700ac0118b068057008c0158c470896345c61f402b8046000c50440239e921964747865b0c4a104c0068019004600a41ff8d391a120b2409480df028643d426c911113f900a66078c2921822c02011cf490cca162c01190711601008e7a486591d1e196c2e085b10c4a003469c8d09059204a406f8143004635442258001099a0e147c7809315fe3d5c50040239606005450d401f96022da48df8c4280272bfc7a58a00801b0034010801304ae0202009c00d003e00840a3865b0c4a19640018013143626a426c802307fe34e41649111127d008e00f89a30027007c00989a5004624f2009c00d003e00840a386610a7e00a425080130cb616c4312865907fe34e423d82c912863d5c04991110ca202a2014c013001a008400f81470cb616c431280291eae024c011820f1349008e009800d0042051c32d85b11e9604cc00f8f5704ae17043128659046a104c26c802b0082008c01d4041828e196c31c847b210e00e685083c7000100a60068021003e051c32d86390c4a0a7c4a1893d1a12461c834901c804705b4005806f033e178c04180468027003401082570006007c48a8013122205b40058903140600840a386610a7e196c31c8235053e41548c3804d2039007e0068021028e196c31c85c10c4a3c1400f80230006095c501810f1a7211ec23e8479026204ac3678a3502da002c4e88d4d243606542c48335056a00e4078832b0412038c13d4023801a00840a3865b1e0a01e200fc00d0042051c32d8f0500f200340018021028e198429f84a3094201fc32d8f050c72189414f8a03021e488c8924015a1a235e41e48000801b007c00680150052028a00fc5df002b00540178946802b003400a8029003e051c332858b001a008c4d48ebf001a) (ReplayFast.packedGroup 4 0x1e001c00e8003002e008c004801b007600040058043002200da001c00d003a005c011800300020e1c00a80050166004a00ace651cd20f447034013803e18342b38013009e398c6fc849f1bc1004e6db8d95093e3642001c0170046000c7578018800b001401a400d802e00f405e400581ba0012001c1730006003400980f5000a00bc21185148027001406d836b007200a2005c00b1cdd000e002802f000605cc0158fb700660852008c0270009003e0108004801703441e88e08800b0074008836b0026032400e8017002a00940c381810016003c7078df5022200141798389018a38e2002c01700221254002400f802a005c0088495003a003c00b80250302002c0c5801301b20324011804703aa011c6f88e4b1bb238ac11c8343009100960128da9009a01447218ea51c9100960168045001e368c7528da4802700240258039000600940258017003a0bcc0008013006a00c2009c041002600fc01d404b803a00441b5404980fe04da023ce33001e38e2020c047008201140078db0808f36cc72f804f1ccd01066da80511cc1004e00980411b7a003c6e04041808a014473a403f87c60fa47fb403d80120bd200dc01b014d0036228800c804b0094006403b803610f201cd1b7001900de00d84368067))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24174 : (runProg 6 (evenMask 217) (s24174,get4 s24174 0) p24174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h79 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s24174 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1242 57),(R Z5368 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2515 57),Z5705,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3690,(R (R Z7322 u28 28) u77 77),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4978 u93 93) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1542 126),(R (R Z5456 u102 102) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2831,(R (R Z5819 u109 109) u117 117),Z2831,Z2831⟩,(R Z4017 u109 109)⟩,⟨⟨(R u80 (R u79 Z791 79) 80),Z5193,(R u80 (R u79 Z791 79) 80),(R u80 (R u79 Z791 79) 80)⟩,⟨Z1825,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1825,Z1825⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6160 u111 111),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4523 u102 102) u109 109)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5285 u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5625 u109 109),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3491,(R Z6680 u111 111),Z3491,Z3491⟩,Z4807⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4903 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5396 u109 109) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2596,(R (R Z5730 u102 102) u109 109),Z2596,Z2596⟩,⟨Z3763,(R Z7596 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R Z465 u42 42),Z4997,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5483 u109 109),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5835 u109 109),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5214 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1857,Z1857⟩,⟨(R u126 Z3302 126),(R (R Z6260 u77 77) u95 95),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4643 u109 109)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5306 u127 127),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R (R Z2237 u75 75) u108 108) u111 111),(R Z5643 u117 117),(R (R (R Z2237 u75 75) u108 108) u111 111),(R (R (R Z2237 u75 75) u108 108) u111 111)⟩,⟨Z3530,(R (R Z6839 u28 28) u95 95),Z3530,Z3530⟩,(R (R Z4825 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4940,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1365 u28 28),(R (R Z5420 u93 93) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u116 Z2693 116),(R (R Z5747 u102 102) u117 117),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3823,(R Z7743 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R Z515 u15 15),Z5023,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1694 65),Z5500,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2946 57),(R Z5857 u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4267⟩,⟨⟨(R u84 Z894 84),(R Z5233 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1986 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3337,(R Z6428 u101 101),Z3337,Z3337⟩,Z4742⟩,⟨⟨Z1124,(R Z5327 u93 93),Z1124,Z1124⟩,⟨(R Z2264 u42 42),(R Z5660 u102 102),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3591,(R (R Z6878 u108 108) u111 111),Z3591,Z3591⟩,Z4843⟩⟩,⟨⟨⟨Z268,Z4961,Z268,Z268⟩,⟨(R u84 Z1431 84),Z5438,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z5800,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3862,(R (R Z7778 u95 95) u108 108),Z3862,Z3862⟩⟩,⟨⟨Z609,Z5040,Z609,Z609⟩,⟨Z1765,(R Z5519 u93 93),Z1765,Z1765⟩,⟨(R u57 Z3029 57),(R Z5968 u77 77),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4387 u93 93)⟩,⟨⟨Z932,(R Z5254 u117 117),Z932,Z932⟩,⟨Z2052,(R (R Z5600 u102 102) u109 109),Z2052,Z2052⟩,⟨Z3388,(R (R Z6536 u28 28) u95 95),Z3388,Z3388⟩,Z4787⟩,⟨⟨Z1191,(R Z5348 u117 117),Z1191,Z1191⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5685 u109 109),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3632,(R Z7138 u95 95),Z3632,Z3632⟩,Z4869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4890 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u57 Z1254 57),(R (R Z5372 u102 102) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2541 121),(R Z5718 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,(R (R Z7379 u77 77) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z398 1),(R Z4983 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1547 u93 93),(R (R Z5460 u102 102) u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2837,(R Z5823 u109 109),Z2837,Z2837⟩,Z4055⟩,⟨⟨(R u80 Z800 80),(R Z5197 u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1833,(R (R Z5551 u93 93) u109 109),Z1833,Z1833⟩,⟨(R u126 Z3195 126),(R Z6192 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4535 u102 102)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5289 u109 109),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2189,(R Z5629 u109 109),Z2189,Z2189⟩,⟨Z3500,Z6717,Z3500,Z3500⟩,Z4811⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4928,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1331,Z5401,Z1331,Z1331⟩,⟨Z2613,(R (R Z5734 u102 102) u117 117),Z2613,Z2613⟩,⟨Z3780,(R Z7659 u95 95),Z3780,Z3780⟩⟩,⟨⟨Z478,(R Z5001 u127 127),Z478,Z478⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5487 u109 109) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2911 116),Z5840,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4199 u93 93)⟩,⟨⟨Z864,Z5219,Z864,Z864⟩,⟨Z1879,(R Z5569 u93 93),Z1879,Z1879⟩,⟨(R u126 Z3306 126),(R (R Z6284 u77 77) u111 111),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4671 u127 127)⟩,⟨⟨Z1077,(R Z5311 u127 127),Z1077,Z1077⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z5647 u117 117),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3546,(R (R Z6844 u28 28) u108 108),Z3546,Z3546⟩,(R Z4830 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4945,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1391 u75 75),(R Z5425 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u116 Z2697 116),(R (R Z5752 u102 102) u127 127),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3828,(R (R Z7750 u28 28) u108 108),Z3828,Z3828⟩⟩,⟨⟨Z546,(R Z5028 u127 127),Z546,Z546⟩,⟨Z1712,(R (R Z5505 u117 117) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2956 121),(R Z5861 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4287⟩,⟨⟨(R u84 Z901 84),Z5238,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1993 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,(R Z6456 u28 28),Z3352,Z3352⟩,(R Z4747 u117 117)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5332 u93 93) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2299 46),Z5673,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3596,(R (R Z6926 u77 77) u101 101),Z3596,Z3596⟩,Z4847⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4965 u127 127),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u84 Z1435 84),(R Z5442 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5804,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3868,(R (R (R Z7791 u95 95) u108 108) u111 111),Z3868,Z3868⟩⟩,⟨⟨(R Z625 u15 15),Z5044,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1799,(R Z5525 u93 93),Z1799,Z1799⟩,⟨(R u57 Z3033 57),(R Z5992 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R Z942 u20 20),(R (R Z5260 u102 102) u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z5604 u102 102) u117 117),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3424,(R Z6568 u28 28),Z3424,Z3424⟩,Z4792⟩,⟨⟨Z1202,Z5354,Z1202,Z1202⟩,⟨Z2413,(R Z5689 u117 117),Z2413,Z2413⟩,⟨Z3641,(R Z7204 u75 75),Z3641,Z3641⟩,Z4873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4894 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1276 121),Z5385,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2556 u117 117),(R Z5722 u102 102),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3732,(R Z7538 u95 95),Z3732,Z3732⟩⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R Z4987 u117 117),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨Z1558,Z5474,Z1558,Z1558⟩,⟨Z2851,(R (R Z5827 u109 109) u127 127),Z2851,Z2851⟩,Z4087⟩,⟨⟨(R u1 Z814 1),Z5203,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1843 u52 52),(R Z5556 u93 93),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z3203 126),(R Z6216 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4551 u102 102) u127 127)⟩,⟨⟨Z1023,Z5295,Z1023,Z1023⟩,⟨Z2204,(R Z5634 u117 117),Z2204,Z2204⟩,⟨Z3506,(R Z6739 u95 95),Z3506,Z3506⟩,(R (R Z4815 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4932,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1339 u122 122),(R Z5407 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2637 u52 52),(R Z5738 u102 102),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3786,(R Z7704 u95 95),Z3786,Z3786⟩⟩,⟨⟨(R u106 Z482 106),(R Z5006 u102 102),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1659,Z5491,Z1659,Z1659⟩,⟨Z2920,(R Z5846 u127 127),Z2920,Z2920⟩,(R Z4223 u109 109)⟩,⟨⟨Z883,(R Z5223 u93 93),Z883,Z883⟩,⟨(R u46 Z1926 46),(R (R Z5573 u93 93) u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3319,Z6360,Z3319,Z3319⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5315,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2250,(R Z5651 u127 127),Z2250,Z2250⟩,⟨Z3564,(R Z6849 u95 95),Z3564,Z3564⟩,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4952 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1422 84),(R Z5429 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u116 Z2703 116),(R (R Z5792 u109 109) u117 117),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3833,(R (R Z7759 u28 28) u108 108),Z3833,Z3833⟩⟩,⟨⟨Z561,(R (R Z5032 u109 109) u117 117),Z561,Z561⟩,⟨Z1728,(R Z5509 u93 93),Z1728,Z1728⟩,⟨(R u121 Z2961 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u84 Z905 84),Z5245,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2030,Z5591,Z2030,Z2030⟩,⟨Z3359,(R Z6480 u108 108),Z3359,Z3359⟩,(R Z4776 u109 109)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5339 u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,Z5677,Z2310,Z2310⟩,⟨Z3611,(R (R Z7043 u28 28) u75 75),Z3611,Z3611⟩,(R Z4852 u102 102)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4970 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1443,Z5447,Z1443,Z1443⟩,⟨(R u126 Z2809 126),(R Z5810 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3882,(R Z7823 u108 108),Z3882,Z3882⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z5048,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1815 u67 67),(R Z5529 u93 93),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 Z3058 121),(R Z6016 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4453 u117 117)⟩,⟨⟨(R u84 Z997 84),(R (R Z5264 u102 102) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2095 57),(R Z5617 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3430,(R (R Z6588 u95 95) u108 108),Z3430,Z3430⟩,(R Z4798 u127 127)⟩,⟨⟨(R Z1207 u20 20),Z5358,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2454,(R Z5694 u117 117),Z2454,Z2454⟩,⟨Z3649,(R (R Z7250 u28 28) u75 75),Z3649,Z3649⟩,(R Z4877 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4899 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1296,(R Z5392 u109 109),Z1296,Z1296⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5726 u102 102) u109 109),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3750,(R (R Z7591 u28 28) u101 101),Z3750,Z3750⟩⟩,⟨⟨Z446,Z4993,Z446,Z446⟩,⟨(R Z1574 u15 15),Z5478,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z5831 u109 109) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4099⟩,⟨⟨(R u1 Z825 1),Z5209,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1850 116),(R (R Z5561 u93 93) u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6244 u77 77),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4627 u109 109)⟩,⟨⟨Z1044,Z5301,Z1044,Z1044⟩,⟨Z2213,(R Z5639 u117 117),Z2213,Z2213⟩,⟨Z3522,Z6794,Z3522,Z3522⟩,(R Z4820 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4936 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1358,(R Z5416 u127 127),Z1358,Z1358⟩,⟨(R u116 Z2645 116),(R (R Z5743 u102 102) u117 117),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3803,(R (R (R Z7737 u28 28) u95 95) u108 108),Z3803,Z3803⟩⟩,⟨⟨Z487,(R Z5010 u102 102),Z487,Z487⟩,⟨(R u1 Z1672 1),(R Z5495 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2928,(R Z5852 u127 127),Z2928,Z2928⟩,(R Z4249 u127 127)⟩,⟨⟨(R Z887 u20 20),(R Z5228 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u46 Z1935 46),(R (R Z5577 u93 93) u117 117),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3326,Z6404,Z3326,Z3326⟩,Z4735⟩,⟨⟨Z1112,Z5320,Z1112,Z1112⟩,⟨Z2260,(R Z5656 u102 102),Z2260,Z2260⟩,⟨Z3572,(R Z6855 u95 95),Z3572,Z3572⟩,(R Z4838 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4957,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1427,Z5434,Z1427,Z1427⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5796,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3858,(R (R Z7767 u28 28) u111 111),Z3858,Z3858⟩⟩,⟨⟨(R u80 Z583 80),Z5036,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u106 Z1752 106),(R Z5514 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 Z3019 57),(R (R Z5870 u117 117) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4359⟩,⟨⟨Z909,(R Z5250 u109 109),Z909,Z909⟩,⟨Z2042,Z5595,Z2042,Z2042⟩,⟨Z3382,(R Z6500 u95 95),Z3382,Z3382⟩,Z4782⟩,⟨⟨(R u7 Z1149 7),(R Z5344 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5681 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3616,(R Z7130 u28 28),Z3616,Z3616⟩,(R Z4856 u102 102)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4974 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5451,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2826,(R Z5815 u127 127),Z2826,Z2826⟩,Z3983⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R Z5053 u117 117) u127 127),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨Z1819,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1819,Z1819⟩,⟨Z3071,Z6052,Z3071,Z3071⟩,(R Z4467 u127 127)⟩,⟨⟨(R u84 Z1002 84),Z5280,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5621 u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3447,(R Z6656 u101 101),Z3447,Z3447⟩,(R Z4802 u102 102)⟩,⟨⟨(R u84 Z1226 84),(R Z5364 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u80 Z2500 80),Z5699,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3661,(R (R Z7258 u75 75) u95 95),Z3661,Z3661⟩,(R (R Z4882 u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4887,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1244 57),(R (R Z5369 u102 102) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2516 57),(R Z5706 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3691,(R (R Z7337 u77 77) u101 101),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z392 1),Z4979,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1544 126),(R Z5457 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2833,(R Z5820 u109 109),Z2833,Z2833⟩,Z4027⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R Z5194 u93 93),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z1827,(R (R Z5539 u93 93) u102 102),Z1827,Z1827⟩,⟨(R u116 Z3106 116),(R (R Z6172 u75 75) u77 77),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4525 u102 102)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5286 u109 109),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5626 u109 109),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3493,(R (R Z6692 u108 108) u111 111),Z3493,Z3493⟩,Z4808⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4922,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1317,Z5397,Z1317,Z1317⟩,⟨(R u116 Z2598 116),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3775,(R Z7604 u95 95),Z3775,Z3775⟩⟩,⟨⟨(R u106 Z470 106),(R Z4998 u117 117),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5484 u109 109) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5836 u109 109) u127 127),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4191⟩,⟨⟨(R u65 Z854 65),Z5215,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1860 116),(R Z5566 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z3303 126),(R (R Z6272 u77 77) u101 101),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4645 u109 109) u127 127)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5307 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R (R Z2238 u75 75) u108 108) u111 111),Z5644,(R (R (R Z2238 u75 75) u108 108) u111 111),(R (R (R Z2238 u75 75) u108 108) u111 111)⟩,⟨Z3531,(R Z6840 u28 28),Z3531,Z3531⟩,Z4826⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4941 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1388 u75 75) u95 95),(R Z5422 u93 93),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R u116 Z2694 116),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3824,(R (R Z7744 u28 28) u108 108),Z3824,Z3824⟩⟩,⟨⟨Z517,Z5024,Z517,Z517⟩,⟨(R u65 Z1695 65),Z5501,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2947 57),(R Z5858 u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4271 u102 102)⟩,⟨⟨Z895,(R (R Z5234 u93 93) u127 127),Z895,Z895⟩,⟨(R u7 Z1987 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3339,(R Z6440 u111 111),Z3339,Z3339⟩,(R Z4743 u109 109)⟩,⟨⟨Z1125,(R Z5328 u93 93),Z1125,Z1125⟩,⟨(R Z2265 u42 42),(R Z5661 u102 102),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3593,(R Z6903 u75 75),Z3593,Z3593⟩,Z4844⟩⟩,⟨⟨⟨Z269,(R Z4962 u117 117),Z269,Z269⟩,⟨Z1432,(R Z5439 u117 117),Z1432,Z1432⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5801 u127 127),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3863,(R (R Z7779 u95 95) u111 111),Z3863,Z3863⟩⟩,⟨⟨Z618,(R Z5041 u127 127),Z618,Z618⟩,⟨Z1773,(R (R Z5520 u93 93) u127 127),Z1773,Z1773⟩,⟨(R u57 Z3030 57),Z5976,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4399 u93 93)⟩,⟨⟨Z935,Z5256,Z935,Z935⟩,⟨Z2053,(R Z5601 u102 102),Z2053,Z2053⟩,⟨Z3412,(R (R Z6548 u28 28) u101 101),Z3412,Z3412⟩,(R Z4788 u102 102)⟩,⟨⟨Z1196,Z5349,Z1196,Z1196⟩,⟨Z2402,(R (R Z5686 u109 109) u127 127),Z2402,Z2402⟩,⟨Z3633,(R (R Z7141 u95 95) u108 108),Z3633,Z3633⟩,Z4870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4891,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1265 121),(R Z5382 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2542 121),(R Z5719 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3719,(R Z7491 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z401 1),Z4984,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1554,(R Z5461 u102 102),Z1554,Z1554⟩,⟨Z2838,(R (R Z5824 u109 109) u117 117),Z2838,Z2838⟩,Z4059⟩,⟨⟨(R u80 Z803 80),Z5199,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1836,(R Z5553 u93 93),Z1836,Z1836⟩,⟨(R u126 Z3197 126),(R (R Z6200 u75 75) u95 95),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4539 u102 102) u117 117)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5290 u109 109),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2194,(R Z5630 u109 109),Z2194,Z2194⟩,⟨Z3501,Z6719,Z3501,Z3501⟩,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4929 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1336 u122 122),(R Z5402 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2632,(R Z5735 u102 102),Z2632,Z2632⟩,⟨Z3782,(R Z7690 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u106 Z479 106),(R Z5003 u102 102),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u80 Z1649 80),Z5488,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2914,Z5841,Z2914,Z2914⟩,Z4207⟩,⟨⟨Z871,Z5220,Z871,Z871⟩,⟨Z1893,(R Z5570 u93 93),Z1893,Z1893⟩,⟨(R Z3315 u127 127),(R Z6292 u77 77),(R Z3315 u127 127),(R Z3315 u127 127)⟩,(R Z4679 u117 117)⟩,⟨⟨Z1079,(R Z5312 u127 127),Z1079,Z1079⟩,⟨Z2247,(R Z5648 u117 117),Z2247,Z2247⟩,⟨Z3547,(R (R Z6845 u28 28) u111 111),Z3547,Z3547⟩,Z4831⟩⟩,⟨⟨⟨Z141,Z4946,Z141,Z141⟩,⟨(R (R Z1392 u75 75) u95 95),(R Z5426 u93 93),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5789 u109 109),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3829,(R Z7753 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z548,(R Z5029 u109 109),Z548,Z548⟩,⟨Z1715,Z5506,Z1715,Z1715⟩,⟨(R u121 Z2957 121),(R Z5862 u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4291⟩,⟨⟨(R u84 Z902 84),(R Z5239 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1995 7),(R Z5587 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,(R Z6460 u95 95),Z3353,Z3353⟩,Z4768⟩,⟨⟨(R u7 Z1137 7),(R Z5333 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2300 46),Z5674,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3606,(R Z6961 u28 28),Z3606,Z3606⟩,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4966 u93 93),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u84 Z1437 84),(R Z5443 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5806 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3875,(R (R Z7793 u95 95) u108 108),Z3875,Z3875⟩⟩,⟨⟨Z652,Z5045,Z652,Z652⟩,⟨Z1805,(R Z5526 u93 93),Z1805,Z1805⟩,⟨(R u57 Z3034 57),(R Z5996 u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4427 u102 102)⟩,⟨⟨(R u84 Z945 84),(R Z5261 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5605 u102 102),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z3425,(R Z6576 u95 95),Z3425,Z3425⟩,Z4793⟩,⟨⟨(R Z1203 u20 20),(R Z5355 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2418,Z5691,Z2418,Z2418⟩,⟨Z3642,(R (R Z7217 u28 28) u75 75),Z3642,Z3642⟩,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4895,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1277 121),Z5387,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2560,(R Z5723 u102 102),Z2560,Z2560⟩,⟨Z3739,(R Z7578 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z440,Z4988,Z440,Z440⟩,⟨Z1560,Z5475,Z1560,Z1560⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z5828 u109 109) u117 117),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4091 u109 109)⟩,⟨⟨(R u1 Z817 1),Z5205,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,(R (R Z5558 u93 93) u127 127),Z1845,Z1845⟩,⟨(R u126 Z3208 126),(R (R Z6224 u75 75) u111 111),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4589 u109 109)⟩,⟨⟨Z1028,(R Z5297 u127 127),Z1028,Z1028⟩,⟨Z2207,Z5636,Z2207,Z2207⟩,⟨Z3517,(R (R Z6754 u28 28) u75 75),Z3517,Z3517⟩,(R Z4817 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4933 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1340 u122 122),Z5409,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2638 u52 52),(R (R Z5739 u102 102) u117 117),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3787,(R (R Z7734 u28 28) u95 95),Z3787,Z3787⟩⟩,⟨⟨(R u106 Z484 106),(R Z5007 u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2921 116),(R Z5847 u117 117),(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4227⟩,⟨⟨Z884,(R (R Z5224 u93 93) u102 102),Z884,Z884⟩,⟨Z1928,(R Z5574 u93 93),Z1928,Z1928⟩,⟨Z3321,(R Z6364 u28 28),Z3321,Z3321⟩,(R Z4727 u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5316 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2251,(R Z5652 u127 127),Z2251,Z2251⟩,⟨Z3566,(R Z6851 u95 95),Z3566,Z3566⟩,Z4835⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4953,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1423,(R (R Z5430 u93 93) u127 127),Z1423,Z1423⟩,⟨(R u116 Z2704 116),(R Z5793 u109 109),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3835,(R (R Z7760 u28 28) u111 111),Z3835,Z3835⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5033 u109 109),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1734 u42 42),(R (R Z5510 u93 93) u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z2963 121),Z5866,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4321⟩,⟨⟨(R u84 Z906 84),(R Z5246 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2033,Z5592,Z2033,Z2033⟩,⟨Z3373,(R Z6484 u111 111),Z3373,Z3373⟩,Z4778⟩,⟨⟨(R u7 Z1145 7),Z5340,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2321 u61 61),Z5678,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3613,(R (R Z7044 u75 75) u95 95),Z3613,Z3613⟩,(R Z4853 u102 102)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4971 u93 93) u109 109),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1461,Z5448,Z1461,Z1461⟩,⟨(R u126 Z2813 126),(R Z5811 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3883,(R Z7824 u111 111),Z3883,Z3883⟩⟩,⟨⟨(R u80 Z689 80),(R Z5050 u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5530 u93 93),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z3059 121),(R Z6020 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4455 u117 117)⟩,⟨⟨(R u84 Z998 84),(R (R Z5267 u102 102) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2097 57),Z5618,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3437,(R (R Z6592 u95 95) u111 111),Z3437,Z3437⟩,(R Z4799 u93 93)⟩,⟨⟨(R u84 Z1219 84),Z5360,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2455 46),Z5696,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3651,(R (R Z7252 u28 28) u75 75),Z3651,Z3651⟩,(R (R Z4879 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4900 u117 117) u127 127),Z35,Z35⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5393 u109 109) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5727 u102 102) u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3752,(R Z7592 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z452,(R Z4994 u109 109),Z452,Z452⟩,⟨(R Z1578 u15 15),(R Z5480 u127 127),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R Z5832 u109 109) u117 117),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4111⟩,⟨⟨(R u65 Z843 65),Z5210,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1851,Z1851⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6248 u77 77),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4631 u109 109)⟩,⟨⟨Z1046,(R Z5302 u127 127),Z1046,Z1046⟩,⟨Z2214,Z5640,Z2214,Z2214⟩,⟨Z3524,Z6795,Z3524,Z3524⟩,(R Z4821 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4937,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1361,(R Z5417 u127 127),Z1361,Z1361⟩,⟨(R u116 Z2646 116),(R Z5744 u102 102),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3805,(R (R (R Z7738 u28 28) u95 95) u111 111),Z3805,Z3805⟩⟩,⟨⟨Z503,(R (R Z5011 u102 102) u127 127),Z503,Z503⟩,⟨(R u1 Z1677 1),Z5496,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2939 57),(R Z5853 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4251 u127 127)⟩,⟨⟨(R Z890 u20 20),(R Z5230 u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1937,(R Z5578 u93 93),Z1937,Z1937⟩,⟨Z3327,Z6408,Z3327,Z3327⟩,(R Z4737 u93 93)⟩,⟨⟨Z1114,Z5321,Z1114,Z1114⟩,⟨Z2261,(R Z5657 u102 102),Z2261,Z2261⟩,⟨Z3575,(R Z6865 u108 108),Z3575,Z3575⟩,Z4840⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4958 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1428 84),(R Z5435 u109 109),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z5797,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3859,(R Z7769 u95 95),Z3859,Z3859⟩⟩,⟨⟨(R u80 Z584 80),Z5037,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u106 Z1753 106),(R Z5515 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u57 Z3020 57),(R (R Z5871 u117 117) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4367 u127 127)⟩,⟨⟨Z910,Z5251,Z910,Z910⟩,⟨Z2044,Z5596,Z2044,Z2044⟩,⟨Z3384,Z6508,Z3384,Z3384⟩,(R Z4783 u127 127)⟩,⟨⟨Z1182,Z5345,Z1182,Z1182⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5682 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3617,(R Z7132 u28 28),Z3617,Z3617⟩,(R Z4857 u102 102)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4975 u93 93) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5452,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2827,(R Z5816 u127 127),Z2827,Z2827⟩,Z3991⟩,⟨⟨(R u80 (R u79 Z787 79) 80),Z5054,(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨Z1820,(R (R Z5535 u93 93) u102 102),Z1820,Z1820⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6056,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4477⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5281 u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5622,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3454,(R (R Z6660 u101 101) u108 108),Z3454,Z3454⟩,Z4804⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R (R Z5365 u102 102) u109 109),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u111 111),(R Z5701 u127 127),(R (R (R Z2501 u108 108) u110 110) u111 111),(R (R (R Z2501 u108 108) u110 110) u111 111)⟩,⟨Z3663,(R (R (R Z7261 u75 75) u95 95) u108 108),Z3663,Z3663⟩,Z4883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4888 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1245 57),(R Z5370 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2518 57),(R Z5707 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,(R (R (R Z7356 u28 28) u77 77) u101 101),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z395 1),(R Z4980 u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u126 Z1545 126),(R Z5458 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2834,(R Z5821 u109 109),Z2834,Z2834⟩,Z4039⟩,⟨⟨(R u80 Z796 80),Z5195,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1829,(R (R Z5540 u93 93) u102 102),Z1829,Z1829⟩,⟨(R u116 Z3115 116),(R Z6184 u75 75),(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z4527 u102 102)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5287 u109 109),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5627 u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3495,(R Z6700 u108 108),Z3495,Z3495⟩,(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4925,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1320,Z5398,Z1320,Z1320⟩,⟨(R u116 Z2602 116),(R Z5732 u102 102),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3776,(R (R Z7648 u28 28) u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u106 Z473 106),Z4999,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5485 u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5837 u109 109) u127 127),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4195⟩,⟨⟨(R u65 Z856 65),Z5216,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1863 116),(R Z5567 u93 93),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z3304 126),(R Z6276 u77 77),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5309 u117 117) u127 127),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R Z2239 u75 75) u108 108),Z5645,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3534,(R Z6841 u28 28),Z3534,Z3534⟩,(R Z4827 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1389 u95 95),(R (R Z5423 u93 93) u109 109),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u116 Z2695 116),(R Z5750 u102 102),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3826,(R Z7747 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R Z518 u15 15),(R Z5025 u117 117),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u65 Z1700 65),(R Z5502 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5859 u117 117) u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4277⟩,⟨⟨Z897,Z5235,Z897,Z897⟩,⟨(R u7 Z1990 7),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3341,Z6448,Z3341,Z3341⟩,Z4745⟩,⟨⟨Z1128,(R (R Z5329 u93 93) u102 102),Z1128,Z1128⟩,⟨(R u46 Z2296 46),(R (R Z5662 u102 102) u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3594,(R Z6905 u75 75),Z3594,Z3594⟩,(R Z4845 u117 117)⟩⟩,⟨⟨⟨Z270,Z4963,Z270,Z270⟩,⟨Z1433,Z5440,Z1433,Z1433⟩,⟨(R u116 Z2713 116),Z5802,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3864,(R (R (R Z7783 u95 95) u101 101) u108 108),Z3864,Z3864⟩⟩,⟨⟨(R Z620 u15 15),Z5042,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1787,(R (R Z5521 u93 93) u102 102),Z1787,Z1787⟩,⟨(R u57 Z3031 57),Z5980,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R Z938 u20 20),(R Z5257 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2073,(R Z5602 u102 102),Z2073,Z2073⟩,⟨Z3417,(R (R Z6556 u28 28) u108 108),Z3417,Z3417⟩,Z4790⟩,⟨⟨Z1197,(R Z5351 u127 127),Z1197,Z1197⟩,⟨Z2404,Z5687,Z2404,Z2404⟩,⟨Z3635,(R (R (R Z7184 u75 75) u77 77) u108 108),Z3635,Z3635⟩,Z4871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4892,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1270 121),Z5383,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2547 121),(R Z5720 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3725,(R Z7526 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z405 1),Z4985,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1555,(R (R Z5463 u102 102) u127 127),Z1555,Z1555⟩,⟨Z2839,(R Z5825 u109 109),Z2839,Z2839⟩,(R Z4067 u93 93)⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R Z5200 u109 109),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨(R Z1839 u52 52),(R Z5554 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z3199 126),(R Z6208 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4543 u102 102)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5291 u109 109) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2196,(R (R Z5631 u109 109) u127 127),Z2196,Z2196⟩,⟨Z3503,Z6720,Z3503,Z3503⟩,(R Z4813 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4930,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1337 u122 122),Z5403,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2634 u52 52),(R Z5736 u102 102),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3783,(R Z7692 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z480,(R (R Z5004 u102 102) u109 109),Z480,Z480⟩,⟨(R u80 Z1651 80),Z5489,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2916 116),(R Z5842 u127 127),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4211 u102 102)⟩,⟨⟨Z873,(R Z5221 u127 127),Z873,Z873⟩,⟨Z1895,(R (R Z5571 u93 93) u127 127),Z1895,Z1895⟩,⟨Z3317,Z6352,Z3317,Z3317⟩,Z4683⟩,⟨⟨Z1082,(R Z5313 u93 93),Z1082,Z1082⟩,⟨Z2248,(R (R Z5649 u117 117) u127 127),Z2248,Z2248⟩,⟨Z3550,(R Z6847 u28 28),Z3550,Z3550⟩,Z4832⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4949,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1393 u75 75) u95 95),(R (R Z5427 u93 93) u117 117),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5790 u109 109),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3830,(R (R (R Z7755 u28 28) u101 101) u108 108),Z3830,Z3830⟩⟩,⟨⟨Z550,(R Z5030 u109 109),Z550,Z550⟩,⟨Z1718,(R Z5507 u127 127),Z1718,Z1718⟩,⟨(R u121 Z2959 121),(R Z5863 u117 117),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4303⟩,⟨⟨(R u84 Z903 84),Z5242,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1996 7),Z5589,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,(R Z6472 u101 101),Z3355,Z3355⟩,Z4772⟩,⟨⟨(R u7 Z1139 7),(R Z5334 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2302 46),Z5675,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3609,(R (R Z6997 u28 28) u108 108),Z3609,Z3609⟩,(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4967 u93 93),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u84 Z1438 84),Z5445,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5807 u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3880,(R (R Z7812 u108 108) u111 111),Z3880,Z3880⟩⟩,⟨⟨(R u46 Z659 46),(R Z5046 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5527 u93 93),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u121 Z3047 121),(R Z6008 u101 101),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4447⟩,⟨⟨(R u84 Z952 84),(R Z5262 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z5606 u102 102),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z3427,(R (R Z6580 u95 95) u101 101),Z3427,Z3427⟩,Z4794⟩,⟨⟨(R Z1205 u20 20),Z5356,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2423 u15 15),(R Z5692 u127 127),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3644,(R Z7227 u75 75),Z3644,Z3644⟩,(R Z4875 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4897 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1282 u93 93),(R Z5390 u109 109),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2570,(R (R Z5724 u102 102) u127 127),Z2570,Z2570⟩,⟨Z3742,(R Z7589 u28 28),Z3742,Z3742⟩⟩,⟨⟨Z441,(R Z4990 u127 127),Z441,Z441⟩,⟨Z1566,Z5476,Z1566,Z1566⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z5829 u109 109),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4093⟩,⟨⟨(R u1 Z819 1),(R Z5207 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u116 Z1847 116),(R (R Z5559 u93 93) u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6232 u75 75),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,(R Z4619 u127 127)⟩,⟨⟨Z1032,(R Z5299 u117 117),Z1032,Z1032⟩,⟨Z2210,(R Z5637 u127 127),Z2210,Z2210⟩,⟨Z3519,(R (R Z6755 u75 75) u95 95),Z3519,Z3519⟩,(R (R Z4818 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4934,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,(R Z5411 u127 127),Z1341,Z1341⟩,⟨(R u116 Z2640 116),(R Z5741 u102 102),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3789,(R (R (R Z7735 u28 28) u95 95) u101 101),Z3789,Z3789⟩⟩,⟨⟨(R u106 Z485 106),(R (R Z5008 u102 102) u117 117),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u1 Z1666 1),(R Z5493 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2923 116),Z5850,(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4231⟩,⟨⟨(R Z885 u20 20),(R Z5226 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u46 Z1929 46),(R Z5575 u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3323,(R Z6368 u95 95),Z3323,Z3323⟩,(R Z4729 u127 127)⟩,⟨⟨Z1103,Z5318,Z1103,Z1103⟩,⟨Z2252,(R Z5654 u102 102),Z2252,Z2252⟩,⟨Z3568,(R (R Z6852 u95 95) u108 108),Z3568,Z3568⟩,Z4836⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4954,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1424,Z5431,Z1424,Z1424⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5794 u109 109),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3837,(R (R (R Z7763 u28 28) u108 108) u111 111),Z3837,Z3837⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5034 u109 109),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u106 Z1740 106),(R Z5512 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z5868 u127 127),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4323⟩,⟨⟨Z907,(R Z5247 u102 102),Z907,Z907⟩,⟨Z2036,Z5593,Z2036,Z2036⟩,⟨Z3378,Z6492,Z3378,Z3378⟩,Z4779⟩,⟨⟨(R u7 Z1146 7),(R Z5341 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5679 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3614,(R Z7097 u28 28),Z3614,Z3614⟩,(R Z4854 u102 102)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4972 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5449,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2816 126),(R Z5812 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3884,(R (R Z7827 u108 108) u111 111),Z3884,Z3884⟩⟩,⟨⟨(R u80 Z690 80),(R Z5051 u117 117),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5531 u93 93) u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z3060 121),Z6028,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4459⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5277 u109 109),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u57 Z2099 57),Z5619,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3443,(R Z6600 u95 95),Z3443,Z3443⟩,Z4800⟩,⟨⟨(R u84 Z1221 84),Z5361,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2456 46),(R Z5697 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3656,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3656,Z3656⟩,(R Z4880 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4901,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5394 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z5728 u102 102) u109 109) u117 117),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3754,(R (R Z7593 u28 28) u108 108),Z3754,Z3754⟩⟩,⟨⟨Z454,Z4995,Z454,Z454⟩,⟨(R Z1579 u15 15),(R Z5481 u109 109),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2878,(R (R Z5833 u109 109) u117 117),Z2878,Z2878⟩,Z4113⟩,⟨⟨(R u65 Z845 65),(R Z5211 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1854 116),(R (R Z5563 u93 93) u109 109),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6252 u77 77),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z1049,(R Z5303 u117 117),Z1049,Z1049⟩,⟨Z2215,Z5641,Z2215,Z2215⟩,⟨Z3527,(R Z6808 u28 28),Z3527,Z3527⟩,(R (R Z4822 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4938 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1363 u28 28),(R Z5418 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u116 Z2647 116),(R Z5745 u102 102),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3806,(R (R Z7740 u28 28) u95 95),Z3806,Z3806⟩⟩,⟨⟨Z509,(R Z5021 u109 109),Z509,Z509⟩,⟨(R u1 Z1678 1),(R Z5498 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2941 57),Z5855,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4263⟩,⟨⟨(R u84 Z891 84),(R (R Z5231 u93 93) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1981 7),(R Z5579 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3333,(R Z6412 u28 28),Z3333,Z3333⟩,Z4739⟩,⟨⟨Z1118,Z5324,Z1118,Z1118⟩,⟨Z2262,(R Z5658 u102 102),Z2262,Z2262⟩,⟨Z3579,(R Z6866 u111 111),Z3579,Z3579⟩,(R Z4841 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4959,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1429 84),Z5436,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 Z2709 116),(R Z5798 u117 117),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3860,(R (R Z7772 u95 95) u108 108),Z3860,Z3860⟩⟩,⟨⟨(R u80 Z589 80),(R Z5038 u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u106 Z1758 106),(R Z5516 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z3021 57),(R Z5872 u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4371 u93 93)⟩,⟨⟨Z915,Z5252,Z915,Z915⟩,⟨Z2046,(R Z5597 u127 127),Z2046,Z2046⟩,⟨Z3385,(R Z6512 u101 101),Z3385,Z3385⟩,(R Z4785 u93 93)⟩,⟨⟨Z1184,Z5346,Z1184,Z1184⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5683 u109 109) u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3619,(R (R Z7133 u28 28) u108 108),Z3619,Z3619⟩,(R (R Z4858 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4976 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1539 126),(R Z5453 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2828,(R Z5817 u109 109),Z2828,Z2828⟩,(R Z3995 u93 93)⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R Z5055 u127 127),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z1822,(R (R Z5536 u93 93) u102 102),Z1822,Z1822⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6068 u95 95),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4479⟩,⟨⟨(R u84 Z1004 84),Z5283,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5623,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3488,(R (R Z6664 u101 101) u111 111),Z3488,Z3488⟩,(R Z4805 u109 109)⟩,⟨⟨Z1235,(R Z5366 u102 102),Z1235,Z1235⟩,⟨(R u57 Z2509 57),(R Z5702 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,(R (R (R Z7262 u75 75) u95 95) u111 111),Z3665,Z3665⟩,Z4884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4889,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 Z1248 57),(R Z5371 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2524 57),(R (R Z5717 u102 102) u109 109),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3703,(R (R (R Z7366 u77 77) u95 95) u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u1 Z396 1),Z4982,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1546 126),(R Z5459 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2836,(R (R Z5822 u109 109) u127 127),Z2836,Z2836⟩,(R Z4047 u127 127)⟩,⟨⟨(R u80 Z797 80),Z5196,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1831,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1831,Z1831⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6188 u75 75),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R Z4531 u102 102)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5288 u109 109) u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z5628 u109 109) u117 117),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3498,(R Z6708 u111 111),Z3498,Z3498⟩,Z4810⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4926 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1326,Z5400,Z1326,Z1326⟩,⟨(R Z2611 u122 122),(R Z5733 u102 102),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3778,(R (R Z7656 u95 95) u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u106 Z476 106),Z5000,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5486 u109 109),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u116 Z2910 116),(R Z5839 u117 117),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4197 u93 93)⟩,⟨⟨Z859,(R Z5218 u117 117),Z859,Z859⟩,⟨Z1874,(R (R Z5568 u93 93) u117 117),Z1874,Z1874⟩,⟨(R u126 Z3305 126),(R (R Z6280 u77 77) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4663⟩,⟨⟨Z1076,Z5310,Z1076,Z1076⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),(R Z5646 u127 127),(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,⟨Z3545,(R Z6843 u28 28),Z3545,Z3545⟩,Z4829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4944 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1390 u75 75) u95 95),(R Z5424 u93 93),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5751 u102 102) u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3827,(R Z7749 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R Z519 u15 15),Z5026,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u65 Z1701 65),(R Z5503 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2954 121),Z5860,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4285⟩,⟨⟨Z899,(R Z5236 u102 102),Z899,Z899⟩,⟨(R u7 Z1992 7),(R Z5584 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,Z6452,Z3351,Z3351⟩,Z4746⟩,⟨⟨(R u7 Z1132 7),(R Z5331 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2297 46),(R Z5672 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3595,(R Z6906 u75 75),Z3595,Z3595⟩,Z4846⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4964,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u84 Z1434 84),Z5441,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2735,(R Z5803 u117 117),Z2735,Z2735⟩,⟨Z3866,(R (R Z7787 u95 95) u108 108),Z3866,Z3866⟩⟩,⟨⟨(R Z621 u15 15),(R Z5043 u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1788,(R Z5523 u93 93),Z1788,Z1788⟩,⟨(R u57 Z3032 57),Z5988,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4411 u93 93)⟩,⟨⟨(R Z940 u20 20),(R Z5259 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5603 u102 102),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z3422,(R (R Z6560 u28 28) u111 111),Z3422,Z3422⟩,(R Z4791 u109 109)⟩,⟨⟨Z1198,(R Z5352 u102 102),Z1198,Z1198⟩,⟨Z2407,Z5688,Z2407,Z2407⟩,⟨Z3639,(R Z7203 u75 75),Z3639,Z3639⟩,(R Z4872 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4893 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1271 121),Z5384,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2548 121),(R (R Z5721 u102 102) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3729,(R (R Z7527 u28 28) u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z422 65),Z4986,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1557,(R Z5473 u109 109),Z1557,Z1557⟩,⟨Z2850,(R Z5826 u109 109),Z2850,Z2850⟩,Z4071⟩,⟨⟨Z811,Z5202,Z811,Z811⟩,⟨(R Z1842 u52 52),(R (R Z5555 u93 93) u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z3201 126),(R (R Z6212 u75 75) u101 101),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4547 u102 102)⟩,⟨⟨(R u84 Z1017 84),Z5292,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2198,Z5633,Z2198,Z2198⟩,⟨Z3505,(R Z6738 u28 28),Z3505,Z3505⟩,(R Z4814 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4931,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1338 u122 122),Z5405,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2635 u52 52),(R (R Z5737 u102 102) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3784,(R (R Z7693 u28 28) u108 108),Z3784,Z3784⟩⟩,⟨⟨(R u106 Z481 106),(R Z5005 u102 102),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1654 u95 95),(R Z5490 u117 117),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u116 Z2917 116),(R Z5843 u117 117),(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4219⟩,⟨⟨Z882,(R Z5222 u93 93),Z882,Z882⟩,⟨Z1925,(R Z5572 u93 93),Z1925,Z1925⟩,⟨Z3318,Z6356,Z3318,Z3318⟩,(R Z4691 u127 127)⟩,⟨⟨Z1088,Z5314,Z1088,Z1088⟩,⟨Z2249,Z5650,Z2249,Z2249⟩,⟨Z3563,(R Z6848 u95 95),Z3563,Z3563⟩,Z4833⟩⟩,⟨⟨⟨Z163,(R Z4951 u127 127),Z163,Z163⟩,⟨Z1421,(R Z5428 u93 93),Z1421,Z1421⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5791 u109 109),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3832,(R (R Z7758 u28 28) u101 101),Z3832,Z3832⟩⟩,⟨⟨Z555,(R Z5031 u109 109),Z555,Z555⟩,⟨Z1724,(R Z5508 u127 127),Z1724,Z1724⟩,⟨(R u121 Z2960 121),(R Z5864 u117 117),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4309 u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z5243 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1997 7),(R Z5590 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,Z6476,Z3357,Z3357⟩,Z4775⟩,⟨⟨(R u7 Z1141 7),(R Z5335 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2304 46),(R Z5676 u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3610,(R Z7008 u95 95),Z3610,Z3610⟩,(R (R Z4851 u102 102) u109 109)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4968 u93 93) u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u84 Z1440 84),(R Z5446 u109 109),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5808,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3881,(R (R Z7819 u101 101) u108 108),Z3881,Z3881⟩⟩,⟨⟨(R u46 Z661 46),(R Z5047 u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5528 u93 93) u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z3048 121),Z6012,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4449⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5263 u102 102),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2083,(R (R Z5607 u102 102) u127 127),Z2083,Z2083⟩,⟨Z3428,(R Z6584 u95 95),Z3428,Z3428⟩,Z4796⟩,⟨⟨Z1206,Z5357,Z1206,Z1206⟩,⟨(R Z2425 u15 15),Z5693,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3647,(R (R (R Z7248 u28 28) u75 75) u95 95),Z3647,Z3647⟩,(R Z4876 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4898 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1288,(R Z5391 u109 109),Z1288,Z1288⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5725 u102 102) u109 109),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3743,(R Z7590 u28 28),Z3743,Z3743⟩⟩,⟨⟨Z443,(R Z4991 u102 102),Z443,Z443⟩,⟨Z1568,(R Z5477 u117 117),Z1568,Z1568⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z5830 u109 109),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,Z4095⟩,⟨⟨(R u1 Z823 1),(R Z5208 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,(R (R Z5560 u93 93) u109 109),Z1848,Z1848⟩,⟨Z3231,(R Z6240 u77 77),Z3231,Z3231⟩,(R Z4623 u109 109)⟩,⟨⟨Z1038,Z5300,Z1038,Z1038⟩,⟨Z2212,Z5638,Z2212,Z2212⟩,⟨Z3521,(R (R Z6760 u75 75) u108 108),Z3521,Z3521⟩,(R Z4819 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4935,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1355,Z5415,Z1355,Z1355⟩,⟨(R u116 Z2644 116),(R (R Z5742 u102 102) u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3801,(R (R Z7736 u28 28) u95 95),Z3801,Z3801⟩⟩,⟨⟨(R u106 Z486 106),(R Z5009 u102 102),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u1 Z1668 1),Z5494,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2924,(R Z5851 u127 127),Z2924,Z2924⟩,Z4243⟩,⟨⟨(R Z886 u20 20),(R (R Z5227 u93 93) u109 109),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1931,(R (R Z5576 u93 93) u127 127),Z1931,Z1931⟩,⟨Z3325,(R Z6392 u111 111),Z3325,Z3325⟩,(R Z4731 u127 127)⟩,⟨⟨Z1105,(R Z5319 u109 109),Z1105,Z1105⟩,⟨Z2259,(R (R Z5655 u102 102) u109 109),Z2259,Z2259⟩,⟨Z3570,(R (R Z6853 u95 95) u111 111),Z3570,Z3570⟩,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4955 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1425 84),(R Z5432 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u116 Z2706 116),(R (R Z5795 u109 109) u127 127),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3854,(R (R Z7765 u28 28) u108 108),Z3854,Z3854⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5035 u109 109) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u106 Z1746 106),(R (R Z5513 u93 93) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z3018,(R Z5869 u117 117),Z3018,Z3018⟩,Z4345⟩,⟨⟨Z908,Z5249,Z908,Z908⟩,⟨Z2041,(R Z5594 u117 117),Z2041,Z2041⟩,⟨Z3380,(R Z6496 u28 28),Z3380,Z3380⟩,(R Z4780 u117 117)⟩,⟨⟨(R u7 Z1148 7),Z5343,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5680 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3615,(R (R Z7128 u28 28) u95 95),Z3615,Z3615⟩,(R (R Z4855 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4973 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5450 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z5813 u117 117) u127 127),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3886,(R (R Z7843 u108 108) u111 111),Z3886,Z3886⟩⟩,⟨⟨(R u80 Z692 80),(R Z5052 u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1818,(R (R Z5533 u93 93) u102 102),Z1818,Z1818⟩,⟨(R Z3069 u127 127),(R Z6036 u75 75),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4465 u127 127)⟩,⟨⟨(R u84 Z1001 84),Z5279,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z2105 u42 42),Z5620,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3446,Z6636,Z3446,Z3446⟩,Z4801⟩,⟨⟨Z1223,(R Z5362 u127 127),Z1223,Z1223⟩,⟨Z2459,(R Z5698 u117 117),Z2459,Z2459⟩,⟨Z3658,(R (R (R Z7254 u28 28) u75 75) u111 111),Z3658,Z3658⟩,(R Z4881 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4902 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5395 u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u116 Z2589 116),(R (R Z5729 u102 102) u109 109),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3756,(R (R Z7594 u28 28) u111 111),Z3756,Z3756⟩⟩,⟨⟨(R Z462 u42 42),Z4996,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1606,(R Z5482 u109 109),Z1606,Z1606⟩,⟨Z2888,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2888,Z2888⟩,Z4115⟩,⟨⟨(R u65 Z847 65),Z5213,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1856 116),(R (R Z5564 u93 93) u109 109),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z3301 126),(R (R Z6256 u28 28) u77 77),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R Z4637 u109 109)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5305,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5642 u127 127),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3528,Z6818,Z3528,Z3528⟩,(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4939,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1364 u28 28),(R Z5419 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2658,(R (R Z5746 u102 102) u127 127),Z2658,Z2658⟩,⟨Z3821,(R Z7741 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R Z514 u15 15),Z5022,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1689 65),(R Z5499 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2945 57),(R Z5856 u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4265⟩,⟨⟨(R u84 Z892 84),(R Z5232 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1984 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3335,(R Z6416 u95 95),Z3335,Z3335⟩,(R Z4740 u102 102)⟩,⟨⟨Z1123,(R Z5326 u127 127),Z1123,Z1123⟩,⟨(R Z2263 u42 42),(R (R Z5659 u102 102) u117 117),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3589,(R Z6875 u111 111),Z3589,Z3589⟩,Z4842⟩⟩,⟨⟨⟨Z247,Z4960,Z247,Z247⟩,⟨Z1430,Z5437,Z1430,Z1430⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5799,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3861,(R Z7777 u95 95),Z3861,Z3861⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5039,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R Z1761 u102 102),(R (R Z5517 u93 93) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3022 57),(R Z5964 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4375 u93 93)⟩,⟨⟨Z917,Z5253,Z917,Z917⟩,⟨Z2047,(R Z5599 u102 102),Z2047,Z2047⟩,⟨Z3386,(R Z6524 u111 111),Z3386,Z3386⟩,Z4786⟩,⟨⟨Z1186,Z5347,Z1186,Z1186⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5684 u109 109),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3620,(R (R Z7134 u28 28) u111 111),Z3620,Z3620⟩,(R Z4868 u109 109)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4977 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1541 126),(R Z5455 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2830,(R Z5818 u109 109),Z2830,Z2830⟩,Z3999⟩,⟨⟨(R u80 (R u79 Z790 79) 80),(R Z5056 u127 127),(R u80 (R u79 Z790 79) 80),(R u80 (R u79 Z790 79) 80)⟩,⟨Z1823,(R (R Z5537 u93 93) u102 102),Z1823,Z1823⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6092 u111 111),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4521 u102 102) u109 109)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5284 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u106 Z2171 106),(R Z5624 u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3489,(R Z6672 u101 101),Z3489,Z3489⟩,Z4806⟩,⟨⟨(R u57 Z1239 57),(R Z5367 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2512 57),(R (R Z5704 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3689,(R (R Z7274 u75 75) u108 108),Z3689,Z3689⟩,(R Z4885 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24174 ok24174)
