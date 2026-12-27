import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s38739 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 7010510428015306260502) (lf 90117)) (node (lf 1351717) (lf 126450682822696) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 1117009263874179136) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642281) (lf 1130514567479771162) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 614411) (lf 1116991672963498036) (lf 7010591501604692099110) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1116987273641459756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 954875279644983372) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 1130507972423172152) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 1053968765970890854) (lf 14295408787) (lf 14295408787)) (node (lf 31339638464533) (lf 9150666023434607001652) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101239497) (lf 1053965466563592288) (lf 15101239497) (lf 15101239497)) (node (lf 3219847) (lf 7010483398720960593928) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539944263818) (lf 9150548916650155622428) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414164371814629418) (lf 954865381221597242) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709958095008) (lf 1130507969470382092) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457325) (lf 7010456379322219577356) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138823) (lf 3309929) (lf 6789149501329412243482) (lf 1138823)) (node (lf 1026915284114751620) (lf 1117009263874179112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912925769) (lf 1080987063388209216) (lf 6912925769) (lf 6912925769)) (node (lf 137454927306978) (lf 1130525562998865952) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 112711552835717) (lf 1035930178205564986) (lf 882809985133166634) (lf 112711552835717)) (node (lf 96768634421388) (lf 9150611975841031946284) (lf 96768634421388) (lf 96768634421388)) (node (lf 184725470281800) (lf 1053954471447314508) (lf 184725470281800) (lf 184725470281800)) (node (lf 8121147495) (lf 134703328591940) (lf 8121147495) (lf 8121147495))) (node (node (lf 152837888065559) (lf 85770363011100) (lf 152837888065559) (lf 152837888065559)) (node (lf 1499191) (lf 954863182198341686) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 1117024657439916144) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 8191102041038283653128) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 9150666010240467468316) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 9150539925943575281722) (lf 12684992669) (lf 12684992669)) (node (lf 15772442787) (lf 1103473178103300116) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 747674510937079820) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3473779) (lf 6789194540624220913696) (lf 1409392645)) (node (lf 100066766635142) (lf 1080989262411497512) (lf 100066766635142) (lf 100066766635142)) (node (lf 7047028745) (lf 131949851967552) (lf 7047028745) (lf 7047028745)) (node (lf 132507192058063) (lf 1103503965503078436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695879) (lf 9060728896) (lf 909828286778523704) (lf 1695879)) (node (lf 62126769446959) (lf 900818886352961588) (lf 62126769446959) (lf 62126769446959)) (node (lf 8043744303020015894674) (lf 9150566962934502342742) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 6493884492663606050824) (lf 2039929) (lf 2039929))) (node (node (lf 1515671) (lf 8855256896282189807644) (lf 1515671) (lf 1515671)) (node (lf 100617327796375) (lf 8265060179407863906358) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 137997836435464) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 828737105206640648) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 981883680853491752) (lf 12819095707) (lf 12819095707)) (node (lf 105015844192414) (lf 9150620990736868098106) (lf 105015844192414) (lf 105015844192414)) (node (lf 7449944167) (lf 1130491477466808342) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 6051225691885624573972) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 98965375057960) (lf 7010555471708161441828) (lf 1122439)) (node (lf 26940786647049) (lf 819749694476828716) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416439491) (lf 1008916276150272072) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175186096) (lf 134702522892330) (lf 16175186096) (lf 16175186096))) (node (node (lf 10403094675) (lf 1117010364661170262) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 9150539922645040398388) (lf 3691421747) (lf 3691421747)) (node (lf 7986667543) (lf 8634112174264247173210) (lf 7986667543) (lf 7986667543)) (node (lf 8523604031) (lf 7010438362724686807048) (lf 8523604031) (lf 8523604031))) (node (node (lf 10404224881745549475850) (lf 1035913683047809052) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 66524816023607) (lf 8486511180285328752694) (lf 66524816023607) (lf 66524816023607)) (node (lf 123710025195727) (lf 1130484879725854732) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 6051198665889813790732) (lf 3162407) (lf 3162407))) (node (node (lf 15100813469) (lf 1116992771199516712) (lf 15100813469) (lf 15100813469)) (node (lf 614467) (lf 1117002666804314176) (lf 614467) (lf 614467)) (node (lf 66527500755045) (lf 134700241584150) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293521) (lf 8191102047635353419796) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 7231952421693516349462) (lf 155659)) (node (lf 55528894308389) (lf 8456241192) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377215173) (lf 1026938369496236096) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807456308923179341512744) (lf 1103472079396962336) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 981884783653765174) (lf 828753597881057318) (lf 1155085)) (node (lf 1417261) (lf 8855355984270085161004) (lf 1417261) (lf 1417261)) (node (lf 120960038027404) (lf 981896877409255500) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056403) (lf 1130525564609478712) (lf 2056403) (lf 2056403))) (node (node (lf 14295474325) (lf 126453166358630) (lf 14295474325) (lf 14295474325)) (node (lf 1387137825643986964) (lf 7527109351664846848054) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1745097) (lf 8855473108646722584676) (lf 1745097) (lf 1745097)) (node (lf 3326211) (lf 738665108498317320) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236565) (lf 8412724189696705167388) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648923) (lf 1026922976333267002) (lf 103916399648923) (lf 103916399648923)) (node (lf 6778806339) (lf 1103503963892465676) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 7010483400919983849484) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3441003) (lf 7231952423892539605018) (lf 1204363)) (node (lf 1368103) (lf 1026938369496236072) (lf 1368103) (lf 1368103)) (node (lf 1468229559387750466) (lf 1053967664244621376) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 62129856929895) (lf 1103473179177041956) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046280383705464964) (lf 102263642112058) (lf 8191183127821809025072) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1053936879261270060) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 9150566961834990714964) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 1130534361910591562) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282224791) (lf 774704906270769180) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 1026920777310011446) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 1130484879457419272) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 855758700152176648) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 981879282806915112) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244527) (lf 963872583295090746) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603338648727339076) (lf 1130500273425743892) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211583) (lf 6789194529629104635916) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 855771897110446112) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1080990361923141672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829040083011) (lf 918844283602698312) (lf 58829040083011) (lf 58829040083011)) (node (lf 131957436235982) (lf 1130534359360454692) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10805715085) (lf 981894679258415176) (lf 999903577860980798) (lf 10805715085)) (node (lf 62126769446953) (lf 981883680853590068) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531270608053633044) (lf 9150593984532266614870) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437688) (lf 630578721601978376) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1220745) (lf 7527109337371195686940) (lf 1220745) (lf 1220745)) (node (lf 135801968320663) (lf 9150539923744552026166) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 1103486371437723656) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 855758702970912776) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 1053941275965161512) (lf 14966841503) (lf 14966841503)) (node (lf 105015844192414) (lf 1053944575842664506) (lf 105015844192414) (lf 105015844192414)) (node (lf 7986864231) (lf 1130494776001740822) (lf 7986864231) (lf 7986864231)) (node (lf 3244363) (lf 6051252713483388846100) (lf 3244363) (lf 3244363)))) (node (node (node (lf 145138219294724) (lf 125353654517800) (lf 7453367401470543560740) (lf 145138219294724)) (node (lf 57727112224777) (lf 837764092986343468) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 1026930674659786824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974931) (lf 138001863180330) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 1035947770391609434) (lf 12013723795) (lf 12013723795)) (node (lf 3691405347) (lf 8634058110177997701172) (lf 3691405347) (lf 3691405347)) (node (lf 14967038103) (lf 8855491117547673960538) (lf 14967038103) (lf 14967038103)) (node (lf 1040497) (lf 675614717875765256) (lf 1040497) (lf 1040497))) (node (node (lf 10404369013426299748362) (lf 7822320292945868685340) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 66524279119913) (lf 8486529194683838267446) (lf 66524279119913) (lf 66524279119913)) (node (lf 8265145767599913156766) (lf 1130488178260787212) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326247) (lf 6789068428839538032652) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 1008908577555300392) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 981896874993221696) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 1130491477735243802) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424597) (lf 828743702276407316) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 882787997316579350) (lf 548883)) (node (lf 99517413499043) (lf 1035937872303685672) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 1008926169741606976) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 1130500274231050272) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887797112474035109892) (lf 102258876825611) (lf 855775195645329446) (lf 9887797112474035109892)) (node (lf 26941055082509) (lf 8043744281021662281772) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 9150593979034708475980) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 1130534360702631992) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626117) (lf 136348502573176) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447589) (lf 8264979114614571089974) (lf 103916265447589) (lf 103916265447589)) (node (lf 2040033) (lf 9150666049822886068324) (lf 2040033) (lf 2040033)) (node (lf 3211529) (lf 8191093033839028895752) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635348) (lf 1026906485403975708) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1126004373065261210) (lf 1116994970222854202) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15504023779) (lf 1103512759985618956) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 7010501415318493364236) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3244399) (lf 6125057710773940551712) (lf 1597587)) (node (lf 56628540153895) (lf 1117012562409111592) (lf 56628540153895) (lf 56628540153895)) (node (lf 598085) (lf 1053968763756265536) (lf 598085) (lf 598085)) (node (lf 69826438324327) (lf 1130500274499485732) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 18119770122) (lf 123154362794048) (lf 1071953475720249392) (lf 18119770122)) (node (lf 3154468903) (lf 819754092523339828) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 9150611997831264501844) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 138004682096744) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805764245) (lf 810733703289798684) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957927) (lf 1116992771199598646) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1130488177992351752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 74773770354696) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615939724) (lf 1116987273641295912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823216705591) (lf 8634058113476532584506) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727093284) (lf 1103489670777962516) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3350935) (lf 7231952416195958210572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 6494001601647080685604) (lf 11074084997)) (node (lf 57727112241189) (lf 1117021358502264872) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328511995280900106) (lf 8043744296414825070664) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 925807) (lf 1130504672680280102) (lf 925807) (lf 925807))) (node (node (lf 11879587985) (lf 981896878281670732) (lf 1071978764487688286) (lf 11879587985)) (node (lf 11216124835161333678120) (lf 1053941275965259828) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832804037) (lf 9150621006130030886998) (lf 14832804037) (lf 14832804037)) (node (lf 2056413) (lf 6051198663690790535176) (lf 2056413) (lf 2056413))) (node (node (lf 1515681) (lf 837755301054070812) (lf 1515681) (lf 1515681)) (node (lf 9076626847213796245654) (lf 8634040096878999814198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 1130514566271811592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 882780300735184904) (lf 3490077) (lf 3490077))) (node (node (lf 158333969637404) (lf 837769590141796392) (lf 158333969637404) (lf 158333969637404)) (node (lf 4362592305) (lf 918844280247222336) (lf 4362592305) (lf 4362592305)) (node (lf 135805726941351) (lf 1103483073842315286) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440973) (lf 720657311219318804) (lf 3440973) (lf 3440973)))) (node (node (node (lf 145140367032329) (lf 9329164328) (lf 828753594659717158) (lf 145140367032329)) (node (lf 57728185999369) (lf 918828887084367916) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 1035937873914544200) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 16845176874) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 1035951068926492768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 9150593965840568942644) (lf 12148170899) (lf 12148170899)) (node (lf 16711868629) (lf 1080983765792981082) (lf 16711868629) (lf 16711868629)) (node (lf 991329) (lf 693629112224530440) (lf 991329) (lf 991329))) (node (node (lf 102814874558611) (lf 900805695837372444) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 9150620988537844842550) (lf 16711622839) (lf 16711622839)) (node (lf 1004422578034032798) (lf 1130493675819008012) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522857) (lf 8191020978444014092300) (lf 3522857) (lf 3522857))) (node (node (lf 3422871587) (lf 102263037575208) (lf 3422871587) (lf 3422871587)) (node (lf 46734412161093) (lf 1080976068271767616) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273269289) (lf 1130494776270176282) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359067) (lf 8191237155624174780436) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 7010483408616565243930) (lf 1138821)) (node (lf 125905692565637) (lf 1008918473160097832) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 119855223881792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545428901930) (lf 1103489671583268896) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112709673787525) (lf 954865384912748602) (lf 828759092217905194) (lf 112709673787525)) (node (lf 103915728511141) (lf 9150566939844758159404) (lf 103915728511141) (lf 103915728511141)) (node (lf 7583932489) (lf 1026932873683042380) (lf 7583932489) (lf 7583932489)) (node (lf 2007253) (lf 138001460822078) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 85766202261532) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 9150422830154240180278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909905947) (lf 1117019159881777254) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 6789149491433807593480) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 1035913684658733084) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107373) (lf 900822188511789114) (lf 12685107373) (lf 12685107373)) (node (lf 15772475619) (lf 1103469879568367636) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 6789149493632830849036) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3482023) (lf 7010510433512864399392) (lf 872488965)) (node (lf 10847144912192706764834) (lf 1080987063388209192) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 598025) (lf 1080992560946430016) (lf 598025) (lf 598025)) (node (lf 13503584177088541573166) (lf 1103489671851704356) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1695889) (lf 128652189450304) (lf 8781505964177399201848) (lf 1695889)) (node (lf 7449468967) (lf 8855256909476329340980) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 1053958869493825620) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 5903588682303826657288) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805764233) (lf 7527091322972686172188) (lf 10805764233) (lf 10805764233)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 1130493675550572552) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 7010591485112017682440) (lf 3211543) (lf 3211543))) (node (node (lf 10805829783) (lf 900818886352863272) (lf 10805829783) (lf 10805829783)) (node (lf 11732696719620923932718) (lf 1008908579568877626) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1099004218327990436) (lf 134700107366420) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 882782499758440460) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 828752495148089380) (lf 13221601413)) (node (lf 31338833174537) (lf 136347898544168) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416455883) (lf 9150566955237920948296) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161841) (lf 1130525563401519142) (lf 7584161841) (lf 7584161841))) (node (node (lf 1812111379) (lf 1008923970718318603) (lf 1812111379) (lf 1812111379)) (node (lf 131953275011216) (lf 8412616116499787612212) (lf 131953275011216) (lf 131953275011216)) (node (lf 6376054867) (lf 8634085152666482901082) (lf 6376054867) (lf 6376054867)) (node (lf 1810621) (lf 5682272789415183171592) (lf 1810621) (lf 1810621))) (node (node (lf 32437539397651) (lf 963856087936139292) (lf 32437539397651) (lf 32437539397651)) (node (lf 35737953558581) (lf 8634058111277509328950) (lf 35737953558581) (lf 35737953558581)) (node (lf 1576312652513886294) (lf 137997836943368) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3244321) (lf 1071931485487693832) (lf 3244321) (lf 3244321))) (node (node (lf 1297089473536073756) (lf 981884780365135912) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 4362477601) (lf 1026930672914726976) (lf 4362477601) (lf 4362477601)) (node (lf 135255434215590) (lf 1103489670912180246) (lf 135255434215590) (lf 135255434215590)) (node (lf 3178833) (lf 7231862348601457147924) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138699) (lf 1116987274916986924) (lf 6789194543922755797030) (lf 1138699)) (node (lf 58827026571307) (lf 1008900880973955116) (lf 58827026571307) (lf 58827026571307)) (node (lf 5167947789) (lf 9150666034429723279432) (lf 5167947789) (lf 5167947789)) (node (lf 2007267) (lf 1130525564072607792) (lf 2007267) (lf 2007267))) (node (node (lf 10182836931262867980292) (lf 123154631475296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824099) (lf 8855473082258443518004) (lf 12550824099) (lf 12550824099)) (node (lf 1843415) (lf 8855473106447699329120) (lf 1843415) (lf 1843415)) (node (lf 794689) (lf 693629116385280008) (lf 794689) (lf 794689))) (node (node (lf 120409073901723) (lf 7896161312436369653788) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115755) (lf 9150666024534118629430) (lf 34638576115755) (lf 34638576115755)) (node (lf 794657) (lf 137998104870924) (lf 794657) (lf 794657)) (node (lf 3260715) (lf 675616916899020812) (lf 3260715) (lf 3260715))) (node (node (lf 15235063971) (lf 117653516058664) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 1008922871206674496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738633) (lf 1130504671874973722) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 720658406570197014) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 747680008495218710) (lf 155653)) (node (lf 55528088969251) (lf 128649974513704) (lf 55528088969251) (lf 55528088969251)) (node (lf 125908377182403) (lf 116556688949312) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129453998121) (lf 1130525562596212762) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155211) (lf 837769595577647158) (lf 7231952430489609371686) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 94566456229932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 8265105227498765598796) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 1103489673193881656) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 1080990363735162982) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112869924) (lf 1116991672091082804) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16711950549) (lf 9150666047623862812768) (lf 16711950549) (lf 16711950549)) (node (lf 3227907) (lf 8191075019440519381000) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 963856090620674076) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814629402) (lf 963872580610555962) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 1103489670241091596) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 6051252709085342334988) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204359) (lf 3342697) (lf 7010510430214329516058) (lf 1204359)) (node (lf 1026919682161262724) (lf 116556688949288) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6912925763) (lf 1117015860944044096) (lf 6912925763) (lf 6912925763)) (node (lf 137454927306954) (lf 134700912672800) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 112711552966797) (lf 1053944576715079738) (lf 107759119401002) (lf 112711552966797)) (node (lf 103365905588364) (lf 1026915281496997932) (lf 103365905588364) (lf 103365905588364)) (node (lf 184725470445644) (lf 9150666036628746534988) (lf 184725470445644) (lf 184725470445644)) (node (lf 8121147479) (lf 1130534361507938372) (lf 8121147479) (lf 8121147479))) (node (node (lf 1252047979033059346) (lf 774704902110019612) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 34638441930791) (lf 963870381587300406) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350227) (lf 1103458883646619656) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293453) (lf 747672311913824264) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 1116978477951549468) (lf 88521223348365) (lf 88521223348365)) (node (lf 851282596235411612) (lf 954865384040333370) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1876069) (lf 1130494775867523092) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 828739301008556044) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 7231952427191074488352) (lf 2483134469)) (node (lf 126455045701766) (lf 1117018059967332392) (lf 126455045701766) (lf 126455045701766)) (node (lf 13490495625) (lf 136347898544192) (lf 13490495625) (lf 13490495625)) (node (lf 131957436268774) (lf 1130525563267301412) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1695903) (lf 8456241163) (lf 999900279326097464) (lf 1695903)) (node (lf 35737416605737) (lf 918833285130879028) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 981902374967394390) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 6789032397843495747592) (lf 8121032761) (lf 8121032761))) (node (node (lf 12416458901) (lf 9150404801462079504412) (lf 12416458901) (lf 12416458901)) (node (lf 105015642742935) (lf 8855355989767643299894) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 1130500272620437512) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 7231979435594699227144) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 1008905279020367912) (lf 14966579355) (lf 14966579355)) (node (lf 12819316918) (lf 1035930177333149754) (lf 12819316918) (lf 12819316918)) (node (lf 61029942616103) (lf 1103472078725873686) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 6125012668180596998164) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 102263909990440) (lf 7231952429390097743908) (lf 1237127)) (node (lf 57727649128485) (lf 8264961094718503436332) (lf 57727649128485) (lf 57727649128485)) (node (lf 129207314800843) (lf 8486529204579442917448) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175186096) (lf 138001057775658) (lf 16175186096) (lf 16175186096))) (node (node (lf 12013707411) (lf 117657073336406) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 954862085505450036) (lf 3959857203) (lf 3959857203)) (node (lf 14967038163) (lf 8855473103149164445786) (lf 14967038163) (lf 14967038163)) (node (lf 69826438225983) (lf 7231799291609604079624) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404368996933625331722) (lf 1053928081825726492) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 66524279136297) (lf 8855446061760190873654) (lf 66524279136297) (lf 66524279136297)) (node (lf 123710025195679) (lf 1103464381473275916) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 6124985642184786214924) (lf 3227943) (lf 3227943))) (node (node (lf 123705863938193) (lf 100064014286888) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 109959619084352) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 137998776467478) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342673) (lf 747678908983590932) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 828744801788035094) (lf 286731)) (node (lf 55528894341157) (lf 954873077803057192) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 1035945568885194816) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807751488355205487591464) (lf 1130493677161185312) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 42333143932933) (lf 1035927979182309430) (lf 8781478932684030279718) (lf 42333143932933)) (node (lf 26941055131685) (lf 9150503889449974857772) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 8412724216084984234060) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 134702523285560) (lf 2056371) (lf 2056371))) (node (node (lf 12147925125) (lf 1117021359777448042) (lf 12147925125) (lf 12147925125)) (node (lf 1387139475112755220) (lf 7822257256844736544822) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 2040021) (lf 9150621013826612281444) (lf 2040021) (lf 2040021)) (node (lf 3350935) (lf 6493992579054663139336) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 8486511165991677591580) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 1035930175722225722) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 1130525561656688652) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 720652913172807692) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335435) (lf 3457387) (lf 828747000811290650) (lf 1335435)) (node (lf 30239321546787) (lf 1117010363385823272) (lf 30239321546787) (lf 30239321546787)) (node (lf 179227241136200) (lf 1080989262411497536) (lf 179227241136200) (lf 179227241136200)) (node (lf 69826572574827) (lf 1130494776941264932) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046286980976582794) (lf 102263910547514) (lf 828759095439196208) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 9150666019036560490540) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 981901275455766612) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 134705073422430) (lf 8523800631) (lf 8523800631))) (node (node (lf 14429905047) (lf 810733699129049116) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 1035927976698970166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245001371) (lf 1103464381204840456) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 882780298319052808) (lf 3244303) (lf 3244303))) (node (node (lf 6936696433977169445004) (lf 1008900880973791272) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823350956091) (lf 8265123232001670463546) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603338648727339044) (lf 1103483073708097556) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244351) (lf 7010555458514021908492) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 882793494874718240) (lf 4630814725)) (node (lf 26940786663461) (lf 1117019159478976552) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 8412670170690432434248) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407344877774) (lf 137999849701414) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11879456909) (lf 1080973871060746312) (lf 1071961172301643838) (lf 11879456909)) (node (lf 11215908654132681343016) (lf 1008905279020466228) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 186922681532436) (lf 1008923972731666518) (lf 186922681532436) (lf 186922681532436)) (node (lf 2056427) (lf 5534689829625983565832) (lf 2056427) (lf 2056427))) (node (node (lf 1515669) (lf 8043618171436002656284) (lf 1515669) (lf 1515669)) (node (lf 7010591510958326464662) (lf 954863185017077814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 1130507969201946632) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 8781505937789120135176) (lf 3293467) (lf 3293467))) (node (node (lf 8191210140627843104918) (lf 1080962874132037672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356228145) (lf 9150666026733141884986) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449927719) (lf 134700241076246) (lf 7449927719) (lf 7449927719)) (node (lf 3260747) (lf 6125039689778361270292) (lf 3260747) (lf 3260747)))) (node (node (node (lf 145140366778372) (lf 126452897726504) (lf 8191237164420267802660) (lf 145140366778372)) (node (lf 31339370061833) (lf 7527109346167288709164) (lf 31339370061833) (lf 31339370061833)) (node (lf 8634058124478226456714) (lf 8634112164368642523208) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974899) (lf 138002265882666) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1080983766665396314) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 9150566944242804670516) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068439) (lf 9150639022727563657306) (lf 135804653068439) (lf 135804653068439)) (node (lf 1040481) (lf 5903651732698609958920) (lf 1040481) (lf 1040481))) (node (node (lf 87421711769747) (lf 8412616103305648078876) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524816023593) (lf 1026920779055136822) (lf 66524816023593) (lf 66524816023593)) (node (lf 1008928926708973726) (lf 1103469879031496716) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375401) (lf 7010429357724455305228) (lf 3375401) (lf 3375401))) (node (node (lf 2617548835) (lf 1035930175722176552) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1008918473160097856) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243881) (lf 1103472078994309146) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473749) (lf 7231979442191768993812) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 999881587628425238) (lf 548899)) (node (lf 125905692565667) (lf 1080973869248479272) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 1053962166686400576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 58830516477995) (lf 1103483074513403936) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9887797121270128132100) (lf 102263910039610) (lf 8781505954281794551846) (lf 9887797121270128132100)) (node (lf 1351106279510458404) (lf 8265105209906579554348) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040845519) (lf 1008918475173527628) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 1130511271360757822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136348821) (lf 136347898544139) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 8412553067204515938358) (lf 103916265447573) (lf 103916265447573)) (node (lf 2040009) (lf 1117018060370149476) (lf 2040009) (lf 2040009)) (node (lf 3227913) (lf 738665112659066888) (lf 3227913) (lf 3227913))) (node (node (lf 1279038238836817932) (lf 8634112140179386712092) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1126003273486450842) (lf 102263037624378) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15772459235) (lf 1130534357749841932) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 7231862344203410636812) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3285391) (lf 6789140497428692369440) (lf 1597603)) (node (lf 30239724199971) (lf 119855223881768) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047028805) (lf 1080990361923141696) (lf 7047028805) (lf 7047028805)) (node (lf 69826438324271) (lf 1103483074781839396) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187979) (lf 123151745286155) (lf 7231979461982978293816) (lf 1187979)) (node (lf 4228243499) (lf 8043600170231632674868) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1026937271729553492) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659209) (lf 6863008536317934354460) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091751) (lf 100064014368822) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029609626) (lf 1103469878763061256) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 6789194527430081380360) (lf 3195157) (lf 3195157))) (node (node (lf 8117414155484147122316) (lf 94566456066088) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823216705583) (lf 8855419042361449857082) (lf 69823216705583) (lf 69823216705583)) (node (lf 125909316706469) (lf 1130514567077117972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 828739304229896204) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 6789149506826970382372) (lf 13221568645)) (node (lf 31339370061863) (lf 128651317035048) (lf 31339370061863) (lf 31339370061863)) (node (lf 12175328519691929477130) (lf 8265105225299742343240) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7584210993) (lf 1130507971215212582) (lf 7584210993) (lf 7584210993))) (node (node (lf 792721505079361672) (lf 1035940073810214988) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030833297) (lf 1080962874132135988) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295802005) (lf 1035945570495938646) (lf 14295802005) (lf 14295802005)) (node (lf 2056381) (lf 6124985639985762959368) (lf 2056381) (lf 2056381))) (node (node (lf 1515657) (lf 900805692213428252) (lf 1515657) (lf 1515657)) (node (lf 9076653869361651826838) (lf 9150548930943806783542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 1103503963624030216) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 8191264170624869285896) (lf 3522845) (lf 3522845))) (node (node (lf 158336117121052) (lf 100059853537320) (lf 158336117121052) (lf 158336117121052)) (node (lf 4362592289) (lf 954873077803057216) (lf 4362592289) (lf 4362592289)) (node (lf 135255904018658) (lf 1130504671606538262) (lf 135255904018658) (lf 135255904018658)) (node (lf 3457357) (lf 6125057704176870785044) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13490004101) (lf 837764098019508268) (lf 855775192826593318) (lf 13490004101)) (node (lf 89464347826477860678582308) (lf 954857684640202796) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5167996997) (lf 8855491107652069310536) (lf 5167996997) (lf 5167996997)) (node (lf 1666396739890462770) (lf 138004682096682) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 1117015862219309152) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 1008905281033994292) (lf 12550856883) (lf 12550856883)) (node (lf 1761493) (lf 1117012562812010586) (lf 1761493) (lf 1761493)) (node (lf 991297) (lf 7010456377123196321800) (lf 991297) (lf 991297))) (node (node (lf 120407060603027) (lf 8412634117704157593628) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 1035927978309894198) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1103473177566429196) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 666609717644263436) (lf 3162411) (lf 3162411))) (node (node (lf 6644097059) (lf 109955995140136) (lf 6644097059) (lf 6644097059)) (node (lf 55530505183301) (lf 1117004865827602496) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642341) (lf 137999044395034) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391835) (lf 999880488116797460) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 6125057707475405668378) (lf 1204357)) (node (lf 125906229436549) (lf 1117004865827602472) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 1026943867054456896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630361895557480490) (lf 1130511269347491872) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479126669) (lf 963872584167505978) (lf 855780690384781354) (lf 112710479126669)) (node (lf 97318390243469) (lf 8412724198492798189612) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096333) (lf 8855473095452583051340) (lf 7584096333) (lf 7584096333)) (node (lf 2007221) (lf 1130534361105285182) (lf 2007221) (lf 2007221))) (node (node (lf 152835740327954) (lf 900805692213231644) (lf 152835740327954) (lf 152835740327954)) (node (lf 9002857885867424759956) (lf 837769594705231926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 9150666053121420951658) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7010510420318724866056) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 8855491083462813499420) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 8043699252721969889338) (lf 12685107357) (lf 12685107357)) (node (lf 15504007363) (lf 1130491477332590612) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 7010510422517748121612) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 8191102054232423186464) (lf 1409359877)) (node (lf 10847144912193109426215) (lf 1117015860944044072) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7047028745) (lf 1117021358502264896) (lf 7047028745) (lf 7047028745)) (node (lf 13503584177088541540398) (lf 1130511269615927332) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1302667) (lf 136348502523968) (lf 7453367412465659838520) (lf 1302667)) (node (lf 7449600047) (lf 9150404814656219037748) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 1117009264277127252) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 6051162634893771505672) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319063) (lf 7896026204447548293148) (lf 1319063) (lf 1319063)) (node (lf 135802102669479) (lf 900819989488533558) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 1103473177297993736) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 7231952413996934955016) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 918833285130780712) (lf 12819112095) (lf 12819112095)) (node (lf 11732696719620923899950) (lf 1026922978078392378) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 134155788124324) (lf 1130534358286712852) (lf 134155788124324) (lf 134155788124324)) (node (lf 3211591) (lf 999876090070286348) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 774704907143184412) (lf 855774093314965540) (lf 11074183301)) (node (lf 57728185999399) (lf 810742495222071340) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410282221763) (lf 981894678385999944) (lf 120410282221763) (lf 120410282221763)) (node (lf 925745) (lf 137999850209318) (lf 925745) (lf 925745))) (node (node (lf 1812127763) (lf 1008923973604081750) (lf 1812127763) (lf 1812127763)) (node (lf 131953275011216) (lf 9150485879449511854132) (lf 131953275011216) (lf 131953275011216)) (node (lf 5839151127) (lf 9150593986731289870426) (lf 5839151127) (lf 5839151127)) (node (lf 137455329837244) (lf 5903633718300100444168) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 50029725442067) (lf 981870486714056732) (lf 50029725442067) (lf 50029725442067)) (node (lf 31339772813353) (lf 9150566945342316298294) (lf 31339772813353) (lf 31339772813353)) (node (lf 1576329145255452762) (lf 1103512759717183496) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3277089) (lf 5534689831825006821388) (lf 3277089) (lf 3277089))) (node (node (lf 10805829789) (lf 1008906378532012072) (lf 10805829789) (lf 10805829789)) (node (lf 1597507) (lf 1035937872303685696) (lf 1597507) (lf 1597507)) (node (lf 135255904018598) (lf 1130511268676403222) (lf 135255904018598) (lf 135255904018598)) (node (lf 3211601) (lf 8191093040436098662420) (lf 3211601) (lf 3211601)))) (node (node (node (lf 106507) (lf 98965375156276) (lf 7453277330577507614758) (lf 106507)) (node (lf 58827831877675) (lf 1026915279751872556) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 1080973870188331080) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 138000521297968) (lf 2007251) (lf 2007251))) (node (node (lf 10182981046450943836164) (lf 1035953267949748324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824083) (lf 1035926878798266420) (lf 12550824083) (lf 12550824083)) (node (lf 16711868617) (lf 9150621011627589025888) (lf 16711868617) (lf 16711868617)) (node (lf 3162371) (lf 6051252706886319079432) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 8486457122796149047324) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576115739) (lf 1116992771602710582) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321437) (lf 1130500272888872972) (lf 15101321437) (lf 15101321437)) (node (lf 3309867) (lf 6051225687487578062860) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 119852807749672) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1026937269984591936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738601) (lf 1130507970409906202) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539291) (lf 720658410730946582) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 999881586956910614) (lf 286725)) (node (lf 29140078370853) (lf 131948912050216) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 981902372551442496) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500509225) (lf 137999044902938) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1269899) (lf 100059853537291) (lf 7453313359374526644262) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 900814491930394668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120960038027460) (lf 963882478899740748) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023603) (lf 1130514569493037112) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283283) (lf 1117019160754192486) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112869908) (lf 837769590544482358) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1843413) (lf 1080987064327864416) (lf 1843413) (lf 1843413)) (node (lf 3252619) (lf 720650714149552136) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539877081226) (lf 9150566931048665137180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414162721943142426) (lf 981886979388473402) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 1103492968776024076) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 6125039685380314759180) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3359083) (lf 7453232287984164061210) (lf 1335431)) (node (lf 8412526040113556504708) (lf 981902372551442472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 179226167279682) (lf 123153758814272) (lf 179226167279682) (lf 179226167279682)) (node (lf 137454725906634) (lf 137999447556128) (lf 137454725906634) (lf 137454725906634))) (node (node (lf 6346382602072256233604) (lf 1080966174479351866) (lf 7010591507102250238000) (lf 6346382602072256233604)) (node (lf 103365704188044) (lf 9150620983040286703660) (lf 103365704188044) (lf 103365704188044)) (node (lf 184725470445640) (lf 1117004866230616140) (lf 184725470445640) (lf 184725470445640)) (node (lf 8121147447) (lf 1130525565817438282) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 8043555121041219354652) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930775) (lf 981884780365217846) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350219) (lf 1130480481410842632) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 8781397851398063046664) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 94562295316520) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 8043744288718243676218) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 134700106858516) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473723) (lf 855760899175432204) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 828750299346173984) (lf 4630618117)) (node (lf 1035927981061849222) (lf 125352782102568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490487432) (lf 8265060189303468556360) (lf 13490487432) (lf 13490487432)) (node (lf 1080995317913796814) (lf 134701181108260) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927828394321723526) (lf 9329164352) (lf 1071957873766760504) (lf 927828394321723526)) (node (lf 62125695672361) (lf 954862082686713908) (lf 62125695672361) (lf 62125695672361)) (node (lf 186922681647172) (lf 8412724221582542372950) (lf 186922681647172) (lf 186922681647172)) (node (lf 1693419988264484920) (lf 7010393326728413020168) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1319061) (lf 819740902544556060) (lf 1319061) (lf 1319061)) (node (lf 135802505322663) (lf 9150503894947532996662) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101304989) (lf 1103483072902791176) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 7453340364479616499720) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 1026919677798285352) (lf 12819095703) (lf 12819095703)) (node (lf 12819316894) (lf 8855491099955487916090) (lf 12819316894) (lf 12819316894)) (node (lf 7047274535) (lf 1130493676490096662) (lf 7047274535) (lf 7047274535)) (node (lf 3162443) (lf 7010456383720266088468) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 9328656424) (lf 828752498369429540) (lf 1368199)) (node (lf 31338833158153) (lf 9150404810258172526636) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314768067) (lf 8855464086054305038408) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974448) (lf 138001460477994) (lf 1974448) (lf 1974448))) (node (node (lf 14161191059) (lf 1008926172627337306) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 8634040095779488186420) (lf 3557187619) (lf 3557187619)) (node (lf 14430134423) (lf 9150621008329054142554) (lf 14430134423) (lf 14430134423)) (node (lf 14093884494345342271550) (lf 7453160220494521352200) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10404369013426366930954) (lf 1116978477548437532) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 35737953542185) (lf 9150593966940080570422) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610245099679) (lf 1130485979237498892) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260711) (lf 666609713483513868) (lf 3260711) (lf 3260711))) (node (node (lf 15100813457) (lf 102258876825640) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 954875276826345536) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498665) (lf 1130534358420930582) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375445) (lf 999880487445282836) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 8191210135125922136086) (lf 548875)) (node (lf 88253503491431971867082756) (lf 1008916274136809512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 1117010363385823296) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807751488355205353373736) (lf 1130494776672829472) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42334217805837) (lf 1116992772475125814) (lf 7453340380972290916390) (lf 42334217805837)) (node (lf 26941055131661) (lf 918828890439909420) (lf 26941055131661) (lf 26941055131661)) (node (lf 120960037978252) (lf 8486511192379956658252) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859795) (lf 138001058168888) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 128651921178730) (lf 14295408773) (lf 14295408773)) (node (lf 101716973740197) (lf 7896044233139708969014) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711950537) (lf 1035953267077333092) (lf 16711950537) (lf 16711950537)) (node (lf 3547567) (lf 6789140484234552836104) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 8634085118581622439964) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004373065261234) (lf 1053944574500143162) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913024035) (lf 134699570495500) (lf 6913024035) (lf 6913024035)) (node (lf 3375413) (lf 6125057699778824273932) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3506539) (lf 855768598575562778) (lf 1597579)) (node (lf 30239724216359) (lf 117656200593448) (lf 30239724216359) (lf 30239724216359)) (node (lf 179227241136194) (lf 1117018059967332416) (lf 179227241136194) (lf 179227241136194)) (node (lf 69826572574823) (lf 134701180600356) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046286980775231620) (lf 109955995140107) (lf 7231979457584931782704) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 1080958477025542188) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 9150593983432754987092) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 138003608305758) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 8633886960198017777692) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 1053942375476887606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 120410684874907) (lf 1130485978969063432) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 909801896485928968) (lf 3260687) (lf 3260687))) (node (node (lf 8117288054694580748428) (lf 1035922479140667432) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823350956087) (lf 8412697184591615311930) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134550210374361710628) (lf 1103486372243030036) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3277119) (lf 792710507210866700) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 909815092638990368) (lf 9463472261)) (node (lf 31338833174565) (lf 126452293746728) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979607107) (lf 9150539933640156676168) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974385) (lf 1130500274633703462) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 1117002667811340360) (lf 909834883848290372) (lf 10805715081)) (node (lf 11216124826914795126824) (lf 1026919677798383668) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916741) (lf 8486529212276024311894) (lf 14295916741) (lf 14295916741)) (node (lf 2056411) (lf 5682263782215928414216) (lf 2056411) (lf 2056411))) (node (node (lf 12416458889) (lf 8633913981795782049820) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 8043744286519220420662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8265136760400524181660) (lf 1103489669972656136) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326235) (lf 7453367386077380771848) (lf 3326235) (lf 3326235))) (node (node (lf 1318945) (lf 1116991671687872552) (lf 1318945) (lf 1318945)) (node (lf 35738356228129) (lf 1080966173606936634) (lf 35738356228129) (lf 35738356228129)) (node (lf 108203214782563847118798886) (lf 137998775959574) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342667) (lf 6789122476433113088020) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1188989886728839172) (lf 126453166161960) (lf 882795693897973796) (lf 1188989886728839172)) (node (lf 57728186064937) (lf 8043618180232095678508) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634058123378647646346) (lf 8855473093253559795784) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811091) (lf 138003608223786) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 1117012563684425818) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 981883683269722164) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568553951382) (lf 1053962168028708954) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040449) (lf 6051225685288554807304) (lf 1040449) (lf 1040449))) (node (node (lf 102815008792731) (lf 8486403079600620503068) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 8634112154473037873206) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926708908190) (lf 1130491476795719692) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 7231790286609372577804) (lf 3408169) (lf 3408169))) (node (node (lf 2885984291) (lf 1080966172666970152) (lf 2885984291) (lf 2885984291)) (node (lf 1017928978064244931) (lf 1026932871938015296) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66527500755017) (lf 1130493676758532122) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 855765300040679444) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 9518817198302440800260) (lf 3359079) (lf 6051252716781923729434) (lf 9518817198302440800260)) (node (lf 125906229436579) (lf 1117002666804314152) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 1080983764853276736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545429098570) (lf 1130504672277626912) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9887797121271134789642) (lf 900822189384204346) (lf 999890383721447462) (lf 9887797121271134789642)) (node (lf 1351104630041640972) (lf 963864886713696300) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130856783569098) (lf 8634103159368411021388) (lf 130856783569098) (lf 130856783569098)) (node (lf 2040053) (lf 1130514569895690302) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283269) (lf 136348771008632) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 8486340043499488362550) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867253227720) (lf 9150639029324633423974) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3260681) (lf 747672307753074696) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305586188) (lf 8855473069064303984668) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1126004372998078618) (lf 8043681238323460374586) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789635) (lf 1130485979774369812) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 8191093036038052151308) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 738678306798600224) (lf 7158066364012550996100)) (node (lf 10846928735012546469922) (lf 1026943867054456872) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 4899512329) (lf 1117019159478976576) (lf 4899512329) (lf 4899512329)) (node (lf 13503584177088541573222) (lf 1103486373316771876) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1187975) (lf 125353654517824) (lf 8191210153817619808312) (lf 1187975)) (node (lf 7449468971) (lf 8264961099116549947444) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 9150621005030519259220) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 5534653800828964536328) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416376981) (lf 819740898383806492) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091735) (lf 8265042165009354391606) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224362949183415074970) (lf 1130491476527284232) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 7453277314084833198088) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615890572) (lf 819754091852234792) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823216672815) (lf 9150566947541339553850) (lf 69823216672815) (lf 69823216672815)) (node (lf 134155788370116) (lf 1103503964429336596) (lf 134155788370116) (lf 134155788370116)) (node (lf 3195205) (lf 7231979437793722482700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 8191102056431446442020) (lf 10000375941)) (node (lf 26940786663433) (lf 1117024657037197352) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328519691862294538) (lf 963880279876485192) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 925801) (lf 1130511269750145062) (lf 925801) (lf 925801))) (node (node (lf 1204243) (lf 1117004867103031372) (lf 1204243) (lf 1204243)) (node (lf 11879678096) (lf 1116991671687970868) (lf 11879678096) (lf 11879678096)) (node (lf 9003002017000365523092) (lf 1117010363788755030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 8191020976244990836744) (lf 2007261) (lf 2007261))) (node (node (lf 828750302433935496) (lf 918820090991345692) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653868811560468630) (lf 963870384271835190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 1130525561388253192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 909801898499457032) (lf 3178785) (lf 3178785))) (node (node (lf 1297089473536073756) (lf 918834384642424872) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 35737953509409) (lf 963880277192015936) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108016365720846502) (lf 1103486372377247766) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490125) (lf 6789140490831622602772) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13490069641) (lf 1026915282369413164) (lf 909818389160345638) (lf 13490069641)) (node (lf 89464347826477860678565896) (lf 963864884029161516) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5167996941) (lf 9150639012831959007304) (lf 5167996941) (lf 5167996941)) (node (lf 2023669) (lf 1130507971886301232) (lf 2023669) (lf 2023669))) (node (node (lf 46731190509573) (lf 123154363039840) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388643) (lf 9150611980239078457396) (lf 12282388643) (lf 12282388643)) (node (lf 15101255881) (lf 8486529217773582450784) (lf 15101255881) (lf 15101255881)) (node (lf 925793) (lf 7231817306008113594376) (lf 925793) (lf 925793))) (node (node (lf 120409073885339) (lf 9150503880653881835548) (lf 120409073885339) (lf 120409073885339)) (node (lf 136351858475188) (lf 9150639002936354357302) (lf 136351858475188) (lf 136351858475188)) (node (lf 794719) (lf 1130494775330652172) (lf 794719) (lf 794719)) (node (lf 3195179) (lf 8781316788803793485836) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 112155286831144) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 112158642372672) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 1130500273828397082) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440987) (lf 6125012669280108625942) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 738675008263716890) (lf 1335429)) (node (lf 810742502000967812) (lf 112158642372648) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167501956) (lf 1035951066443415616) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407411962059) (lf 1130514567882424352) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552868493) (lf 981886982677020730) (lf 855785088431357994) (lf 112711552868493)) (node (lf 103915728511117) (lf 8855446056262632734764) (lf 103915728511117) (lf 103915728511117)) (node (lf 7584096329) (lf 9150621000632472748108) (lf 7584096329) (lf 7584096329)) (node (lf 2023543) (lf 1103503967650562116) (lf 2023543) (lf 2023543))) (node (node (lf 152837887811602) (lf 1008892084880736284) (lf 152837887811602) (lf 152837887811602)) (node (lf 9002839869819446395028) (lf 900819985864589366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154224275530) (lf 1080992561886003306) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 7231871349203642138632) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186389) (lf 9150638988642703196188) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058221) (lf 9150503897146556252218) (lf 12685058221) (lf 12685058221)) (node (lf 15504007331) (lf 1103472078591655956) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 7453232280287582666764) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 747685506053357600) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 123153758814248) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047028805) (lf 128651317035072) (lf 7047028805) (lf 7047028805)) (node (lf 132507192090855) (lf 1103492970386636836) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695883) (lf 136347495432203) (lf 8191237175415384080440) (lf 1695883)) (node (lf 1450033) (lf 819754096684089396) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8486484176279750525014) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 6124949611188743929864) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376969) (lf 8264961085922410414108) (lf 12416376969) (lf 12416376969)) (node (lf 105015642841255) (lf 7896125297933001785398) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853197) (lf 1130494775062216712) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 7453313342881852227592) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 954862082686615592) (lf 14966595743) (lf 14966595743)) (node (lf 11732696719070832541742) (lf 8634112156672061128762) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1892455) (lf 1130488178931875862) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 6051207677487115059220) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 85771235622940) (lf 882795691481841700) (lf 13221666949)) (node (lf 57727112241161) (lf 9150395803058917769260) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206375243971) (lf 8486511190180933402696) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974510) (lf 1130534359494672422) (lf 1974510) (lf 1974510))) (node (node (lf 5570224147) (lf 1035945571368353878) (lf 5570224147) (lf 5570224147)) (node (lf 16107577488) (lf 9150503893848021368884) (lf 16107577488) (lf 16107577488)) (node (lf 7986733143) (lf 1008926171754922074) (lf 7986733143) (lf 7986733143)) (node (lf 8523735135) (lf 6124994647185017716744) (lf 8523735135) (lf 8523735135))) (node (node (lf 50031738724379) (lf 1008892084880932892) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136309) (lf 981884782781349942) (lf 66524279136309) (lf 66524279136309)) (node (lf 1576329145188302934) (lf 1130534357481406472) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3326241) (lf 5682263784414951669772) (lf 3326241) (lf 3326241))) (node (node (lf 123705863954589) (lf 1026920777309929512) (lf 123705863954589) (lf 123705863954589)) (node (lf 565315) (lf 1053952271081603136) (lf 565315) (lf 565315)) (node (lf 1108016365720846502) (lf 1130514567211335702) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244369) (lf 738671709728833556) (lf 3244369) (lf 3244369)))) (node (node (node (lf 221195) (lf 1026919680415924276) (lf 792724800862027814) (lf 221195)) (node (lf 58827831894059) (lf 1035922479140831276) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849541) (lf 1117002667207360584) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007219) (lf 1130534360165761072) (lf 2007219) (lf 2007219))) (node (node (lf 10537312403) (lf 1117018061242564708) (lf 10537312403) (lf 10537312403)) (node (lf 6863008549520194945170) (lf 9150639001836842729524) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761481) (lf 1035951068054077536) (lf 1761481) (lf 1761481)) (node (lf 3187075) (lf 6125039683181291503624) (lf 3187075) (lf 3187075))) (node (node (lf 6862900449933387776138) (lf 954848891365916700) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 900822184887844922) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321377) (lf 1103483073171226636) (lf 15101321377) (lf 15101321377)) (node (lf 3375405) (lf 6125012663782550487052) (lf 3375405) (lf 3375405))) (node (node (lf 15235080355) (lf 123151745286184) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342723) (lf 1035944469373550656) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139051561) (lf 1103489671180615706) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162463) (lf 6789140491931134230550) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 792716004769005590) (lf 548869)) (node (lf 55528357437477) (lf 136347495432232) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342661) (lf 1008923970718318656) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751488355205487820872) (lf 1130534358689366042) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1663115) (lf 100064886784054) (lf 8191183122324250886182) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 8265060173910305767468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713499443340) (lf 9150566957436944203852) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056419) (lf 1103503966845255736) (lf 2056419) (lf 2056419))) (node (node (lf 12147990677) (lf 126452293746699) (lf 12147990677) (lf 12147990677)) (node (lf 11363446580124630417428) (lf 7379535399074901999670) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16711852233) (lf 1117015861346893920) (lf 16711852233) (lf 16711852233)) (node (lf 3318163) (lf 6125057697579801018376) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 981870489130188828) (lf 1286173) (lf 1286173)) (node (lf 105016045559963) (lf 1008908577555349562) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181475939) (lf 1130514566540247052) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 6789122472035066576908) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3391851) (lf 8191102050933888303130) (lf 1597575)) (node (lf 1026919682631049348) (lf 1008923970718318632) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 179227241021506) (lf 1035953265466703936) (lf 179227241021506) (lf 179227241021506)) (node (lf 1957999) (lf 1130534359092019232) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 1116994971498381370) (lf 7231952435987167510576) (lf 7526974222789667537028)) (node (lf 846773498580074636) (lf 9150638997438796218412) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1513271053890715720) (lf 9150548947436481200212) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 8523800679) (lf 138002266128458) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282159251) (lf 9150359765465805717532) (lf 12282159251) (lf 12282159251)) (node (lf 31339772698647) (lf 1008906378532094006) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 1103463281693196296) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 792708304429465608) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 963864884028997672) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244535) (lf 8265105217603160948794) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 137998641741844) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 882782497342308364) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 7231979448788838760480) (lf 2483200005)) (node (lf 126456052375686) (lf 1053968763756265512) (lf 126456052375686) (lf 126456052375686)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 131957436268750) (lf 1103512761596231716) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 9731940489) (lf 918844284475113544) (lf 882809987549134910) (lf 9731940489)) (node (lf 62126769446957) (lf 963869282075672628) (lf 62126769446957) (lf 62126769446957)) (node (lf 186922681647124) (lf 8486511197877514797142) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130745) (lf 8190984947447971807240) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416360585) (lf 837755296893321244) (lf 12416360585) (lf 12416360585)) (node (lf 135802505322647) (lf 918834387998048310) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804045) (lf 1130504670667014152) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 8191210127429340741640) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 1035926877187244072) (lf 14966579351) (lf 14966579351)) (node (lf 12819284126) (lf 9150639005135377612858) (lf 12819284126) (lf 12819284126)) (node (lf 7449927779) (lf 1103473178237517846) (lf 7449927779) (lf 7449927779)) (node (lf 3195211) (lf 693635713455046676) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 116557292929064) (lf 7231979450987862016036) (lf 1122313)) (node (lf 57728185999397) (lf 819749698637578284) (lf 57728185999397) (lf 57728185999397)) (node (lf 8043708269824413548682) (lf 9150611991234194735176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 134703328297002) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 1035947770123173978) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 9150548929844295155764) (lf 3959873587) (lf 3959873587)) (node (lf 16577716439) (lf 1035947769519194202) (lf 16577716439) (lf 16577716439)) (node (lf 1040505) (lf 8191029983444245594120) (lf 1040505) (lf 1040505))) (node (node (lf 85232590957988797898440714) (lf 85770363207708) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 66524816023605) (lf 1008906380545622070) (lf 66524816023605) (lf 66524816023605)) (node (lf 1008928926708973774) (lf 1103466580496564236) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863))) (node (node (lf 1008894837821505680) (lf 981886979388424232) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 963882476215304256) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642343) (lf 1103469879971020826) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391829) (lf 792714905257377812) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 855766399552307222) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1026930672914726952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 117656200593472) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925227) (lf 137999447048224) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 100064887291958) (lf 8191210143922015158310) (lf 9887652997285959254020)) (node (lf 24741897609229) (lf 954857687458938924) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8634085144969901506636) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 1103512762938409016) (lf 1859763) (lf 1859763))) (node (node (lf 14295670933) (lf 1117024658312331376) (lf 14295670933) (lf 14295670933)) (node (lf 99517816152213) (lf 8043618185729653817398) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843401) (lf 1053967665586847844) (lf 1843401) (lf 1843401)) (node (lf 3178761) (lf 7010501413119470108680) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 1008892086894460956) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 1080966172667019322) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181459491) (lf 137998105378828) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 6789140486433576091660) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3162479) (lf 882790196339834906) (lf 1335443)) (node (lf 56628003282983) (lf 1080983764853276712) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 125352782102592) (lf 1646665) (lf 1646665)) (node (lf 62129856897071) (lf 137999715483684) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385035) (lf 119856096297024) (lf 8781505959779352690736) (lf 385035)) (node (lf 7449485359) (lf 1116987274044571692) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1008922873220038740) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 1130534363252768862) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026205551422750854) (lf 9150395794262824747036) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091763) (lf 1080963973643763766) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029675210) (lf 1103466580228128776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 999873890375516168) (lf 3293455) (lf 3293455))) (node (node (lf 8117414157133615939732) (lf 1053936877918584872) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638576148527) (lf 8486484160886587736122) (lf 34638576148527) (lf 34638576148527)) (node (lf 1603336999258325028) (lf 1130507970007253012) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 7010591487311040937996) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 999887085186564128) (lf 10000343173)) (node (lf 22542605918217) (lf 1080992560946429992) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256454401242972170) (lf 954873080621727816) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7584211049) (lf 1103483074916057126) (lf 7584211049) (lf 7584211049))) (node (node (lf 11879456905) (lf 1117002668079775816) (lf 1071964470836527172) (lf 11879456905)) (node (lf 11216124835161333678124) (lf 1035926877187342388) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 117112149942421) (lf 1026938371241181270) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056379) (lf 5903624711100845686792) (lf 2056379) (lf 2056379))) (node (node (lf 1319049) (lf 9150422815860589019164) (lf 1319049) (lf 1319049)) (node (lf 9076653869361651925142) (lf 8265105215404137693238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1130511267736879112) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 8191237149027105013768) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293661) (lf 98964502642728) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 1116994970625966138) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 1130500273559961622) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375437) (lf 7010483405318030360596) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1188989886728839172) (lf 136348770959400) (lf 999889284209819684) (lf 1188989886728839172)) (node (lf 57727649128457) (lf 9150422824656682041388) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058124478159274122) (lf 9150620998433449492552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811059) (lf 16442523690) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 119856096591962) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 8634085131775761973300) (lf 12148170915) (lf 12148170915)) (node (lf 14430150857) (lf 9150666044325327929434) (lf 14430150857) (lf 14430150857)) (node (lf 991345) (lf 6125012661583527231496) (lf 991345) (lf 991345))) (node (node (lf 120407194837147) (lf 9150485866255372320796) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297269) (lf 8855473083357955145782) (lf 136901614297269) (lf 136901614297269)) (node (lf 1008928926440472734) (lf 1103472078054785036) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457321) (lf 7453151215494289850380) (lf 3457321) (lf 3457321))) (node (node (lf 2886000675) (lf 1116994970222805032) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1035940071326974016) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 1103473178505953306) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539285) (lf 7453367392674450538516) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 6125039693076896153626) (lf 1106053)) (node (lf 125906229502117) (lf 109959619084328) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1117012562409111616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545429098538) (lf 1130507970812559392) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95117487743109) (lf 918836587893719098) (lf 8781650069469870669862) (lf 95117487743109)) (node (lf 1351106279510409228) (lf 8634058105779951190060) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6510190665) (lf 9150611993433217990732) (lf 6510190665) (lf 6510190665)) (node (lf 2007269) (lf 1130525565012131902) (lf 2007269) (lf 2007269))) (node (node (lf 7822230220957683957892) (lf 810733698323644444) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 8633913996089433210934) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 9150666050922397696102) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 6494001586253917896712) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 9150620974244193681436) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107381) (lf 9150485882748046737466) (lf 12685107381) (lf 12685107381)) (node (lf 15369789603) (lf 1130488178797658132) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 738667311682322444) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3342703) (lf 6789149504627947126816) (lf 1089541)) (node (lf 10847144907794660253730) (lf 1053965465221333032) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 860233) (lf 126452293746752) (lf 860233) (lf 860233)) (node (lf 13503521126143666995246) (lf 1130507971080994852) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1302673) (lf 126453166161984) (lf 855785091249979448) (lf 1302673)) (node (lf 4228243495) (lf 8486322028001467220020) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 1035944470984310868) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 5682227753418909384712) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237141) (lf 7379517370382741323804) (lf 1237141) (lf 1237141)) (node (lf 135802505339063) (lf 8855337975369133785142) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956382669815962) (lf 1103472077786349576) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 792708308187611144) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 98960341893160) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935570990) (lf 981886981804605498) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 134155788370084) (lf 1130525562193559572) (lf 134155788370084) (lf 134155788370084)) (node (lf 3227973) (lf 855760901994168332) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 747687705076613156) (lf 11074117765)) (node (lf 57727649128487) (lf 131949851967528) (lf 57727649128487) (lf 57727649128487)) (node (lf 113813212455107) (lf 8265123239698251857992) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584161841) (lf 1130514568285077542) (lf 7584161841) (lf 7584161841))) (node (node (lf 1543675923) (lf 981902375839809622) (lf 1543675923) (lf 1543675923)) (node (lf 16107577516) (lf 98964502741044) (lf 16107577516) (lf 16107577516)) (node (lf 1761367) (lf 8486511200076538052698) (lf 1761367) (lf 1761367)) (node (lf 2007229) (lf 666607518621007880) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 954848888547180572) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 8265123229802647207990) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 134699302060040) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211553) (lf 999873891047030792) (lf 3211553) (lf 3211553))) (node (node (lf 158336117375009) (lf 963870381587218472) (lf 158336117375009) (lf 158336117375009)) (node (lf 4362543137) (lf 1008916274136809536) (lf 4362543137) (lf 4362543137)) (node (lf 130857387704486) (lf 1130507970141470742) (lf 130857387704486) (lf 130857387704486)) (node (lf 3539277) (lf 7010501419716539875348) (lf 3539277) (lf 3539277)))) (node (node (node (lf 900799099506311300) (lf 1035922481624170540) (lf 999890383049932838) (lf 900799099506311300)) (node (lf 32438747504683) (lf 981879282807078956) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 1053952272424058952) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 1130514568956166192) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 123153758814219) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 1026919679543509044) (lf 12282388627) (lf 12282388627)) (node (lf 16711950551) (lf 1026943868799320160) (lf 16711950551) (lf 16711950551)) (node (lf 925761) (lf 7453178234893030866952) (lf 925761) (lf 925761))) (node (node (lf 120407194820755) (lf 918820094346887196) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 1053942376819408950) (lf 1531963) (lf 1531963)) (node (lf 6510338081) (lf 134699569987596) (lf 6510338081) (lf 6510338081)) (node (lf 3244331) (lf 6124994649384040972300) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 116553870213160) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 963886874261880896) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227497) (lf 1103483074110750746) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473755) (lf 6125039690877872898070) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 747682203357724698) (lf 1597573)) (node (lf 1026919682631049378) (lf 1008922871206674472) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5839069251) (lf 1053965465221333056) (lf 5839069251) (lf 5839069251)) (node (lf 1126030764498763978) (lf 1103503965234642976) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 112710479093893) (lf 1026922978950807610) (lf 101162049536042) (lf 112710479093893)) (node (lf 103365905588388) (lf 1008900882987483180) (lf 103365905588388) (lf 103365905588388)) (node (lf 184724396539976) (lf 9150639015030982262860) (lf 184724396539976) (lf 184724396539976)) (node (lf 8523817079) (lf 1130525565414785092) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252047979033059346) (lf 1116978477548240924) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9002857884217955877012) (lf 918834384642506806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275482) (lf 1117021358905032810) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 7453232278088559411208) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 1053928083168247836) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 918836587021303866) (lf 12685058205) (lf 12685058205)) (node (lf 15772442819) (lf 1130493676355878932) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 8191102043237306908684) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 828750296124833824) (lf 4630585349)) (node (lf 127005875298467) (lf 1035953265466703912) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899512329) (lf 1117024657037197376) (lf 4899512329) (lf 4899512329)) (node (lf 132507192090831) (lf 1130514568150859812) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302663) (lf 136348770959424) (lf 882806689014251576) (lf 1302663)) (node (lf 35737416622121) (lf 837768495193604148) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 8634058128869695373398) (lf 14698569875) (lf 14698569875)) (node (lf 1117028512710705334) (lf 630578717441228808) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1237129) (lf 8486322014807327686684) (lf 1237129) (lf 1237129)) (node (lf 105015642841239) (lf 8043699250522946633782) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 134699301552136) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 8191183105831576469512) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 963869282075574312) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309471) (lf 8855473085556978401338) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047274595) (lf 1103469879702585366) (lf 7047274595) (lf 7047274595)) (node (lf 3260743) (lf 675621314945531924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 94567328481320) (lf 6789194542823244169252) (lf 13221798021)) (node (lf 31339370061861) (lf 810742499382820908) (lf 31339370061861) (lf 31339370061861)) (node (lf 129207314784459) (lf 9150593976835685220424) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175186096) (lf 138000520839210) (lf 16175186096) (lf 16175186096))) (node (node (lf 10134659219) (lf 1117010364392734806) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 918833288486420532) (lf 1466419) (lf 1466419)) (node (lf 6376054807) (lf 1026940570264436826) (lf 6376054807) (lf 6376054807)) (node (lf 8523735103) (lf 675614713715015688) (lf 8523735103) (lf 8523735103))) (node (node (lf 50031738707987) (lf 1026906483658850332) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558569) (lf 8412724203990356328502) (lf 35737953558569) (lf 35737953558569)) (node (lf 123710025195735) (lf 1103463281961631756) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195173) (lf 5903624713299868942348) (lf 3195173) (lf 3195173))) (node (node (lf 15100813471) (lf 1035927976698888232) (lf 15100813471) (lf 15100813471)) (node (lf 5033730115) (lf 1080973869248479296) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 1130525562327777302) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260753) (lf 6789149498030877360148) (lf 3260753) (lf 3260753)))) (node (node (node (lf 352267) (lf 1035926879670681652) (lf 8781442903887011250214) (lf 352267)) (node (lf 58827831861283) (lf 1053936877918748716) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713566560397) (lf 9150539935839179931724) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 1103486374658949176) (lf 2056439) (lf 2056439))) (node (node (lf 12147925139) (lf 125353654730852) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 1053941277307781172) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 9150639026026098540640) (lf 2040023) (lf 2040023)) (node (lf 3195139) (lf 6789122469836043321352) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 8265105201110486532124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 32439015923739) (lf 918836583665762362) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304993) (lf 1103486371706159116) (lf 15101304993) (lf 15101304993)) (node (lf 3440941) (lf 693631311247785996) (lf 3440941) (lf 3440941))) (node (node (lf 1017911383462019235) (lf 125351036977192) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 125907571876035) (lf 1053958868151468096) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642313) (lf 1130511268944838682) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244383) (lf 6789149499130388987926) (lf 3244383) (lf 3244383)))))))
set_option maxRecDepth 524288 in
private def p38739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37e48f0c0db23bf046c8eec73b0e0a476e39580b0a3b31cbc16787898e0e1e228ebc007084d47561579166a3a701f403f8df2a3a3020c0d1915ea39f214439b427984f2473603286870cfe472e2e98242a38700f48d4c06922d302c4523d1690e1d27ae06d89ad81621cac382873b09be048a3cec0b10e561c1439d91c30785114e0328333048109e63698083053e09dc36886cd0d960074017803323161e748b780b7018607240dd80a9014a11bc0d78471030e09e40e289ac84f300bc8c581e900fe0ad44f58a47235237d473c8e7701b6146c308845304f2058a8e2c8330e9146a6130825f0516469c74281471aa1469e15a807f0c220a0c54bd1a70ee9291e6f68e43235238fa4f5c6d3053e1b3c4f483c906660d0c6e98dcf04be37124f4c02f231600cc36686cb018607240e2846f1b9e37146de8ddd1bbe0a2c308851b152d26b64f48dcc8f3b1b4c14f82770d9e450c1a1823f135a291c4f58dcd23661e7404180330d9a1b2c237802f2316007403280a5018a061c0e489e8948f1b2c5238a530c5a19845274e3b9c7610d469c49eb8d9e09ec4f8863113d526b636589af136618c44d649e99cbe37cc7368e6b055e01f48d442778d9e0f0c1908701068637948c98e27238a046c39d87050e5609dc739807f0da21b3c36583c503923abc2c08577016228dc13e89e8a39316f421651c783820f128e2c0d501b6462c703427784ee1c048c68e911c92099c758518d8d9e0ccc1e1470184ee392472e870104a23ac2380ce5d1ce60ac403f86cf01621cac3828763238d09de38082770d9e0a6c7398e7d00fe0aa48b781c9038a07040dd8eaf1bca381c71380b10e561c143b191c51cba46348e3d16d237f0c841e1518d84aa094c6ae8e91237e46328e2d16f0e0209dc739807f053639f415481c51bca02c439587050e76070470380db017e07d412091c38642046a8c1d1830ec147060998dbaa37f05340a38e27031236ea8dec199233546ee01d8068a37321443b047018e0202ec8b747019b26464c713807b0da61b4473991b922de02fc0e481c503823abc6f28e070362062c06d86cb231a02c41588e5d04820c8408d87370e721bf438087550e8a074c0b181610aa609f44cf51b9a2de364c13b91931c4e00bc8c58e07031639cc36982a503ea3974158803300f61b3436580c3039207142378eaf1bca3aa48d4c0db0a3646a28dbc8530e8946d636982a2a3671b3c8a851b190a21ee28d7c0b10e4e1cac37e87050fb21ef424f8551084946b63a291ab90a61ca28d4c1630e8a469e3808a918e5202c213bd193152239cc713916f016e07240e281c11d5e3794703916104ed09e63a488330f9509de06d807f0d9e1b34365918d016209dc13c8bc902c22ec43a185530dfa46963aa81d2a31b036c8c651a380fe0aa41ea91a0a2f345e439751a183a2467e05891690ea9467609981aea3371b3c3669199810a06028b0d1610316020c6c95197878a465605b82d4a3271b3c8c8c1bb0789463e06d80b1231b1c9c394872b0dfa1c0438287550e8a1cec0e981630aa204728c5c1c1228d462639e88330ec9461e08d8069230b1cdc8c1c8510e1d46061b69142a2fb1d5c549c8530e652a468b78a91152645f2548c6cd0d1219fc0e481c51d5e379427684df152145fe42c883aa2fb1a2433f81c9038a3abc6f284ed09be2a52884c087221108361808047041945ee39f81ef22f308d48bbc7070ecd2a4e36886890cfe07240e281bb1d5e155c2a984ed0b022a4a413c855104d45d63b3916b81621c1c39742278d9e1b348b5421f843e007411351738d9e45c619a83c2a2df1b3c1e2516d83de08d28b5c0e7030945a64288726a2cf0b2c8b2c78522c71bf439380b0a2c3061c0c4818b1b76364c8afc055014945768aa8e48a2b71b344d989a90aae154c4d384f91355456605b83c8a2af01948aac1f50481454e03281f50485454605b83c4a29f1b9c8a6c6f31505452e00f9149806608728a3c6cf0d9a45160428184a2871b3c1e151418d9e1b2c325879d81860f12386c70d0f3944ce899879ea27f07ec0fe8692a27b04ac1a8478f90aa1e3a89dc69b05d60c6a89cc1c9078944de8858034a26b0e6c08391348f3321643cc51358d2a0bb41b9831aa26721643c651318d320bb4087831aa25f12b4263512d8a7a1b6a41fc83f0ce51d3e3a787e990961fa23d3c7f9100e1e9a895c7e50fe321643f8512981a20b52893c51f224b19cc3fa884b107d0e4636783908f23212c3c851238a7a117c24251218d560eb4195511f8956131288ec01b0062105288dc1f7222d44663b088510f090e4e36783990725445e3678392a22b02dc05c856ca2271efc888c8330e79443e1cb82ed0631443605e80c10069442e0fb81f90d254426247846ea20f1974882c4930189440e07284c0a203150c24450ff837a15a287ec03107ca0f9c08b830f0d2543ee42887fca1f3150c24650f795060e645c950f58d961b3c5e450f380c2033c03b50f181a20b72877c49f21db1ee4875c8510fb143a607f8211006915ae6a8851b1aa9159e2b580c30acd439e10d8215006943962a590e387421b6a870c54b0db5437e424880b90aa202a86ec5430db5436e225852090af216442b44b58d1a1a0c12085d8896712cc25a8034a1b30b9c1d38380a1af154486ac4af0a39434e118835f04e5) (ReplayFast.packedGroup 6 0x48dc144873d1be6474c41982b117ff1de4141492d8d96258c379899c859f1b4c36880f3035e37a43cf8ae506da0d5c93586cb0d9e0b3c4968963129a0f3c91c8dfb04960ccc6f842cf81e649046f4879f15ca0db4190926b0d9605040a98dbd1a6248dc13082550e6e37b46f8885100ae0ccc0fa87851bf6087415683cf05120b3c3748c3c95cb03cc3cf926b0da61b443658df915ca0d941b49271035e30ec4b1850b01ee2ffa908c08301960a6c90852718d1619fc09d8ae9a3260d3a572c0f30d161b4c33b831b0d962b9457e86e715fd2b9636686cb15d22bfc27f851115ca159c2ab8e028e0f1c1c3f1525b875648e292ac2270d96030c0e18647244b377c3718de48edf20e43b750f58cfe1a2409d84ec96b310e4523c0b1148e01aa5a8c01b009a06d40c1479f8f3e49649314aef84c237b245cc6d30da202dc0db927105a91e7e36586cf0f3e43d43768b8c8f3f1b2c3cf8b2d0f3e1b2c36782e716a22d6410083c311720d5c577922515a12bbe45c86cb06e6495245ccdfb0d9622e436986770d9a1a2c3678e8115de496c18d5271853606d25acc79f0da619dc3458b59063e1b3436586cf078622e46fd925b81fe041c0c14b598f3e49ac33b86870d961b3c1e18ad11c6e08242db8c2895df49ac365836306b62bf428886eb15dd1fce42a87f296a31e7c3658c3c8f3f49ac33b86870d961b3c1e18b511d022d6417383830f3e21643c686f324b60dcc3768aff0606080410485b71a1d496e36586ed1a3d2dde37c8d0096b31b2c92d4b518d9e0f0c36686cb06d60d7c5ba8b7716b213fc2888b510ace155c74b526b8d9649ac529526f8e5e02c2936cdfb044e375a935c6ed14051f9e42a87e6946f1bac51b526985c60c12933c2e3070549762378e94a4b31b2c367925d24b243d2931c6cb0d9e498a932c6531789498e92e8b8ca4c345b46f9525f9be237ec345867f0d961b3c6de835506522c5c92ec6cb24ba0e9c1d88c3ca4bb1b2c5bb83ab1659496e3768b76a4b30eb458b525785c60c0a92ac6e71875494e61e92518de6347a113c1bf044d493604286cd0d9e4932927c0850d9a1b3c01c803b1b0236bc926c0e10336060a925c2e707620e0a8f5c0c923a11cce39988530e21363e6f986111c01269e36789a7078929d66f882531bf115ae2b58d3093d71b2c24989a98cca191a4d3cd8f0d9a19fc3678689038207140e481bb23a60f0c276832114ea47ac4f589b31352155c4d349eb857e492c6e989eb1bf1492e13683d51c4929d63668a83134a29dc53a855724933a241368eaca48f0aa41558e4aa48b124c2b6523f818e480a91ec0e12315363e8c986d30da248f48b781c10392363c8adc14b035d363e91f80c3016e02ec922814722be363c923818b1a6a38848ad826f1c49491e6988e0322b609bc7024d8f9a4a362c8ad826f1b1d457e05b80bb22bd491636886cd0d964904921c0a50156007c02c846f0909490692092431ac206246b45243831e062c6cb52419b3637a40c68d6ca47f24a43738926a47b1b3c1b883c2a4771b2c321864d23b10c5618a821ca4730b8c91252378236036c06b8d96a45f1cb4058477390a21dca8a6d14d155d4876917921d1af148d60f785cb047948ce4228762a463046c6e6522f85220a34717522d8eb248ae4228712a44309548dd479d8d9e45c413c879d00fe392a3cec2791b92488413b82af0d9e1e72914c6111cad489e05891e70245488606a80db2441489618191330705488e42c879ea443462c6f8521f98761b9c61e521d851635c290dc5cb1cad4866429871ca2cb459416652178b9637c28bfc67322fe202290ac6dd19d9484e316862919d9484602b80a4a41f47fc901520d90a61dd28f2d1e50ec5482e3158ce6a41302c404892078e4e214438d520580b202a2901c083009a0292900c6cf0d962f0c3158bbca3ff1b4c368813923391d8636986d1009a013c0d9470b8f861c1e058870b0e611bf63b087670dfa1c1c38787c123ad47f615791d31a821c1605887270e561bf4382870f0f7a475e8eb806ca3f702c4213872b23f321143de51f7891e15c28fac6cf0d1619fc1a883c2a3e30f848f1c4df0859463e2e5842693d31b3c8df49258c220f8428d8454844f0214113427984f209dc36789251af2464472f807b055e1b3c70783c3078a0d0c0e481c11b9a39b48c78df2924b09dc13c8925236a1b4c36886cf00fe0ad44f4919307860f141908343039207040d891f123c60a348fa8dc11b7a0f540c58922a3eb0ad403f80b10e561c1439d811b23e6036c70151f389be04828f8cd6523c235a24f6ca4f04f627b28f7c0690006046a8ecd1d9016127a613b82790d9e35ec8c889e8a39b1c148d3c73b023527a615a807f0d9e38441e183c5068607240e08dcf1cf2463c6fa4925a36a019436986d10d9e1b34365833323260f2412080bb018607240e0803303d207d40d8846f13d2469c7088df51af638c472f8e791cee062c28d828f1249469e8e991cd23de469c145828d1ae147be1578e1d1b0e3804752918f8316463a8e6c6d30da206c43668d791c5e37cc7078e6b1cda0a440c5851b124927a60e280bb13d2373213cd1cd04f147b6422873a98671b2c6208c390c6230ca8f5ce2107aa3a228f4c6cb140628243158a04a3c70abc8f18dd2a3cf1cec8f2c8450e5547360fa91cca3c7)) (q (ReplayFast.packedGroup 6 0x475c224515d864202fc8ae52a19172192a8ebc0bf048e22e62de91f0889308ac0ab890d0382089c6e48dd71b9a01fc15980b10e4e1cac42888450e1e1ef42248321254237743088de51172475a950c0c3017e02ec36686cb08de00cc1ed83e30492376c2de928b886a109a224c2270386377c0e08dd7045637246e682b3036e370403f80b10e5e200c41a872d10661eb439588450f7a1c9c428870f02ae243406180bf01761b34365844923ae37943718611077637741e7846f1b9e00cc94592998b7a090a8ebc0c30d96192c2de8de30876475a224c2270892373c1378de28893089c0e18ddf0382375c1158dc91b9a0acc0db8dc100fe02c43978803106a1c9c42887d9018602fc36584491b8a07d412185bd251637943238de30c9a10ec94ac57709494a2e05b86e30c76495632682dc8893089c22448b9844e08ac6e480bf22aa3714224c2691bc508ae0ab890d0386070411380c301761b34345867f0d961b3c114835504564a2c6eb8ddf056e495494c88b90162359439387290e5600e44288853108a1c6c37f87631b9a07bc224823d030616f40c3864b011e379413d86e31635495611381c12516375c15b81b71b8208ac345867f04520d540ab890d1b9e09541e7888524a947be8b68e0ea30f47bc4018767046a003c0029186a51708ac0e1928b252a0adc95091ef10061d9c8b68e6ca3df1c5c39f91eea5434a2c94a82b704564a84419872d0eca08d400580b0a5434a2c94a822b044e0704345867f04520d5495092a32552278a8f2d1e504754aa633f8229036e030c34386cb0dc6389c953c5d90c954a86945822b044e0704345867f04520d5436689d8a52b08ac11381c10d1619fc1148355036e070c05d86cd0d9e493c70b8e9700d21c3c389871510a2211441987370eb24a8c08d812116ba03542aa92a0a517070412e8e99252a0974115822703821a2c33f822906aa39c49458833254a06dc0e18e2525463ab2952c6cd0d9e2d741d58b0ea5471d6c39e80bb0d9a1b3c08d812101aa1544950c183253f061c0e9529584ba4a54738529d90661eb294ac22b036e4a2c419873d0eb63894947c0bb0d9a1b3c08d81d101aa4a52115c1c104560ca4947889184ba3a62115c157121a06dc0e082270d9e37046eb82b704564a3412a83cf24aa22441d888c2a4ab089c0db8dc10382375c1e786cf0162459c39388510f0a3734168827b0c9a49545c9422b844e22e46b280390382375c15b929901621ca442986ff0e4e2144387871b02ae243405b80bb0d9a1b3c034822b0892060c0c3808f25370a2416a4449844e06dc6e080c301761b34365803101aa038423780151b2a3774224818f012122e611381c11bae0adc94c80b10e4e2144387924d1b2a00ec034824f1b8a22e4908529980fe3732947c1c10652493c034870f10a21c9c39b928f252f0ac47325295830e060a947c1c103863a5c9478daf2527035c948c4df02394a3e0e0924d1b0201ec058528d9cea0ca46e748b9844e22e46e2528b856201fc917528981b601fc1be8329250f058493891ed0e8d496692c8b8ca357005405891ab0dfd1dee401877aa2d71ebc1db837d1c091ebe8b587aea5074a0c703528588de38fa941c37d1ce54a062378e768f6f21143db47c38f621f0a903d207016146b61be80b1235a0582875c0b1094a43ac393473380760624035873301f149fe72f837d1ce949f606582d4a4f748b40e8445383ea114a6cfc0390076367c6b092111b5149e6047927580d649ce915871ea4e3036c08d526b86fa0a02718c0d11c61494e36791c69c6306dc8a38023005e089c042868b0cfe464c93c835495d301fc140490d921a1b9c5744181810a1b4c36886cd0d9e0b5405b80cb03022bfe8a380e103692ba616782270f3e1a2c33f927115d2243493a879e95530b0c1628c38921b0b3c042879f0da619dc366868b0d961b3c93981b70302065c4868aff06360dbc929490d859e49cc0db9147005e46f4365890d0d9e2f249358227010a1e7c345867f05fe38c45548ae90da61a2c33f835724720e941aa82a301a249e6062824305ba4876320865c9c6306dc8a3801b005e46f4144821d243a44a4718526b859e021493586d30cee1b3434586cb0d9e080493c9273036e06048de8197063e49ec57f8205155149e6373926b04020b3c04286d30cee1b3434586cb0d9e49c40db8181237a065c18f9279040a49ec53fcaa90dda29fa93dc6d3054949e6365927795fe1bb45685271a4e61e7c167806724e249d61b886cb0dda30ea939c79f059e019c93883710d96494a938c2270d1619fc0aa923d069d1e8642a87a0a46f074408d8deda3da1d626cbc8330ef10b3e1678d971bda05246984deda4d60b3c6cb8ded1bea09ac0a58df89bdb0b3c6cb81491a6248dc6f6525f8fc61ec4392523788721e7c19086cf078a2ffc0e281c91b7a380c035870f10a21cdc8f94ded859e365c3cf868b0cfe052c09b834e8e471dec401872297ff00e401e8d6915cb37b4496c0cb05360b52167cae502a20b3c6fa86d30da203cc0d78ae50f3e0dc44969241242237b4065832124e237ec92f83391b7a0b5491b8df323a60a2439e82b303da20cc5ff525f95ca49ac6f8925f049e04f46985271859e37d436986d101e606bc572879f06e224b492092111bda032c1908333066a37c46de82d503d6) (q (ReplayFast.packedGroup 6 0xd547298e590e6e13b426f8e4b06fa2c341d68ba89b371b3436792a5074e0eb45db47378e6e392a45cc6cd0d9e2c9460c83b117091cde18a8e0d037a396408c91931ca608ac6f886cd0cfe1b3c344837d17262e142ab84ed17050c563678d9b237e0c546cd88b9039239641158df124e21cdc4288755251315dc0eb52878512457a4f4c555146522e64f488b8a48f093c01e80689b37491c6cd88b8a48f366c11583151be2394c938873b108a1eac7258e5b856638ae1be83b69b37073408c822b03960c547158df11ca60c947288d9b045637c472a837d1c95395606d807d1cb60582715ce5504560ca46fd807d23ae046405b80bb087247d401b8039007a360471b80a524220a2494682550556459a18ac11904561b3c18a8321078638ac1948dfb00fa395421c91d723ea00e401e8d811c6e4844946916984aa0aac8b48070a3eb08ac6fd80db00fa030c05d86cd0d9601ac38788510df600548f9c3db08de0f8474a51d783de399272ac18723ae074c3ac88450e2639528ebc1cd04561b3c19083c3065237ec06d811903961b342b9856709ae047439b88510e1e395621c86d30da2073411581b1030e1b3c19083c3065237ec08c81cb0a9e01ac038803d04aa39549464e5b8d9a1d1c3a2884510a61cec3ab8e3f823a074c71dc4d70ae6159a715c6cf062a0c841e181cd04561b4c3688e53064a0e9c1d68e5122b608ac6f886cf12a2366e0c4814b1b450c561158315117237c403e92710e6e1cf442888330e361c3c39680b11b3638ac01e806904d2396a6cdcd9b00d200e46ba9211248e39326cdc22b1be201f405b82bf1c9a484416a8d75051200e46cd48b9845622e46f982b1230e097470248b9a4e21cf441987650e6e214438780c30d9622e471f91871c7601a28d3c5bd0c9538fe12e8e709b37062c04748b9a4e21cf4419872d00fa366a1d4c64b1cf90c560e6822b0da61b440d883a9117201f436986d1039a08ac0d888b924e21cdc428870f0e7a20cc3b28e3f049e095439d88450e8e036c0c3831502c6058428d8e551cf2072493f4e55925a390c71781c9251238da71fc0c30d96461c03482b11c770ae400282390b7a192c73948b9845622e48c382b11be522e61158255049e2b9218ac18704561b3418a88330e7a1d6c938812103a6135c2b9856709be380a18ac6d30da2073411581b1030e046438a88b900d209541278ae5062a036c9434ae595ca37d245cc7650e5a1b4c36881cd045606c406180bb0d9a1b2c01f88b908d611fc7348d9b856202c245cc03d000a38fc6cd82551171366e06186cb230e08e415b82b90b7a3a543258700862b1b4c368822b036206bc033806900d6095412783151c7e22e64968e76862b015406180bb0d9a1b2c235846f08fe38ec0518033125a0c548fa927e87531b4c36881cd045606c40c380c301761b343658df100fa036c93887370e7a1cec4288833108a1c3c396874702c2058c1d48e5708d611fc72a8449887200fc03543a980fa146c72c81c91ca60ea4058422b838608ac22492a11cb1112622481b70386089c95988b911b31b4433f868900fe383c26f84ed0b0215dc46c48b9a566475c22481b70386070411388b91cca47cc058872b1b36211400191a6a3e7383c368867f0d9e1a242c084ed0aee137c66583b3174d366e22481b71c1e070473291d7016e02ec36686cf0e4e1cac42888450e361d5439d811b251e03541e781831cbe061c16a8d9b0512023a45cd1d70892070445c8003249e477608d82b323b922e695991d70892070406180bf01761b3436586cf23e6060c017803101aa11bc08d873d10661cb43df80b10566090c45c8e94a3e7070495a92b9030e4acc8eb844902ae24340db80b10e4e1cac3968d9b10a2211441991f30eaa1cec3d6828d04f604847088e7503a615541de52b985660aa473a52b5830e4acc2248157121a06dc0e181c1044e1b4433f86cf0d124ad46cd80b1056609f470b858109da15dc26f8ba69b37475c22481b70e4e1cac42888450eaa1cec08d80d71b364a3c37c81d29b3735b49268d9aa56b061c0db91f3051206028f9d2b323ae1124047871f108a1cec8f952b3a3ae11240db81c3038202dc05d86cd0d9e3a5c7108e6d00fe0acc05887270e562144422871b0eaa1cec947811b079e035400180d71cf2060c6db82d5030e4934144808f1b15475e11581c303820c848eb8e591d2e39b403f82b32546390c8e191d703860c841158e592546390c1348eaca3af08ac8eb92a19c9608ac22481c11ca6055c48680c30d9601fc15980b10e5621143de92b31cae18449508e5ca56708ac22480c301761b34365846f07b60f8c26f8425086a39528ebc1c123ae1ee4428870f256600f495a806904d23a6295ad2b3007a475c3dc88510e1e4ad403482691ce14ade15d8e72a56b475c3de884525631cac95852b3a3ae1ef4422872b0642070495192a91c6e4ac603f82b301614abe1e782d0a55b3a541928e84a557030c05d80670d9a1b2c71f846f07b60f8c26f8e3b08494aa69518e2ea3af475c95451c9818602fc05d86cd0d963a54237803307b6137c8e48248a5530c8422481b70386070411380c3017e02ec366867f0d961b3c3448241005e00cc0c1846f030e387474a8e6b00fe0acc058872710a21d540e884ed075a0e9c26f8ba8a54702fc8aa51d78642) (ReplayFast.packedGroup 6 0xb2c7214aef84560c548e9827923ae02c439688330f5a304c1dd832107721c9c428870f1c362bbc954803d04c201a2577c22b062a474c1be890d04f64a8c57791d49c3708ac18a91d31ce64a0c05887270e5a214441987850f5a0edc8ae82cb84c20a2c1654c1384560c543d5827923ae0f446094c15818602ec36686cb0dc618c442a81bd1c3a11bc1ed83e3084e10d470d4855818602ec36686cb1d4a11bc1ed83e310a9304e8e986cd0d964af470b8dfb1d36399474b81b91bae036c4f686110a361bb467649ed81621cac42287bd23920c844d649af9cca08ac8e980c301761b34365803d03da005414183db0c2249723d5c315018602ec36986cd0d961994323827923ae27b460a87ab079e0f541648e9b1cca3a04609803303ea11bc14f8e950c2226ba609c315045637ec8e980bf04820c8419c91e11bad1eae332831501861b2c32382790da627b460a91d70456474c36791d91826381c7398a69053e07d48b3831504564a0c70380bf04d60904748832106720edc6f292a10f55304e115831523a6030c05f80bb0d9a1b2c8b38261182609049549263006607d43089284982708ac8e980b10e5a20cc3d6872710a21d5436686cb06420eec1db862b059e304c0ae81d0a3b308ac18a91d31bf602c48b3872b04c209ac8f14c1581861b2c32382c7058a30548f48e9a982b0b1416386cf13ca0b1416380c30d96191c11591e9250527b618a80c30d961994323827904561b3436791d913da310460a8b8f187209ec7398df31cca1b8c0af815d076239b40e392371b9927b636586cf079e0b0c4f68e64a3b30c5406186cb0cca191c13c91d7045648548e991d8a42b0f541e7822b1bf60c548e991650162098439591e39c6e478c42292a31bae1cec1909270a3df3a5c0e38dd694d30f3c1be8a68a3c738dc74083392545475e95c82ad1cc9463e0f78890862b030c36591d706293a8e21c84a48ecf0df45d54315862a07143b387798ef20ae415d8e528ef3397415b8e9a8ecf0c540dc81c50ece1de472e8e271d363abc739822b1c0e01f4058872910a61dd43a280c3016e02ec36686cb06fa07bc140828922c205840b280110a363aa4235846f08e20f8c7518435235d1de618a81c50ece08ac3bc8e591d2e380c736837d1cda07bc1158e0300fa030c05d86cd0d9602c4394872b10a621143ba87bd050e1844752846f07b60f8c2e58855a5163a7a3bcc22b018602ec36686cb0ef224348e98d8f016211bc395921707b60f8c4228dff0f7a4a2a3bcc31503721de4707807d01621cac42287bd0ef22154396883310020c540e28e650dc645ec28d8e6aa2f715dc2ad516b8d9a399473586e30a36339a42ac0c301761b34365846f07b60f8c7348e4b0b964a2a3bcc0bb01861b343658315038a06e403e80b10e5a20cc3d6877908de0f6c39588450f7a21547068439231d215618a81b90d9602ec36680c3038a01f4058872d10661eb43bc846b08e21c9c42887d910a92c6e2bb8bb890ab15dc21c849e8ef31b3436587790f5e221474a47af8dc60df41e983b88ef31b3436586cf1c2e38741be86110a362ec218ac3151b9a0c546e48779045636f403e80c30d960ac442a8de50c9616f43d78891a2ea08da42ac3151b920ac43b38ddf045636f436686cb10aa3774442c51b0c22485242ac22b1b7a01f406180bb0d9a1b2c23783db07c6172c6ed843523f51d9e18a81c71b921d9c3d7c25d1bc51d9e18a81c71b921de40e48dd7056e030c3658767046e16f432585cb1bc91de60f78dcc8ecf071c18a822b1b7a01f46e481c91bae0adc8ba473786fa373218ac68b0cfe046418a873723c621541d2832906aa1ebc442877906520adc1d281190456072c3b3927122f639b23b3c0db06520adc06186cb11220df43b3823b0b7a192c73986e316651d9e3b387631006211439f87ab02460eec2ab88b88ef30ca43d78779110b0adc11592610ece200c39787170456381422080b1000201b23d7c329056e08ac12e87af110a45ac6f947af86520adc03e8b1b1c1e0df43d783b696370ca40de92b3112222e4599815d0aa624d40ee8b2691231b343678b1b161d215639b91ef112247bc18a8737257a4aec8f188551d364b0606192bf8d96475e32586870cfe176242ac22b1bf6475c36686cb0572172c11b876710061f0442a8e950a36304c946c6111cc947be18a8737232608ac6f4807d1c1e47bc8a151e3862a08ac94691e31bf6464c6f452bd837a072470b51e380fa4a3439b83150d9e478c12e8e9923260f0c70791ef86420ac48f051e3a51a1cdc8f7929723ae01f406186cb01621cac4228763046e16f432585cb1d35215606180bb0d9a1b2c23783db23c520f642a883d0ce547be39b83150d9e464c1e1832123de0ac470751efa3de1d9c401873f24e14aee74b91931c414a3639b8315023208ac345867f074a0ca41aa928d251e1de495986cf13c64ad61d589d0a56701f415b80b704aa39e416a82891cda07bc952c37d152e0a023bcc07d06520adc05b81bd24e21cf441987650ef247bc12a8e111c1e0b540f7837d05120a02950c8450e7649c2947ce03037a37a2946c329254a046433f86cf0d12153c94683ab0aae13b4586528d89be153c08c867f0d1213b45aa4b1b8d9e2c6c2a981df16211cde18a811904561a2c33f86cf0d1237c47069193037a)))) (q (q (ReplayFast.packedGroup 6 0xb2c319c2b51b9a39b426f8cbf0c66330a165c9af038a0b2c18a918d030e050c11591d301621c9c3958851108a1c3c39d8d710316365408e84df1d12362c9088e4304ca470a6cacdd31aca48446e2803d04ca01a26b8d167252237024d7c18702860ed4165822b23a6399474d8e17056a06240c580b11b5e3604394921122be214c71b82890dfe1dd44d74143876a08ac18a91d3017e0e948f080b10e521cac3968853108a20cc3a287750f7a20048bd8d71037206f49128e4923c605848f9800f01b2036c1408d950512050c8f58dc5051e35928f1c1bd037208ac06180bb0d9a1b2c941837d23c637347368e6b0872137c23783db084948968e986cd0d9e490c5db816901b64892921d28306fa373473686e309be1572724c18704560c548e983b523c202c48bd8d71037a06e439688330f5a1cac42287bd0e52214c3ba8745059602fc0ae91f324ba4a1c951928124860a241408e4903da3712921c0c3016e02ec36886cd0d96490a940c6890cfe13b436792811b262bbc6b252a3a3c248448aa92811b260c8437183bca50f1a2433f84ed0d9e02240c692811b762bbc6ca4e498456474c140828503da39247218611255549761da822b23a64784058917b028a35c28f9c6890cfe13b43678e731b9a2bbc73641438d1619fc8aa8143069d45ee1da83150456030c05f80bb0d9a1b2c92e846f10aa0f8c6ff4d718456474c1da91e101621cb441988010e56211439d872710a21d546b892871ce6383c95191f31cda1b8c8bd52879ae208ac8e983b523c202c439488530eea1d141be928702c14a8e6b8822b23a60ed48f080b10e56211439d872710a21f643aa80c301761b343658e0f087247cc736851b0aee39ac24f928f88e211aa8e5ce0f0312369a6b8cd710456474c1da91e101621ca442987750e8a472c1be8169250f003c1408289251d472e0c3822b23a60ed48f080b10e4e214438782cb1c1e10e40c58d79242238bc705c03d00d535c60c3822b23a60ed48f080b10e52214c3ba82cb057a05748e58e0b2546001401e8d9f1c5e35c49438280a54708ac8e983b523c22d62950c43900d54a6e238849e9c17062c7078e0b03da0a3c14051cb862a02fc343867f03ea472a947d19505954a2e94d8280a50b007412152819bbe36dc6c580db031a0582931c6890a9e19fc27686cd0d9e2edc5d4851b09be377292ec22b246f243490acd8f1c0d47d63088454a3e708ac6f981c71b9a49c472a91e9874e07428f1c1b9037a373473684df0dc6146c2ae51e185664ada42ac72b108a1ef41ed8033086a4a642134705889237fa1dac0c30d96191c326864b0b7a08ac8e980bb0d9a1c141da8e71056610e405891d90e56128442284710f7a11ac21383e11d4d0ed638280c30d96191c326864b0b7a08ac8e980bb0d9a10ec8ec91e110aa0ed4215842709be0f6c1f0846f1bba06e470e43b5a3a6030c05d86cd0d961b3c3de87bf108a20cc395873d01620acc7078df3037212846e6847101b6137c23581231cd60ed41d7851b176d215605d80c30456474c365864b0b7a1c1421d91d90c8e19348f181bd10aa39b28f1d1e10176030c11591d30d96192c2de870508764764323864d1c1e215615984a5016215cc39887c310a9478605d80c30456474c365864b0b7a1c1421d91d90c8e193436691e1094a15cc42a87bd0f7e2114419872b0e7a02c41598df31cda071c2b38dcd09ae036c08e48558d9a10ac21384d707c2159c42a51e18176030c11591d30d96192c2de870508764764323864d2529476636686cb0fba1f8c42287b10f7a1cc421380b107b60f8415991d588de39aa8e4d1d31be60acc73dc57721d51c1606186cb0c9616f418a822b23a61b4433f86cf0d1239ec4868dfb1be638148c681bb038a072421d8df91bd216042768dbd1c0609c42bb84df0e0a09f45d34e7b81861b2c32585bd1cf63a640e281c90872378c8e48eac9cf7030c365864b0b7a10ec73d916723aa385c0dc91c91bad475621d8315231a06ec0e28e151b8209c406d84df00e2461408e5167a57a3a5c0dd8e209cf710ec06186cb0c8e193432585bd0d9a39ec2a781c923de036c8b384270f721efc42888330fb21cf42528e3b0239459e003801323e939ee21d80c30d96192c2de83151cf63a5c8c68e8904e201c438788510f72109c1f088549cf710ec06186cb0c8e193432585bd22ce071473d91c981b645728b3c0c301761b343658577094a1f7442287bd23e6109a73dc1cd01861b2c323864d062a08ac0e5918d1ba615dc13884a500e20ea691587dc85970c5411580c30d960b2c6fa83a91cea07140e482791b9e39e432580db0b7a39ec21d915d89be386e08e91130855305630886df1791304e159837d0022004c0b4844d050d0ea611591d30596397c15980b10e5621143de80c301761b343658e7b08760ea421383db07c24a021d4c0c30d9616f42e083a895df137c3718ba88597030c36589a905952216137843b0e091eae385842a85971eac115831523a61b34365827923ae0b2c95e8e171bf63a6c7328e970372375c06d888513d90b2e609831504f2475c3d5822b23a61b2c3678e1b01620b2c3958de91c1e21141be8b93171a1ef43088c14859706f43d5831504f2475c6098e1b0456474c05887270e5a214441987850f5a2bbc371928f1cda0df41db83212546) (q (ReplayFast.packedGroup 6 0x210413b82b501621cac42287bd0e4e21443ec83d10b9201f415a80b11a3a050c36783c51ca534763978803106a0ad474f4841982a0f4428c807d06fa0acc42080b10e4e21443ec8d1c9ae30f8c065848c9a3b1b8c367867f0d0e17745e186cb0d9e2f2431485cb0872129494a85511c1a43d45d448419cba0acc33f86870bba02c4393872b0e5a214442288330fb21ef43d685c9108122a68af846e8b9310e42e448418d9e2f0c1de823113e1172604386cd0d96155c2a98425093e0f6c238846c8a33050c36785191b0d09de13b8e9a8a330f4460a91d523c2021c28c851b0d9a1b2c1bd80b91ae10dee73986e30d9e0dec2e386611152397a2e3c65d05b90dee21c807d23c202c43978803106a1c9c42887d91ce61b8c365837b1bb616f42e385c90ce6210441c882b24ba198472f86530c36347292ec065010e1b343658243006611b423882dd2487193425051d5982a475473952058072024a8eac6e3182a01f41d2877901621cbc40188351c963a7e2e58ddb8ca218ea58dcea90d0e19fc36785dd24362f0a1e8c51b182a3aa403e8ddb1cd60ad4058872d10661eb41e848a98ca62f323d7c6d10d9e160458d8e1c87a3050c3678e3f056a1b3c1be86e30f5e22ac45483b91c3a031406883d11ced376e24a8c158d9a1b2c60a8ddb010e1244235846f08e20f6c1f18e9f086a1b2c323864b0c9a16f425090ed22f5376e60a8ddb1cda1b2c32585bd182a3a940a186cf23c63a5c1e491d523e70f848bd51e38d96192c2de807d056602c4394872b10a621143a287750f7a304c8bdc439084d376e60a8ea502861b3c6ed917aa3ab0c8403e87bd0f7e2114419872b0e7a02c41588e59068649c40ad4ddb982a10e41f080b9017a376c03e86cb1cda0acc05887270e521cac4288853108a1f643ba87bd084e16f4321864d094211c4225847308ea0a1474f8d8b1c930a249024aef95de02c2721c7d9094130560a186d10d9a1b2c7248647182a021c235846f004e0f8c0628e550919305660a8e429c93376c60a91af0a3601f4368867f0d9e1a242488e951c9213b40ad926309be154c5d391930b0146be0a186cf1b0f0f147324c158d9a1b2c60a82b323c6305415991af0a36376c03e86cb02b6036c05887270e521cac4288853108a1f643a287750f7a05848ea80bd018202e421c91671b0e0a0260ac51b0d9a1b2c7358c15010e1244013846e94d30a3453451af80c6376c36686cb182a0acc8d791e3810e12446b8c46b08de11c41ed8d70a35f01f436580b10e4e1cac42888450fb21ef48d791d58c8e192c32685bd237f10e42528551085546be03e851b01621cac42287bd0e52214c3ba87450e4e21443ec870f00c602f405c843922ce0a046c38161231b000c035516783d2004c0f784272532395a6c3c1870da20a246c380a5015601642424d878da21b3c2448d87011a2e7c2a9849e9bb7376c8b3517b878a3a5a8afc0270189376e3658ddb010e1b34248846b0da211bc1f1848d004e457a8aecdcd087245726edcddb1c87146c7214ddb8a361b34365837d1bb6008401380c123a9459e8b391799d2e45ce0a1916ea2cf0df4736515f8286191c0628e5581961992724c1430d9e3a548b983c91d0a0c841a18e57056207bc12c91790161390e0a186cf1c7f0f1474a4ddb86fa30526cac0c90189305628d81430da21b343658e6b010e1244235846f08e20f6c1f1848d182a35c603e8439235d305615680c50196397a577c72b135f48ac03649259d5e137c6f248558d1219fc27686cd1cca37347368e7309be1b8c66147318d9e2bba319c4df17490ed61be8168862b058c0b280db06fa375a165c00700d508ae39880b082bf0df436586cf1829056e6ef851b1bb905668f08dda828708ac8e983b50286381c6f9917b056a02c20a1c143076a1b3436586cf02be05640ad8bb1059607247328e9b1ae2184474a42cb8d9a057c0ac86cb0d9e056c5d88bb7124a0ed411586870cfe072c13b86310ba62eba0adc15f02b224940a1815b0596072495e8e551bad0b2e0af8925076a08ac8e981cb04ee0b2c05882b51b2a036c6e642cb82b6057c42a80db0629056e0af8925076a056c4d781c91b2a0b2a0afc92502860ed4366867f0d961a240e681bb037a459c7328e9b1ae2375c27684df1d2a184428d8cbe82b305644928143076a08ac8e9815f1c8602c471f86cd0cfe1b2c34484ed039618cc13b4e43924a050c11591d30e4e1ca442888530eaa1d140b180db1bae37040e48ddf0aee074a0afc159124a050c1da822b23a6057c42a80b11b2a38fe0e48ddb9cca0ad474d4d958456030c05d86cd0d96072c13b82b51b9a39b426f851b023a39ac39e846f10660f6c1f187bf084a10d4734485582861b34393872b10a221143aa873b10aa153c0e492bd1c7e47ba42ac72b108a1cec492822b0d9e072c18a91bf24e10c564928315018602fc05d86cd0d96377c28d8ddd08de21541f18dda924b050c1da822b23a604640e291ef1cca3a6c15a80b10e52214c3e38d71124a3a526b8c22b062a474c0a183b51d36399415a80b1018602fc05d86cd0d9627b6237885507c63a4a0acc143076a08ac18a91d30d9a19fc365868902ba05646b881cd037206ec0de91671bae13b47328e9b09be0ad465f861113d935c64d781c9076a26bc13b81c50d9a19fc365868909da) (ReplayFast.packedGroup 6 0x392a912c72b108a1ef41dc867f0d0e1774211917b242739748e5c5c51d61108e36683e108463a9475486e319cd115621c92bf0e5621143de872910a61f1c39388510fb21c3c1dc86cd0d961d9c22a808708d611bc23883db0942484c8bd445588720ee403e82cb22f6486c2e584551cb2383431492948ecf1b442c083b90d9a1b3c7578e271ce615dc3b34da3884a10ac1ed83e12552486c754413588720ee403e86cd0d0e19fc36581351d2e394c6d182770ef217742e580b119ce3384393872b0c56214442287d90f7a12942aa842a9b4701f42488e951b3e47cc2e28e989b3f1ef4422872b252e02c209ac439057a01f4963877901621c9c394872b10a2214c422870f0e8a1ef496684d7244a04d4098806b000e00ec8bd8dbb0b96368a09ac0c10772055c0a186d30da21a2c33f91cb025e0d3409a806b035e00f46cf522580fa02c4396883310021ca442987450772055c91252cd8e5621143de872710a21c3c4d4c43913514b1e03e92c7259a4b4405882b71cb2137c09d8dc8a5a34b3496384910e521cac42988450e8a1ef495e917b02764b12966c491087201f496692cf8e521cac42988450e8a1ef495e8424a58f01f496392cd81624b2e15992c9856e392a963c49108720ee40a187290e56214c42287450f7a4af4212917b09ae4b0c962d2c50b8a396426f8dc8a58b3ab426f8de2a5870304345867f239604bc0a0834ca39701f406a80df02d2058c1be91caa57b0ee403e801107c205a41be8e6aa57702c48f3811ca56f02c4393872b10a2211438787bd135301ac00384248ca31b2c4d443b98d9a0ee40a18651256715b427c8570a5570d0c1e451af8d96191c325864d0b7a46ba954c6cd0d964806043846ea35f10ac87684a49d471bac2524e3f8e5621143de872710a21f6421c86cd07c247cc21285cb09ae39342b38653250919461dc848f1d46050c3678e3f00fa3a8c1dc849304ee46bc15a80b10e5621143de872710a21f6421c86cd07c2109426b85670ae619442524bbf8d9e48045df52a7855e0ae472651fd80ce397c72582550b9647f28d7cea3235d43d62478e6a8e3b00e41f0847501221c7c38e884510a61ef43ed90f4a547184458b50ef80ca0312751c6cd07723a8c24780870d9611bc1ed846b08e243bc159807d01621c9c3958851108a1f643de90f4a53310fc24f5281810e1b34365846f07c6009c23580c5019643e28b3c3cf1719305603e8c149d4743bc159807d01621cac42287bd0e52214c3ba872710a21f641be83b902861b3475191670ae215b426b8573087210942158013050e18a42525167a1de0acc03e80b10e52214c3ba8ea302be4a0403286270e5621143de837d0d9e10e48b3828105124a1c73b86610ca61b7c5e6528781720b52942c57309494a06751862721de0acc03e80b10e5621143b1837d0d0e19fc36785dd02be395c58d921b03de08f41d68b8a9d4743bc159807d01621c9c42887d90772050c36686cb25024a1475484930c8e15b432685731d454a1603290ef056601f4058872b108a1ef439488530eea1d1439388510fb20df41dc81430d9a1b2c3678c13087247cc87a84250b7a11c4225847509ae4a1445182850ae20a2405c84930152364a940c3b90d0e19fc36592811d52124c9535281a1de0acc03e80b10e5621143de872910a61dd43a2872710a21f641be83b91826050c366843921ea109422584d7050e15c40f784931cb943d63668439084a38ec24f50ef877243bc87a5263879e254a877c6cd0286123c2b68573010e1b2c23783e307b611ac2388e6924c610d487750f5a1ea0aec1dc807d01621c9c3958851108a1f643de925d9cd61b341f0926324ba397c3298439094a38ec212526382861b342b884d70872109292ec3e10d9a02e421c842509ae159c2b992550949475615d807d01621cac42287bd1cd6392c2e591f2a1eb0ee473981430d9a1b2c249856d0ae6191c32690f51ce21ee421d8851230f1f6425251798652461a8afc2ad056e393287ac6cd0286124c2b884d70d9639ac1f091a708593a6e24992be982b036c28cc329244d0ee660a83b90a323a6c1de9178910b49c46ef43bd80fa0df475782b5077a39e444286cb0d9e194c3308bcd0c622f12442c8851d590ef621c8eaf056a02c439388510e1e1cac42287bd21ea019439688330f5a1ca4429877522be45ec2de8243048e07a419082870c620ef28afc0870d9a1b2c1ed846f0172171a87aceaf1cb2172c74fc2cb084d3a6e1dc8e6c9bb7396475786870cfe1b2c36788418bba17262e58bbc8a330ee47529179182a0ee4757815f1cd90f462e486531a3a18e21dccc150a320f4442083b91bb609da68ec0870d9a1b2c21c8d870c5234726c3c439010e1b343658d869bb701f415a80b10e4e21443ec872b108a1ef404386cd0d9610e43288d1d894a12842a88471084a0f6c23643b980fa0df415980b10e4e1cac42888450fb21ef468e83b90dc61b2c3678bc90d9a021c3308bcd0c5210e46c3d17b08560f6c2a8929b08d90ee615980b10e5a20cc3d6872b108a1ef439388510fb21b3c73e85c90cc20ee45e682c913e13476058872d10661eb439588450f7a1c9c42887d900ca17241de83211a3a16f41234d1d81621cac42287bd0e4e21443ec80870d9a1b2c8bd91bf07b6193423780b905b9210660a807d0a32))) (q (ReplayFast.packedGroup 6 0x198421c83b913d22e544f68e591ca63974247837d1c7e486c5df4b958cfe1a1c2ee86cd0d9e393493f8e7d0b962eba4f4c13508460ee44f489ed1ca60c5472e49ed80fa02c439488530e8a1c9c428870f0772055c12a929700da172c0018277250605a24f4ce75062a39f2211c779254e1c021dac13502ae10e41d991fd1ce50ece3678143078a124c09a83b90d9a1b3c1d98e591cf23a5c12a8e6d06fa279a1d9c439076a0eca1dec57509490ed624880b9017a10e409a807d0d964ae40588727230e21442de87d90c86193425284a123ca11c47298e951cea11d4239825522ca36047248e928767124405c8135077201f40a186cb1cbe399472582ad04aa02c494b87270e524b3c2de885110a6135c26f86430e1e1e143a28dcd0c9a01b416692c3007200ec1448d7923a2369a18ac6cd0d9e0df43718bb6826b45cc18a83b900fa050c3668439026a0ecc0ac80b10e52214c3e383b51cca09dc74b87fd0ada4a0474a43b58e5621143de872910a61f1c3a283b900fa050c36683bd0ae215b426b9281084a108c00883b4877b0ee403e8eaf1cda0ef43fe8ea4876710e43b383b31d2d1d9e21c81430d9a15c42b684d70ae646ba1d9c3b900ce1b3436586cf1cda478c1be8b951d4904d618a813500ca0ee403e86cd0d960ecc0ac80b10e52214c3e387671cca09dc3fe8e95010e27b23b3c315026a01941dc815702861b34367876701a2031444e88ef0dc64a0a3b3c72d106620042a783b90d9a1b3c3b386e3176e156c1be85771c1d0ece21c8315026a01941dc807d02861b4436686cb0c8e19341d989e91c2e03440628083010e36042448e9511a311d446849e98a9e336473d43b3826a0c54365864b0b7a191c3268065077201f40a186cd0d9e27a406880c5010e22744779187076602c24f4c54f08720ee403e80670da21b3436586cf0b0227a44428e0f01620df48c38b95913a2e54235846f07fa11124f4c6cd0aee4a5447291d8862b050c36783c5062922a66f681d68ffb0f848fa47138d9a1b3c5db8bab0aaa2e921bdc03b00d50c5618a8159077201f4058837b0e52214c3e387131d2e09dc2478e9507c222a2389c31502b201f4058872910a61dd43a2837b01720ee4389837d02d2003c94547139cda123c211c72b108a1ef439388510fb24974739437b88720c5409a8065077201f40a180b10e4e1cac42888450e1e1ef41bd827708461c4c74087fd0b7a090c0fa8e37007a099403647fd81621cac42287bd0e4e214438784391d3d108e2a786cd0cfe1b2c34484ed1bae137c65f842b0c62330a1bdc07d01621ca442987450e4e2144387854f092a10e405c83b9231a1cb44198801088e04d41dc8e73084613641bd471380ca0ce41208247005e16f409784d708550c56249807d1c5e02c48ea807d1c5e02c418a84390922124c1dc8cd9110a1c4c1598e951d020f8474c8271257a21443dc842509be04ec6eb471380fa38bc05883b9062a10e424886cd0d9639947358e6307c24b4c321864d1ce209c438980710e1e21443dc89e88e2701f425287dd0fc61f6442287b110a21c4c3a687fd00da156c00183b302d1336636881cd0aee160466c52d3887216f48f98e710f7209c442892bd8e1e01c2717c3150872124424983b900fa1b2c3938729230e214442985bd0e1e1f643a286430c9a12947178e971cda3a24756837d04e205a4001806c9c5f124439588450f7a10e41dc86cd1c5e479474a8e991d020f8413889e993d210928f2c3b90d9a1b3c967837d0aaa2eda717c49108720ee43668e651cc639c4967827113d10c562488493017204d403283b900fa19fc344831501620b74320824704860ce40fa84ed23aa1b3471782b31bae3a648f28e369c5f1b347388dcd1c5e479626f82691449221670b82b31c1d0c564428135087201941dc807d02861b2c39387290e56461c4288853108a16f43ec87450e76190c123864d06420ce4252857323ca079c0c39271062a37328f2ce171c42370426f92ce910b0ee403e86d1039a160444280b119b215dc8eace97056639b266cc6cd0d961b3c5d58cdd19b209f41d98e64910b04d421c80650d961c9c3958851108a1f6439d91870b7a190c123864d06420ce494a8884a30f1cac42287bd0e52214c3a291f322f64af474a413582861b3c1e28134a2db479405848e9856245b2473c2771ca61b34343867f0b96177447388e90189368e1be86e1176d04d68ea8e53026a0ee40a186cd25a615c42b692bf09ae15cc13b86cd0d0e19fc36584391b46172c2ee87b919ce3384428862b230d4b4e1dc807d0926123c13b8e950b960f848f988a925a31eec966c8530f8d475609a91d5257e1de436681430ae2135c95f807d01621cac42287bd1b454b1e043846a9b4710e46d151d5826a124c3bc84390926123c03e80b10e52214c3a2872710a21c3c1dc918d23aa39ca8c6c37d231a05a294bc0b10e4e2144387806d000a2242912c2d3018922a68fa8e6488ab15d42ad44238dc6157209ac3b900fa1b34343867f0d9610e409a92bf0ef217742118e971ca609dc2e580b119ce3384393872b0c56214442287d90f7a12942aa8da2884704d495f8779087201f40a186cd0d9602c439588450f7a368c22a80d10846021c45444238e5621143de872910a61f1c33f86870bba0ee403e842322f6489490d85cb23ea) (q (ReplayFast.packedGroup 6 0x14623bcd2b923ae397a235cda700764a8222ac3b922be1b3c05e86cd028611340c2822701aa115403f868b0cfe0d5465f8700889b04d424980b9017a37d47008e03055a020447588b908720f84058847108e611d42de872b1bfe35a4422805901521ef414484252476137c1e58dbd028237e21dcc135089a0ee46fd8277249e11ac03f82b516b111ae73283b9889a050c36886cd0d960ee43bc8a2f10aa021c235846f1ae243ba3bcc3b90d9a050c959867f089a1a1c2ee8779077204d40a186cd0d96291c043846f00620f6c1f191471bfe381c7019217086a1b8c21389070e15291e22687790772050c51781351c0e37c470085cb117128be36986d10d9a1b3c5db4855826a48da24ac2410e560c848e644559cd6392c6e68081065202c48f392308773030405e844d02861b343678455030a00bc07091e10772090c2de8495091e146621c88b91cd636cc03f803b148d12562268455044e0ee406086cd0d9e02f40a18185005e090c12083210b7a478421c849510aa01fc05887270e562144422870f0f7a3a7a24ac4950d9e02f4366814308aa06148f080d5044e146403f80b10e4e1cac42888450fb21ef439d8d870236377a28cc6cf017a1b340a18455030a089c06a915d1cd90ee636780bd0d9a050c0c280d5044e146424783b891a318446e643b9a3c204d448688d10ece01fc058872b108a1cec1dc85cb1bca0ca408d48d19172395c73588d11bb91466113868b0cfe0d5434385dd0d9e1b2c05e86cd028606148f080d50062466c0c38439026a2434344849509da11b42388a2f0a32215403f80b10e4e214438d87d90942127c2b985770e2609ec04a8ae50c522e9671391bd1b252b963668ce70aaa32f2517d1e11cda39646ef88d180fe1cf619491de8a33478421c8135121a1cf43b3807f01621c9c3958851108a1f643de849f1a3a15446f285191cb91d9e73985cb1c951cf633f86870bba47843b3807f0e791d9e7398e4b1b9a1b8c1948b7288ab04d44868e070576474c6c7848f1c0602c437187270e561cb4428884510661f643de88011a3a115239ec0b10e4e1cac42888450fb21ef46c3444d826a050c36986d10d9a1b3c2268dfb010a466c0c2802301c228bc09a926d1bf6493c24884931d2a3a5c1f08bb0889b1cf4226813511a21b2c3238439257e1d9c57248d18da21b340428083010e35a424488d11c012b9609a864d028643bc06882d30302380c8e48de88e7b04d42498491017a11340a186cd0cfe1b3c344873d1cd63804752807f0566089c0c28ddd09da035426f8cc3174a0ec4913473d977e124c06080bd02861b343678ae5044e061401780d5048616f48f988b90f7e0acc4198e6d1b9a1cf49484ae5810210e409a82bd1be60acc47580b108ea1c9c6b488510e1e38145ff8ae504d201b25dfc1350926124405e81430d9a1b3c6708e571cd6380475282b700fe2efa670c49319c2089c96583e1010210e445c80b10e5621143de92c50849338609a8df1056e22e44f6c5c51c09113609a81430da61b4436686cf13da37ec042919b030a008c0708a2f026a49b46fd924f121a12442498e95089a3a5a5dbc0852336061401180e1145f2edc06249ed8d963384323864d0c9616f451782b300fe04d436684390ece02c44f687270e56214442287d90f7a46fc2508e031d4a11c4042846a99c3124c24880bd145e0acc03f80b10e56211439d813502861b3436789ed1c023a9411381851bba03549484cbf826a124c24880bd02861b3436789ed1c023a9472b8bbf844e06146ee80d517670ca44d64a2f826a050c36986d10d9a1b3c5178df3010a466c0c280e1176643bc5dbc0cb01a206d25d9c1351be6089c6e686cd0d9e02140a1818501c2369c01d890d0922124c7358e6d089b11345d8c43909be2ebe0358425172b46c43874a2fa57e12447258e6b056e27b609a890d089623ae04084390d9622e405885bd0e4e190c428864d1c8522e6040870b23e5205e72982770d9a1a1c33f86cb0bba172c67047fda36e1eea3cec3cf17091c066cd88b8877348a472e43b586fa0ca458743b38d9a194c3718cf084f320f440b4135826a0ee436686870cfe1b2c3ce8661076609e438085dd13da0ed472685cb241633821d9c79d02b20ee409a8661145e0ecc21c807d0d9a1b2c05887270e52214442987d90f8e2e5413b8e650ca61ff447584a1251e3a525cac79d02b201f4058872910a61dd43a2872710a21f6438783b9026a198451783b30872050c5d7837d17292ebe3668e730ca633c425286e30ae615b473649ed8ca60ed23cec3b3026a19421d9c3b9026a0ecc3ce82790cc228bc0ac843900fa1b3405887270e521cac4288853108a1c3c3ec87450eea1ef44f68b9506fa09dc3298ea319e12e561dc807d0d9a1b3c0b48bb30006003c03682c5050128be36686cb0d9e49fc73e8bb1176e18ac5d949ed8cc21b343658e651cbe39cc3298cf119d21b8c3188e6d23e643d23cec1430d9e0f143ce49e99cf2137c6e7479d892204d403e86cb13d24ae43ce49e9892204d403e86cb1cca397c156879d8162461c2de84238cca190a1dac6cd0d9633c4674863119c50ece09a83b3084619841dc807d02861b3436780b1076a1cac422876313d20f243808321246a39343ce86531ca209ac51749e9826a0ecc21183b500fa02c433f86870bba) (ReplayFast.packedGroup 6 0x13a4696414382860ee496082ce8e63053c6f443158a360c52389c6d30da21b3c24481b10e620df42378737065238343898d748e6f1b3c6e087131ac91cc67078e4b1af2373423a818b065224e238ec6cf1b163884389c18b08ea2522371c6d10b0204d436686cf0ad6355469a8577175511be36686cb0d9e2c5c587844b16110ee60a180c3257e0ee474a8277251a11bc6eb868b0cfe0d5472980c3257e09dc2e581351a961a1c2ee86d30da21b2c3678817177a2db428d815d064e3a5c4c98e81037a17260a381ae88df030c95f8277023247bc28d928d102d0ee633f814301864afc34385dd0d161b3c1dc8e571d52486c23783551bba0ca458a8b7307562caa237c6d10372071c70e85811d4a15dc3718cfc8773050c06192bf0cfe1a1c2ee868b08de0d5438983b90b92057c72545c986521cdc2e443b98d961b3c1dc837d25451c4e33f86870bba1b3c72e8de525060ca48e58b1488df050c06192bf0372071c38e846f1cd90ed6903809282871c4c1da868b0cfe050c1aa81350d0e1b2c2ee87311a963a5472982771bae172c3088b6d064e054c74047318cfe0ed434385dd0e260b3c345814306aa1b3c1be87311cae3774754921b06522c52398c713076a0b3c345867f02860d54398484192660eb44a3473186fa1cc433f86870bba1b2c36785c91cba1d9e30892588b931b2c36783291bca23442e4473d82be3972398c67f0d0e177436586cf162e2c5430892128e270ed4345867f02860d547328e4b1b9a0ca41dcce730d0e19fc2ee87670dbe2dca1dac68b0cfe050c1aa83b51bf637c46de83290cfe1a2474d84ed1c06137c3708b54876b050c1da83b8892b0df444188ab075a224a1dac68b0cfe0d541d991d30d9a1a2474d84ed076a125474a8e531d2e375c1f084df0a362d3451282311b3e10b224ace9b06fa053c24a47059b920c8c6e944958d1219fc27686d10b021c140ad849501b6395c5d98ea48e0b1b343678b0f0e2639641948dde892b146c0ad8e5901b61cf21dac68b0cfe0d5409a86cd0d9e34f46968d4b0ad60ed21dcc68b0cfe0d547328e6b1c9637341948dcd0d9a19fc3448e9b09da39b426f851b1699050e1dc8143059e1c1424a43158da20c5224ac495027219fc34385dd092a033c36986d10d961b3c3988e951ca609dc47385cb0c222ef40ae919d13251cc633f86870bba1b34367837d0e62395c7548b1b0b961b8c752857117160eb40958b148e631b3438e84e90ae11c761be86cb0d9e1c743088bc90dc6376a38ec6d11d5e146c18ac58106290b3e90a82ce8e0b050c1dc849502720ee40a187051d2a3aa41be86df16351c1633f81430d0e474c1dc84950bba0ecc36586cf0e0a394c13b85cb0c22205c5de815d23fe264a382c37d02be02e472e8e2703de02c439488530e8a1dd4140828922c2058406c91c0862b1b34367837d062a2eac2bb8e26892b04d4343867f0d961b3c69e8d4b1aa235741be86111081050e95f8143026a125409c8d30892b124c0a181350e0a125409c8d548e0b04d409c8d50892b050c1dc81390a3604d436686cf1b46352a0a1d2bf0766050a237ce730d0e19fc2ee876722d50ee609a813f1a810ece1d982b30562394a1d9d2c91cc9050e24980b923a602c439388510fb2050c1dc832107660b3c6fd8e011bd2380c380857708964954251446b9cae0c8c74243b381621ca442987750e8a1c9c42887d9092602e416e82d50c9a0a241d9837d1c2e3a5c74c83d1886e4a521dcc0b10e5621143b183b91be207bc4f6823c877302c439588450ec61ca442987750e8a124c05c82d505120ecc1be8e531d3207bc2e2823c87670a0400781ef02d2395c28d8e5882871cb441988010e52214c3a28e651cd637cc7368e0f0a3615dc2ac84d7258504d68b9813502861b3436586cf07720ecc6fd8e75010a061401883d11d2a11bc236849108e239940ac827700fe1cc405843d1826a0ecc9368dfb0d9a1b3c0428143030a0354011802f077202041e88e530ef2113624a80b087a30ee41d98e75026a37ec36686cf010a050c0c280e11b5e488438788510e4e0aac04080b087670ee4226877908d61b2c3668087028619fc367868907a20ecc8cd818500620384237846d091e11c427687050e3a1cc4058807f00f637347368d79237a2362398c72710a21f6421c872f8ca6128238ece730e3a36ea382c187026a243473c8dcf13d236a472f8e7d0dc61cc401d807f087209ec93c8a95014635ea1d9c13502861b346de91d301621c9c395872f10a2211440187d90f7a20d41d992a907b60f8c6ff8435084a135c26f85711c050f4609a822723a602c4393872b0e5e214442288030e1e1f643de883507664aa41f18704876704d47038df5091e198470183d1076511ae2488650889b11341dc8135121a146442a86cd0d9e02140a1818501c24784475846b1cd636cc38ec07f00762d62235d1e1010202c439388510eaa1c3c09a890d0d9a1b3c0428143030a03848cd818708d61c743088ba5120f0f3c0e848eb90aa1b3436780850286061406a8227026a2434475808101621cac422873b11a2241c30889250239241e9488e6c91a323446f248eb9cd63774752807f09be4aea28cce771cbe184473e44558afa15b2226c44d07721942226c3b90d9e02f43668143089a0614017877901c2030422a82430b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac4738ea88773049c078431583ea0882142c14302ca0a141dc845506fa108c18a86df0d9a02dc05c92b28dbf0c5403280770d9a143c27e856688ab198472f8e731c1e0f3c32986df18810c5638e831506fa39e471083cf11d5108e36886cd0d961b3c027804d0ec2014c920848b1296253422589488773050c0b282850ef2474c36586510172124c22a871d009a02c4394872b10a621143a287750f7a304c21180650b7a1b8a142c1351a860ee44f5881682cb0a140b2813508de352a142c285026a35440b2846e850b059423782848e5b033c16e4285826a35740af8d4082cb05940a18065026a1b2c24986470c9619342de82851a963a5474c80cf07c210dc21387b910a21f6425084730e7a3a4a142c6cb02ca124c32585bd0c8e19348e986cd050a39ac75382b3086e02c4393872b10a221143ec87bd094a38ec215428582861b2c0b284930c9616f4323864d23a6177406782d50f5a0df415982890c9a02c4393872910a2214c3ec87450eea0a14935800f02d2112c39684a1086e3892396c37d0566193439680b10e4e1ca442888530fb21d143ba828524d6003c0b481610896073c25147ad80ca39c421b83e1084e1ee442887d9094211cc734873d80a6110c03b472d8566033c03280b10e521cac3968853108a20cc3a287750f7a1eb46098e2b0642090400e86e380ee10bc21345dd826a35046ac85c785660f8421b91fa82cb474c0b28e951d2e146c74b81351a96385c66c857701621cb441988010ab2137c09f8dd682cb0594735837d026a35447528e1d0da21b3433f86cf0d1216043d785771756155c5d3813f09d911be06785c687a32a5c1434165a3a60594067846f05aa0b74144864d02a602c439588450f7a1ca442987750e8a1c9c42887d90cee19fc36486cf07a238847368ead1d120df46098437079a2e4421385ef13c90f4628d85dd1c1e0f4473845dd86fa49ac007816888df0acc4428e6d0a3633620b2c1351a820df4371414382860594700846f1bea02046fd915f016204d4698872b108a1d8c0a68df11bf637e453a832324c111be0b28e01028637ec8af8df51bd20f3c39e846f1c0e17746fa446f9bf637c4040846f01621c9c4288785255e095c702473d828605946fd915f1bea37a4700808101621c9c4288755079e380c9448de882cb050c09a807d02ca352c7298e7505561cf405888830e563a04422873b0272375c06d83270235220e09a814d1a951cf60b281431d2a01f41ec8e751ca609dc3308653055602c439488530eea1b2c73281ef0c220a0c5548a4e87b327ac1ec473780c2014403b446f89261b2c326864687b3385c73a8e970a361b4436685810aee0f64608416580fa050c09a915f0e7a05946a880b10e56211439d8139029a37742359270850311bc1d58b4682cb050c0b2873d05021a2c33f873711060d343b388d91c951d9e36586cf06fa1d9a46cc8d91cc5220e33089250503457c03e8e7d1cba02c439488530e8a1dd409a8d5d019a01f4739928303de0a04144828d1b26480c8f58187110636ea492c14d121b04d436586cf1a820df4308926491b30f2c19188d88a331b2c367851924fe4962475c6cd0d961b3c5c28b8d0a361844757473d8286059439e8e771c3a0f3c75486cb0d9e39ac1be8b8d1726239e3158661171d236636f8b328bbb1a1c33f86610bba236239ec14302ca457c03e86870cfe1cdc33085dd11ce0df4058872910a61dd447581ef0e7923ae36782870c22389c1e78b8f0cb23ac2473ce731c1e0f3c46cc653186521563758966902f04d436586cf1aba350469a861106fa459a39bce5f02be39f20b2c16501861b2c32381430cc905960a181350d1619fc36781651aa239dc735837d0e6e05341a68e8508d61e761e58b048e6f39ac1be8e770d9a38741e787370e271b343678b8517263a942ab8553170613e45c344558da61b4436782a3036211541be87130f3a146c7108a691b151e7636686cf170a29b41e7828d1ad91c4e36686cf1c2235ec73c818b0a36252a22ac6cd1cbe35e47078e6d03160f3c28d895a877304d436686cf1a82350c69a856b06fa1e720b2c1430d9a0ee40b2871308aa215472c471382ca392c1be81431c9a1b343678e0d079e2e1428d87371cb105960a183b90d9a0594389845589261152389d15f0e26205c1be81ef10aa033403e80b10e52214c3a2877505020a2490191eb030e36dc441c0d902c1205e42a8e6c8e271b4c36882a309121c4c1be88171b16215628d814d0d1619fc1a68700902f1b34367847514d62e6c146851b1cf11c4e366868b0cfe1b3c6bc8e6d0a3611d45cd8c89076205341a68b3e82cb050c1dc915f0d9a1c4c0b2873789264aca0b2c0c700fa1c741be81ef01621ca442987450eea0a0414492030e6e061c0b2816101b6056a39bc0c7241d1c7636885810d9a397c7078e6d079e146c2bb8c108e271b4c0a186d10d9a1a2c33f848903621c74249857109d20d54389471d8da60a8c36886cd0d9e160439b837d0e3a146c4a58b9b17562e14536808d039e35b239bc6d10b02397c6bc8e0f1cda11d41e7857717d50ee68af807d026a34f46a08d4306fa07bc05887290e5a214c41987450eea1eb41408289051a0a2c6928d390106015c1dc91eb019234a405280d9030e05821dcc37d026a1b3469a86e3079e124c2b88e2b0652) (ReplayFast.packedGroup 6 0x36bc066804108aa3994308828d04ee023c38f80c50492211424985bd0f7a47c474b445582be394c0c0815f1d02056473a82530272055c93683270d9a02c40db91bd0d1619fc113834f0f3e18cc4ec844b13a9057e09c8227030202c40db868b0cfe0d3c0af86cd0d9e02140c28281804611ba0afc13902ae1a2c33f822703020d3c3cf80b1036e46f4368828109121462058c13902b206040af80b10d1619fc113834f02ae021436686cf24da385c7408e7507aa115472987011cca060c0c391a288ab0c9c12989d282bf04e40ac8181016211ac22a806102ae1a2c33f8227069e1e7c36980850da21b34367815f0e02451c0c180b7048207d414f80a90dc51c06030846f805e0902235c13908aa0184368846f016e11aa319c6d1091111be09c845500c2021436986d10d9a1b3c8cd818501c206d4063846b80ee110c24240b1826a352c6a182ad016106060ac8139026a06040a68d511a9602040db919b032e061c8de81351a86349469482ad00820b3c903808e859f04d41468d40830304d42358135030205643bc813902a602c60408227026a350c6968d35079e0b3c69480d708de070c6aa80b10e4e1cac42888450eaa1cec0eb811b023a0c842a8870088df02048cd818723410b3e09a8d411a861b4c92680e11a4a0a8c8a3828d03862a0c3708d548303054c6a8415b81ae046a0acc15900ca04e404286cd0d9e056c0db8185005e38c4120415b82b2019409c822702ae04d436986770d1619fc0ad926d1a96033c22a807708de3a041a7818122aa09041528e37063200bc9268e99228e36bc13381c309fa0c0474b84df137d056e0ac80650272089c0ab80850da61b34345867f0d9e0b3c1a781810f3e45541208247054a056c00e802f0b7a032c03b914703060b7421780c30386028c27e864d0c6638747428ddd255a3a941e684df164518ce0ab879f010a020428c8705064a38543198e888e0b089c0428dc11bbe18ce8ec929482b7056409c81351aa235040ad86111ab917762d38cc4859f054c16743b38062106a167c159027204d46a8815b1aba04d46a0861105660204058872910a61dd43e3818105120a0c00981ed08a234e423a892d1a49056e0408065010a1b3436586cf0bba16f43258243018600bc0c24159827205640db91bd02ae089c345867f06aa04d436883b302b649b46a58e951ca636040a68e81064e122423a8e9904b627520adc6cd0d9e02140db818501aa03448de81570f3e089c0ad82810c661b4424482cf1cd6377403f91de8c671b343678085030a035401181570f3e089c36880c50912124c28c8e6b1bba3a9403f89ac8a3318cc38042818a321c120adc14d0e0204d43688d3d1aa234b4194844b09120a020acc13902b2056c74a46e3829206d20adc08102ae49b472982270d1619fc1aa879f07663994308827701621cac422873b0ec611bc740832702b511be09a846b82a6352a142c6f703ad057e142870082b304e40af815888ab013c22a415988de056222ac0850da61b4436686cf16a10b3e38088d108960a041948e4b0c223972142c44b059e1464140415f8272089c3458159019e018436986870d120ecc0af807f08aa07fc14282d5054a013403b844307da4afc88680d508d614648ef463388960a0228cc32506523942140c281163d11ae03f8dc91b8a378c0f782510b8a224222ac139044e1a2c33f835502b2033c1d9815f00fe055c3cf805121e610bc14282dd0c9a115472b8e1d1d0a3a9c23583cd04b6274a22ac70108960592167cdc91b82374c1e68323163d0a160a9815882cb02c439388511c85057e1138e6b1c963734040832901621cac422873b0ec6056e08d86cb01aa003c8a3823d0186469a0acc227026a34f46a88d2d056e0ca40a1c081026a02c439588450ec6050c11e81ef1a81050e09a85c51ab104e609c8e01059e0f846fd8df3056604d469891d31c0a10dc39886cb01621c9c3958851108a1f643de84270b7a190c325864d09264a5470141398272059409a814f1a9504e6142837d02b20594345867f0d9e050c0a68139069e056c28c815f0ece11546ee415f8d9e3a446f283cb064a2c120adc68b0cfe1b3c1a7870113d6056c0af8e7708ab3a14956879c82bf1b3c28d86e31cf249244e84143850a0df40ac8143026a1b4c36686cf1a86115431989e7170a0b0c1e58a6d1a8e0a7c0fa815e8c6704d44f5856a88ab04d46a18d511aba1984486415f826a0194366867f0d9e1a24120833913d634b42b58d5509da18ca0acc1650286474c032868b0cfe11540ac828502be44a41448139029a0d3c12081e924d61ddc422873b0e261d9c6ee92ad24e11c4e7488de5064a49c20afc1351aa2057c6ae445582ca04d422a814f1aa111560a18165050a053c22a46e38a36056c1928e888dbf06e406245c98066106a22ac37d08aa0f8409a8d59086e0df415980d123a619dc36686870d961b3c16a892d051234e42db81ed24d61ddc42287bd084e16f432584930ad6279c2f28bac88ab04d406886d10d9a1b3c692848908ea225c5cd856b037a0f6624990ee850b059409a814f1a8105961428e951cca05941ec82770c22385c73a81351a961b4c36886cd0d961b3c330865318722f1467483d502ba3a042e4899a884733743768c10850b059436586cf050a39dc70e8e6b079e0df45c98b8d0e26)) (q (ReplayFast.packedGroup 6 0x375e15b91da9ba703440dd80c49b9f03446e6c1bd018937166e28f3704b241f26e4cfb300823fa26e2c26d04a609ac7914db78dde36da6e0cdbb1b821ba43768c3e9b83348437b8c429b7b32ec3768c009b771bbc3738db78de63102619c4b7186536ce2c385ae9b5f021488b4da988ea11cc7b64da788722db42154da3807211d40484d9f887210aa391c28d011e1c8c5744d9ba38a1c840484d9781b605826cac0d701b63d726c9c6ff0e21363e02f80349b17166c6c3c6bb0d25360604e82a285070aa40f6828b050535ee2e084269af3194c1684d75837e039c0974d7185d60e7c18d4d6d819602a26b4c54b014606d26b2c5850b55357625584c69ab3202c2d54d55820e0c6a6a8c5410db5353e35b86c89a9712dc2984d4781c205f26a1c5a91a831f54414441d8d9a1b6a209c413003e107269ec05908fe34e61f184149a6b1e5c1814d3185da445a696c7e7101616a433684c49a53085c18f4d2582561af42764d1d8fd21312674c68d0b6e16d402f83e50829338e175831c99c31eb43be4cd9881a16e265fc5930c3d322629e845f0a5d30e629f8c3382ea14c260ac5970069304e2cb85950069078e1cc86da83bb078c0ee80c497ff1d440c9c0f703252f262c985b6978b0b8c1c24bbf8b0e186a5dec4ad0a412ede3e091f922ee476c00582369767020c6ca4bb1803608725d6c6d909092eae29e853484f309e42e64ba783a21d5c0474ba580b2029a5cdd2c724020f8c87c4b8f87c210ec5c2c42716db2e540364b5189be47c48898122969b010458d8b3f82b6473c38d4b1b831e023a58bc69b0d2e088a587c5990c3d2b962a281b4955300fc21a8427152f2e540354a95809a029a53ac1bf01ce05f2536c5990c8d18de32785c10c6d29ae192811a94d3023c3ab81d2949f03b4176817c948f12dc29c855f0a5d28be0228479012509de2d0827693db152436d49eb853a1b6a4f4c07f056646b21e8c07f05660df41e849e78a8612124ecc43b0b8a01bc8c1823693a3205420a49ad8fea14724cdc4ad0a39264e1e6846a92b70bac18c424984920a4a4a6c039087e11e44a5c06b24e602424a4c479094124e68e791a49267164c2da48e7878a0f1c1cd88e68dbf018c36f4925856a476a40cc819242124361be816091d70f1c473c2f3222d23660e4910491a3192432385990c4922161ee8424910718fc062485980be1052429c1d301221d5e90c875690a3011c18080f89097205420c4845892619221a3c347067e1a4a421c5930c4920fe39a871e907748b40e9483985c60e0241bc479012120d608e9189047920ce05b83c6905f1a5436d482ba2c64692412d11b04391dd623884a08c731dd431c48238642489a410c7090f19207e1ee8426834b06940524819834e06a436d481786420ddc1e04353811e0d4c38f481587ce0f94349480f80d246149384353a45601a21a5c34b0d0a0d4a226c06508990ed603d83b4901b017487e4807821643a2402c07f24d5200e15692ae90030adc60a473381b21cca3fcc07b24f11fb603d92048ad704d42b5416180fa0582049c07b01250a0e03f828282c701f40b1416980fa05a2047c07b011d11460408450889f0204227409180f6024204ac07b01290a1e03f828682cf01f40b347e3909620fa3eac84b10191c0e42287028fa7211440f4735908a1cd237dc8510df51f16428882e8f6721443e247978f661e5a3c1c7b30f051dc63d987708ea71ecc3a947cd900e1fe23e3c8070fd91ef640387d48ea3201c3a847b9907220aa3dac83910311ec641c87d28f5f20e4407470990b21c223d6c85910491e7e42c88148f3b1ec441b47818f62208a3bcc7b110091dde3d887e28eeb200c41a4767900620823b1c83310011d6e419875a8dff214c37f475f90a61ed23a4c8530ebd19ce42186728e1320ec33940158e120052381c70300291bfe37f80148df71bec00a4745872e44c2233c08708cd02b604180ac8153020c05445b78d2e16da18ec69b06390c7e34d831e848301941204469810e11a2236c08708d918863658620848b0194122424380ca090a123c065048d0e3e367838e8a631b3429846258d961892299c6cd0a6514d636685348a5f1b34297412f80c604ba053c083014d029604180a48157020c05545b58d2e16d22ddc6970b7516e634b85b889ab1a6426a46238d96188a30fc6cb0c3d01de030807686371a6c18d43198d360c62364c6950d910e563678394871b1b3c1c6417f810a05fa0bec08502f9060e04281828a6f1b3429b4139888e04e23a1c69b221d1cf602890f28e7704d46ae4731826a3542395c1351a9d1ca609a8d468e4f04d46a1471d826a3502389c1351a791c1609a8d2c8e0304d469446e3826a3492319c1351a61146609a8d4a88df04d46ac446ba4f601a222ac07d01b206240b042778b3e00d2124c793035b20e43c041ab835a1b640d541979bda07420c2c56d0ade12dc29a41819b2e1d2209cc0b10d9e04e41e1415f8f621f3209cc6cf016219fc345813906a207141e24139864204e20acc71b028721443a1413982a604d469e8d410562050a058c68b0cfe04e4113815903020d3c0588e951cee3a146ee92ad0796274c1368ea6816304e40ab868b0cfe089c0c0834f0f3e056404281350d9a1b3c04080b1036e46f48cd8185030e065c017802302be49b46a58e751b02) (q (ReplayFast.packedGroup 6 0x5c2448414802b2e148d0843923ce484c8b7842f2392019403080151e3e3af48d78081240602bc4f58f16815f10bc901806100ca054477e91c9017e02bc1568f1b0db63e241e240af885e472406b806500c2467c8ef81d703a60c841e781891e363bbc8e686da802b468421c8151233610bc8f38027002e23d4282841508e210e490991d1091215cc8b791c900c20054057822d010201f477b819f0db508b632d8706815f10e48f3921322de10bc8e480af010203d68cf82850e0d02be03089eb1e6900565c280d723ce23d427c8511085e009c00b8505082a11c446f841f0ae602bc90d87410eba056c0e9822d0466005407a8866a43711c42b9877709461bbc374891091bf15cc46f811d0e821ddc37784a2a427484c00b842f23ce009c20a92178a0a23d2909d1e708e211fc90b8b85008210e48d081512426466a90bc43900c210dc76452158a5605fa909d1af10a53e2636b80b5002e0e647c4520f843a16e28b7c0bf22de02c26f2cae90ef637925d3c18f174d479e21c91e6a417130434952078d061a441aa51a188724682901c027002e120c901520589861052901c4d1082947fe29e8488a39b02fc1c383c0833f02fc05a8023002e067c8e680a4a3fb0a7416a51fb816a0b528fac18f012147be35e83548e8f03ec39a8746a3a3009c00b854123a1214e0c78852907f010441f51eb8d1a13528f3c061086e3d462188f50a3cb10c479d51e38522024a4f5c0b513d60b528f0c15103691c1e38384a2a1b309ec86c51d9873605fa8ebc7ef0f2e0c2a8eac30b23a7390c2d851d18a8610528e6c39902f9472e23b844ea393009c00b86990d2e10625c2cb85087210dc0a580611e814706060806500c2009c954813982721cc28dfc83b248d2e1621c8b8483e7141420a41f183e607c438451bd8f7e47e488891db001204728d7c57311e946b62c885b6a0771a6c81d45db856e45e22ebc5db0d02175a41fc18f107d187e22f861ea34f028c24651a5a5a2113a8d1c39b07893bae1f0844e9d9f082492b4ecd9d723b3c759818b1d993ae68d18eb9031a3baa8d1c18f03123ada41fc091107e03ea8d0c061086e3d025c2c061086e3b5a002c013000a2e128cec06300c210dc774519b80c210dc782518d89fe15ba8b0c39b22c14626238841aa30f16142d451858eee460e24f86f5094145ce21c84371ead45ae3e3911e95530f745544d659cda35928b3c2e1041216146b286af22fd43463af83f8a12f434484a85c1212d43462e285cb21a123d68b388f50df223028b3c6eb0dda22c26b4c3a11ad1458629f8175035d457e12b8f0aa2bb0e5c36d503b873e4382781d03b1e06097482751558a7e1b6a898c3291699449e12a824f20bd443e03289a98b221762449c6d711251bf638a87bf135108de37e8236a1fb1a3434881fea1eb0bcc879c399071d43a615c8236935f26bc3ee507d8172192a830c47f20330f8c2334fcf81a215f40f34fc5879a46827d5c0d9031a058a3a5c2af23b51c8e89f824087970df414683cb02c2000c007872287971d2c8e2877b0e422014002808e85a30f2c13682d09f1302940548f81873643820b4c51b02d11c8e15487228247036c0914f3781ae29aa758c3eb0d253abe158823c9d5b0174269841a9d53031c03b419d833a351a753c4910c3a0fac2344e9183ba3a42752c7b90fed3a8e3d6878c9d37111c30a45a58f1a1e5c384884f0b4a1b1274cc2e702ba449a74bc6bd0d253a561fa84cb0fd61fbc3d787970b5e19bc1834e9387ea38462c385a88cd319a43358e109d2315142c04d7186da35c2744c3f30bf216a2742c5910b691ef63de88109a7316dc2da805f1a71350e2c38d430c293a061788105063d39f61d080a3054539e61ff840b00690ece00d83b29cef081c16182969ceb01640564e73920a17ac4374e718b0e16ac736cd35102539ae07983069cd3020c732c2170549398e703889c9cbf427c7d9828d2155238e10385b091b7235c46d855311c523e6158916291df1acc36448e591de23942ab88f891df15442aa88ee9cbb00ac1204e598a8638aa72bc3f71ca719cc726c7c70989392e2a584889c0b38143ca4e498b56390e3d787929c7f0b841824e3b9f92062c7b04e37851e0a2c7d54e31817a02ec04380851c0615bc2994e2f9f220a34830487d90fa0814105886890fb2184103887c9c57021c04184889c4f081c712c5870b553886347831e9c3b1bc437388f89c2f161c13d86169c2b112c28e4e07810e021429d8e069c23131c1828e0f8f2e1fba703c4b10a69217642e8029017604bc27f8df1917e1bb448a4893962e0a923d2c7b90f49223e3d785a8910f081c6b2485d90ba224c703888f0756221a42ecdf110ba02ec1e08df1112600a40978087010a384470784b709d214da6facdf31be9384601480bb025e057427c8083010a3e0405d80b303ce40640c781371f8937ce6f98fcf031a3e22707c6f3115d38363d0879a9c0f0e9c1d888c49beb37d480c4e058f8e131a42ec6f310b9380e0438085096e14d2700c03900d649cc3f64dff8de61b9c4624dfb917e1be44794df18106021409b813b0355229637788a4912737c44494df59f8a063c7c04df38312062c7b54df18dda22aa6f6d185023537a602c80a89bcb01fc154926e9bc715f42b74ddf81b64aea6eec08122c5376e1378dc52111) (ReplayFast.packedGroup 6 0x2ffc3ca4adf977a2b7c998cd81265b483c2344d818066007c6c0520f8172483a995c58b0c62185256fcbbd088e4cac2c38adf07ee4cb4046847b0f9e4cbe3d69326a65b297c3768a5a95bf2b7c3768ac2a6572b343768af6a653023423d524d8de24932993d3170c294c9633d86da99731b9c65c498d8dd626324c4c9910dd62622647cc8f0dd63282991c79706114bfe99086eb16824bfc5435321951a2d1c97fc20b05c20c22645cc8b0dd63262907c2d5255d36061f583e3241d2ef61cc86cf1b022ef497f882f0a4e0e4488b868f05f20bcc1e380b7018611a400f83e3014e0a9498ec5b504454bfe9308d81243e2ef497f524f8de2493a97fd2e525be4bfc34b931d01ee4c7e98692b78de64ada98ed31f26124c843768c2d07ee4c741048a06a643344c1fb931d0412296298fc6f30dce2fd461783f726364c768b793199022204c3cb87c726320c2298dc20914114c6633884c8a62f189c32e53158f8e132a989c6a3181d1ef68b787bd08f54c46376928316cd4c3e1ad8a0699ff33fc936c6f124d94c364d1930b8dda2592984cbf30dda3292983c5b71d4e1972982c36706d2280a981c36913e94c061b589baa5ff14e40f152ed897e05ec298528987ee447a90bc6b90ba5446e36782f31b152ef629f817525111206240869703c611f474287fb8cba124432544819b02485c1cc87fb09020a948f3911a8ff736041cc86cf088e20bc0f192df25ca4984975867d0726055c95c8bbd07de1fec287848d0ea602240c992ed0dda1bcc4d152ed92be0fd44a9521787320e3433e868f03c6120423e82a50b6a4bb26c0c3990d9e021c22c853d105e485c0bc8d8125c9446e47580c30382480488d92da91d705fc47552ed871a0e4417c92ed04454bf660c90d7181d4bee17983bf071936061cc858103c619f433a838d1b02018c03283c702a20d426c0d2251b02031297cc6f90dd6230a0f1c6cf03c54bde30285ed147d4bd62ab851ca5e71f546d952f181860f1a977c03124014bb600d801f02fe030c90052d7a5ae1972975d2e90dda1b9c60b52e998321bcc67947a78f4e0e12935cbf90a22498692886ed24c1494660186f3197532b69358cac9a07494437b86f30df2340a928d2510de21bbc6105251987e1bd4611521fa43e1bb492852e5a5ca4b9e37886f30dce3092972d2e10dda4b8e37c8d06a5c3310c3758c2299ff30ec37c8cfea5bf4b7c71bc6f31c6d4b7e58186ed15a94b763dc8bbea5b7007c11140c1804e030296cc4b900694b5e248920107c6469a96ac6cf249103060609200a5a71324967c7c710214b2e90092c987d60f8c2da52c5880a3a12961c1bf01ce05fa960c8490f1e1f9c1828671098d4afe3c8830aa15341042bb90a898db18ac3188c6ca57b00d417d84bb89761a4a95cc4ad177a44ac2624cc78aae331a95bc6e712cd4ace1b2836714a14abe2488660a55b1a546e052aba5561bb437c8cf6a55730bc953c6eb1835496637686f3179d44ce92092590dda2bca657cbc52266495a5fccbf90dda1be46574bf997f21bac60152a395c61bb456252978fc620a430d4d05a52e1bdc37c8d04a52f4a5c37586e918414a5e62086f518494a3e60786eb180d4a3692c8af30dda2b2a639c3f5223d312e6258c72a5034a045bbc6ed16ed4a069408c1ea51710142dc52898a6219ec36681e2a5070d6471f52818dd630f293fc40f24f708642dc5279881e1232939cbb90dda2e1a936c6f3183d341668286ed18411d3e2218154832303dc265874f0321475e8eb84caa4d71be4932cc0324c31b9c600525d8dce30ba92cc6f90dd62b5a92ac0e1022d3aae71185771d5532b665686e7195d493e373898ea49b1b9c57952498d2e1b6a923c1b703cd490656a8e378dce2b5a1e5c2ad0795376e0338dda93b309744ec42d1855a0b42717ce371c5d488603d874aa3c71a3c1ca50eb810643aa021c04323c5449e12c91269bc706f46f14b1b80822c6a402c2b310091fe601c87f8a39314fc91041fb83f647225c2c1c3170948ee0e192149aab0e7c6aa51f5808247d28d3c54b234d48de0e292aaa46b07241e34c338a7e30ca918c6cd0d9e060c01886cb2332030c90081c1016147f617691fc9cd30e747344d71820e35c2754c04d1d5148a62e58236935f26bc94a522182ea14ca90dc175242f14c4909c691222d11ae37c846aa407082c14a51fd872e0e32443c5e5110d479e017801b0445474695b8001001a2eba8e6c0cb23f9069606481a4a3930cc41224005800a08e28d7c68f0bb146863488350846f001411b519f83d6093411a519d892607242b64eaf83de3aba8cdc05b022d45be1fb8db28bff1ab435186a91a3117d62fa85fe98d7312c638862918ed312e316862b18d52b6635d85910ba525ae56c8c4b01ee25aa882c5ff18ce180450745ff8c0617fc521435380720d4a875c061018e44120cbc0db0316065a54ac0c7152943a629c90e3896214c27c4c59d00690f7e1ef8473089d3cd615b832322d929ae49c9270832f0f340cb8a6a970b123c295856c93d70dcc36448df8a8a438a433c1c5078d214e34086790d0e1a34383d13f0485196e156865921d5107e02c80a48467172c8744015802a10e48ce422d8a8e13520cfc199014d02be25684c4802f01044294015885e479c00a91d111e9005690991e7002a02242179217004e)))) (q (q (ReplayFast.packedGroup 6 0x1b9c07b8187088e4b1c23680b9006600c400f8d810156089408b914f17ea02343de8f61040a2912645c18703220e642408c83a58e11b4061803111d506962a1920f105e48040d28b9a99030bcc88b92fb02fd313e1b389fe9893061c0c886cf182a120496f928d177b483c5de4c15830e0644963846d018600c49078bff873223aa5ded2011736150c2c0882f034b007c0d248eb82fe23ac1c84b7789be3dc2546d2b713452a163b387c094cf12ac3844a6381ee4c646d949b38de62fd24afc209136524ae2558e04924716ec2db840f182906460c8926a90ab0b8418144cb9c860c2a0c8c1910a7a2ef42658a6310aa1d42458c68f222d132e0c8853d177a132c42ac58110aa0b54332485581a219923eac2f30ce71aec1a844cb810e1b3c0c8853d25da132c34b845b088e4a3497292810db603dc3ea86730dd622c442a84b70d6a352c364838906ae1a4c2cb8591006a3074207932b0b7620a410092be90ab1bac972928f0b5612ac3548b27098e0b843f287ef0e121e5c42a46738faa4b9494680f709fe4b9494785ab0956357459987ef0f8e0b8435887970ce6215618487d78b0608042db47d5a5ca4a3427f86ed0df203dc66585ab0956381498847919c0a38fa2d5c3711a9d132e0c8853d177a132c3eb879112be248c2d5892a8f23064429e84cb0fae1d4437986ed0a22268a3a8c6c310aa2572361c6ed0df2263a2d5c20b12c6111c2c385ab265e20222d5c5871b660fbc246865d0cca022431382bd0c2a338414b44cb89961aac2d58c3b0a224a022d5cb770a22487a265cbbd032225dc07b853d088e16ac36187910ea21f541058a670b02073453f84cb098e0fbc2548671091a14c4184808917fd299e07b844718520c241708b330dd62c9a3a8c6ed0df2299c1058a850b0207343a883590a222dea542c6f90b0e03dc546931094cf03dc5338aaf153e4a0c2868795150a1f1c1fa84ca8f23161c07b84470f221f541058a9b0d6e2a3456f4c298b0e2a3256fc30b06ae1b2254dd2e50b02073453f84cb098e0fd42558be109ea303253fc7eb0fde1ebc3a98a7f1b651d4607b830b23ae1e541f78751091a02240ca47d58d9e0ddc540882f21ee1bac2888a788f23111c37686f90f22082c3ea8511151f082c2c38a3d06ca0c2c546c3870f251f5637692e50faa0d9452c47d59d2a143c63e4791955e2a7c28689b3150a0d941048e948d871b0c61786eb185a144460d46c38dda4aac2888d128b5703dc22386f30dce30bc2c38a8304161974313861510521e443ea830b0d8616aa53fc19507de0224246499186e21b224bec5f91d2525de96f85112519255e170835906052556170835904160c0a494c587070f1ee4993419194c606441c3897d0dda255a1c3cbbd266206449518387125124c631386608dc3015c05643878dda298c5de86cf24c22fe4539920f17ca2fec29c8469011a082c4178033003e0fa405682250a623e541c386e11f2124a60c88bbd0dba4a8c5318c8119762a3c659808d041632cc6408bf9241e11a4019801f07c602b41128f9307e6143462746dd8d8249820c8ca6303221b744cf86ed12c51b765de9331177a298c0c8893114fe248c223892912aa1bb44af858704160fdc907916f08d22024019801f07c61eb4112906b0dba18524aac929134626444b3820b07ee1be48b7898f102213dc3e3911f130524a64bb86ed12a9248e49486ed124529fe53192b694e30d74736916e926324c4376892a94c714fc3ebc39b243506465de93310321064e248865c83232ef40c8927701ee061c22386ab0fae29fc0468a630dda4a04614853907ee064a531cd0f07ee064c29c92808faf2ef46478a71192a328429c87d693570fa475846ab8d82487a0c8cbbd266206421e9d1ad0bae2b648ab419195be03dc5de8447266606441e986eb13561b6429c85270722445c1d282df0d0a1a3c1798a63011a1ef45af86ab151a0c143c9878d0f721e64995832b19ea08a42ec4a8d86b628d2531c6eb1922322c5a092ff0b0e082c35587930f1a1c243d784ab1b66320c1fa84fb188926ae5de8adf07a61bb40c88447266603dc0c389ab011a1ef40c983f1255630b42868bd893571bb45f687d784164bb45de86cf2612483c41784690066007c1f48117044a14c47ed83870dc23f5a1e9c191088e2ef456f933301ee0f4c36c85390a4e445c16f82f30fae02343de8cf716d626ac18287950ea215e40ca49ab86b629123ebcca519324c8410587930f2a1ebc3e38db31aba0fd464284fb18910f4e0c88447177a2b7c99980f7030e4bb41e9808d0f7a064c68983f118d2143495543d3994a32641058bf5241e1be42348c930066007c1f18117044a3f641fa850d189106465de8adf01ee29c40c886d90a72149c88b82df05e60f4c3758a9b14c61f5c18287930f5e45bc10489aa8faf0d6c4d543d39546299c1fb83d30fa30c1498a879487a70d6c4d94191977a2b7c223933314e203dc0c381910dda29ec1fb86ed25da2ef43678a81241e20bc234801f07d20f8c08b85311fe20e1c3708fea83234bb45de8a7101ee061c3678aaf154620bc1fb8a83241e11a400f83e907c6045c2988157070e3fac1e98190832703dc23d87d10fae1fa43a984c9032612a40ab853094e32a343768a70a6671bcc373914f17ea023461787bd84160fdc3de4bff82ae) (q (ReplayFast.packedGroup 6 0x4d2e1cd926122fa4bac90f88b1261138161038a5881374d1c04d4d0f873605b4702409ba43e0e6c6d787f70a8a1b3c6878dc1207645f49a6809b0dda22ec88b816d0332441c2c04d0f8d9e2abc66a8cbb095640ec581820b269631f41fa8d0ea69b4404624848f17354d2e28787f6a69302e42b853478fee0e6c2a286cf105d4d161fa8c46a6870fd42fe88e2994f12b42578ca69d4b3a9486d4af395e60c0a9a0c6b90d263e262cd8f8886bb1a941ae533f992a00d2993c05f082e4a060198220a2fb0e6c0ba9116a26b305c1b28a309fb717ec5044a6794ce20223fbc7f725c9379692f849e99070fdc8b792cf015d2d5e8be88088b4b0aa46f2435d85c20d743848e530b4a211c18185a70d89257e105895e90434b3c8b747f78fee4aac27f869507361b3c4f6882095e7390c6d949ad8416081c4e14821a26a2d5c641839b15e64a045fc9327084612b4225882105e622c2410c587251a108c41086ed180e2c9c2ab89ac904320846124c4587ee0fd46224d0f898a332e9678db299071a541cd86cf13da1be43758b5717f22bcc89a8c1917ea2b5c9408a83092e0fdc225858704162f8c2d784fb190620225abc39b0d9e4cfa579c4ff1fb526b69a089ac953f112c687482199ba2a7c2c38b6719962084579495796ae0eb466e482184160b8425786b11042255a9a0c2e10d621f8a4afc95f14bd4cfe2a5882ea67b1acc4c8533b8d6e4ce61b786c8980b154c60252138b0e185a7edc1750736484c29f8175073630e429a8e051fb54cde14a93358f06204a999c9571c863892997c2310b994cae2478568a62b12444d59200a5733a9430a50df80661302748c4c9259e3842650c20b10a922c622583f72572055c88b4825a59e16c23f4c3f70fd11fde97293151a5a3a441cd86cf25022fe4417853f084612b4993844b0a2620940ab90db0fee1ee495c83ef21be3a146504825a26a0e6c4588824a64f2fac3768c92a6430d644fe53159a5a4b9437c86eb17ea125c2898be2a62316d402f821ca61f1ab4985c4ab1ca54bfe05c856ea5fb124c2b452fb891e4b1a97ac4b90d2545f63f8917c93070b841028982a5af39e42da515b8d0a1b22726c15122b5209672688250b6d4b560fa85d8a57f0f1c1c852b3891e11a2951c3f1223d49e62c885b8904b017c41247b18f621faa8f7c12b23dd486e22592b8a2fb12b486d514f803a00cc20a4d878d2e16446c350df99260fc463049b5936a0d841b189b6936b26d41b58ab0813f152c04f9278a1af41ac758ceb106b24c3a835c36706d20d744e94ff186ce0da44fb4feb86ce0d9451d4fdb891e15ba7ecc2f907193f5e56b836b139d3e5604283909f0302e42b442f985f20bec01a4eb193c20d9459840fb81f645f40e94e9586ea0552748c54907364b52736c2df060530162aa8c049c9b22c42da4e0583920e42696c6971535343e25792f499930f8c2364cb3a56630ea624c0c10a163122650c6ed2656307264cca070df228ea64ac6bb0b3a1a4a648c05501960292647c5570aa63322645c36b137d32061798c8101c2445a641c7f125f931263de80c0982b1a3c1c64adf86ce0da45044a638a1231f24c6d0df0d8925c65fa808d150524a635c86928997132c6d947bd8a0a4b920c8c53b0962017c02d84d4818324a44b880c103221b3c3de8bf8925330544b886951252078a4c4c6950d9e0bcc35b8692930f1a142ec497181824982416c2f307291fa63f48e10905312ac1fa8e930fd3393440847cd82fe445a361c3f714c512062558cc0834b082c10489a483430fdc95c419583420a92060c1910182069436784810f7903060c880c1034a1a540ca84810d86263454d87528d871a544cf8a9b15bd12060c881a50d2a078c4948ade834b487c060c1910d9e030434a81a50902150c0f187bc890306440d280c10d2a1b3c963846d018600c43de839903c6151447541a581821a540ca8191088e305454d84810d8606944c485870cba189c30a8829105a1fa43e689710dd625724c1c35b060525c64c7898712e2435c27d898292e3261c4b88c29895a0fd42624c1583222b7e0c992c695371b3c7c049298a961202060c191018206940c88a9b25c903060ca819112524b9456f85430b02483c0604adfa5ca11b4019801f07c6089496f8c1518521bb4367930b15024c2456f8c2c98531b3c6528d13155e2b7c4d14c158de61b9c367931f15062fd46178adf873615141fb820b1c721b6a494c1950322111c97584ad263e4b5c56f930912522ef668986ed18592b7e37386f3185e24a45fa4a9b8d2e0e640f185450a86320a060c0c1010e48045cd801f01923a440524a8f80be106253fc3f71a5924a61fb89290fd613120cacc8b032a0644367921f25021ef69078bbd258d06566458191032a06966c0920f2401065660a8c8b032a312407b81910d9e111c3de86ed0dd629fc2a181a501ee30b4540820b153529fe95592e514f2082c614830915be0b8435b8b268f7b30546458195189206443678187088e1ef49079201006600c400f8225022e2ef453f41a5834a160253fc0f7255629fc1058fdb0aea2a3c6124a7f95061be454f47bd81ee4bac9728d13155e12b42a1820b0b02073453f84c68ea7483c9634195989206443608c8b0f7a03dc97592e5095a150c2c081cd098e1fbc3a981950112483c5cd47bd8de6) (ReplayFast.packedGroup 6 0xe7c96f926123ae03cc8f053a9a5ca1a5c3658be9073e0e6c11383ef2752440422f86e727574b7c3768a8118022e4482c871d182d4ea697286970d962fa41cf9149179147860f081ab0a56160284cd19701621b6a25dc6b90975380e28a91e12132380c9b25099a3c20bc41cf93a8a0b32b541028a069f47426482c82911f453e96717909b1f4a0a4482d51e1873e041c8f08d54a72f021c9cb53a9820e4d5a9d3c56d170a0e3e0e4838ea74b02cc16a53a3873e1a5c36d86cd25524b1c200848c957b0e9c55e45ed8c0a17b4526538195ae2824541820527013a260b98e889d2f12dc74b4aff8db62bfc0d84d819b0211a29d0c593273f18f4310539d84f60e029cdc05f0b69452602f91490829269e83e82d4859f0b3c4d34837808a20da988c68f03ee4c429ccc2ed063548f62c98d39108547060e09144976300bc5d84705a38206c40da80850e0a038491e805d01624e5e1f18034a72b035c08e53938b261884312863f1b02119a9b0c9cf0dce27328c5c0cb26c11c769a692568e0b00cc01786cd228a462c0618701a55202c220ec3e908cd089e20e8ea90c9a1a5c972871d05fe0e7c5f481070e56078438080490a8a15cc0c381af044e1c1421880d7094a03e454987daa7231a3429a5349816e4d229c5d38b15bd1c7620e871d0b7529c62ff8a70a71f0d340a083548e3b1c7420e8057043a165c2da538d9a3231f42108cd4a7131bb49c4538b8dda1b9c9c4cbe1186a4dc62108c0ca6df090c89e416b82d606bc0dc80f0a6cf4dc4557534789be377a957cbcf074e2dea758c45b090939361b5836113c51cc621c8efe8e3b107474286970742028c38e92e50a8a2fa436586870d9a16e4236829b26cd1206653848119511c7605183a1083a3a1475486970b2a16e410b829b1d624d1c972854517d21b3438e8e4d0e522b7c95793630e621cec30886e715f939362a2803106ea19fc72681412316454c1aa416f82de14c29a3c3a10d2e1a2c9a352afa55e4b1a65fc63d197d107620e91ad26de0a6c33253878d0a0bac9c2c7230bb14e0e35d9193a2821a4a8bed17d23252c1e1d58b06a7032b5c92b8b92a6ff27cc9bec367137131c663885ef142d4ad606c89e893e3278c4f883a71411449e05792609faf3f5c95a89d284c30984786912720a54dee5738cb394560d946064afd99662bf29bccc8b158e3fc61b489f8937b3fc4562836b13794dde1029256a6eb0d449b9c0eb0d254dc668f827b179d107620e936fa4fa19929b6c4e309ce442a9b5c6bd09754da62db868f0631040e0818034a6cf4d8c330536585de0bc401a514185ea45029b1ce810db54d8683e8660a6a3124c3254f338dda2a02130c2611e653ac67588620a2830bdc01a4fd7875a0ec44f24e81a28202c220ec0a307421a5c7eb8e811a7a0f8c2a4841d08d9322e1b38c8aa3272e441d88b30998315546604e8187421a5c74085490212464c36d525382e614d28c9c0b12326494c0d74e81874201640518ea90d2e1054019824302724d1a611ce81063e0bbc01a4af198462bc27ebc3a10d2e4d42130c26104963c6256fcfd715be29641b28c42a6bf3d04855825521114d765048c370be22f8a9adc6eb13f94d5e0da81b303b645129a8c6cb268f1b6c9a2c54525c92b865708c00a27b1af489e52bf8146392a8fbc6910699474e6928514961b0eac1d68b0c9e6741e48938f3296432e041d88b2095c328841b28ae0a2fb0eb41d58b189b8b3714138826d04b63c5a870c0e301ca1a4a835c6cb0db53fae0de856e9907320c83c825d1e653f5e7eb8b029fb70b8c1708b109d630e842c986970d96189424885b507c63ac48aa84669d630e8436590e098473fac611836913f92bc657889c306d62b2a1e8c1ef07a133ee51d823119f53a2625f85309caf29541b28c3e9a1f1a846694bcd8dce2f32641c25704de3c62619c9b5186530e61d086cb17d130ce7588abb15aa0d7c4e64be98a8a1b6a4dad06b1369115e8808b9b08ae4422558d1d3060529de2c38e8886a70a441a94a718d4e3342530cb31144b1bb45bd4a13841608244d848cd8bf217ec2f98a128137026c28287f6802b005446648b190921b121aec4ab1449026e04d86c1243e22c417982ed0cfa0b7c04d8587268a1bcc54d8c39156229c4256835d14c22c7c1058c8294e329dc5928be9041629c2558cac915622b0c25686a51cad22c604d86c1243e026c379809b11621b9c54148b1a57e026c9a28c3322fa1fdc360854507361b9c97592df1162082c66583ef07ea12145f18c4926a2343c8fb4c338de61a6c54d839b186622c636086e725d622c45fa4c338fee30cc3738c0f17ea12ac7ed87e8a68b1b7404d435d8b0e0d7295fcdbb013525562fd8a048137026c9a389549b7b0fdc9a249558cfa2a6c17982ed187236f496f895525d64d641058ccb154f0fdc9844955954e327c6758b7518760fdc4aa4c3985e61a443fb839b02ea30e42b192be92ab25549a6ce0f015d4d2e63d86ed17bd026e04d934b243e026c9ab934b26b61fdc619839b269a4bac45886ed17e54d6e04d934b24c130ce2af8c32a6af026c9a5921f26ae4d6654086ed155d4d5e8be92610d9e40ec97592df04164d4466583f526ab31f49a9c6ed17c1332e66580aea6a313d43fb534f888234da9a5c4f70fed026e04d934726954d3667988b11949))) (q (ReplayFast.packedGroup 6 0x124c6e7438f83860e3a9ebc23105ce0caa9eaca7d186209ec5c553d38836140420b41d58aee07529e8c2a9245d4f3e019802b004a00741cd8fd8a79b1a64366853b0db503ee06b80faa79714e42a2817ea7931b6415140a9809a02a29e3c70107c602c29cfc3b105ce0e0270ac4af1c294bd62cc939ea3ef152426a4b0f8c7a2c3a7bec18f03123df27e5c5c521013f0e34191f69a2317144484d09986e2e2c1d88b2a94931abc11892f48bcf3d8c7e1818b1f95177e2f38d11148629542ef8a4a947f290c4e6820b13611806102820715e9179e3008a491482179c51f4a498bc217cc52446018bde17ec3008d089a234f1c68885eb1a154f1e2f285f71a2d1d5e2fe8d1083b31d5c0ec4e5d9cba03129e2c26f00e14f0e1238243067644fa9e0c48f0a5640629dfc48f20314ef626f8ff2a777145c0bf4633a46218ca9dcc3e1084d4ede01c806a87070b9c1c1531d838605f27bfc07f00fa3dfa454c8a902352ede028931c95970d7c1ad8aca927b24f448e8231131522465db8427001a004c44853b5a74614d429885b927670f8c95953b188be2eaa9d7c0f71c7d4eb611f821ca7574d9401a80ff06354ea61cb831e95d3166c2ec469d86da0bac34e8ae8a7471a34298853507d64aca9ccc11d06594e4e366853f105d4dbe247846685271a6c14945d58b321752906c05f272d2ba61b6936e82bf018c1c880e7006902561f0808104562a440af920d2432113c574815d01294e1e01d80d903124e060b18ae500d54df61f08424a6ef03640b14b3f967e47d27bbcf791d6a09747bb53718b2618829b1d3630659438e29d90e2925724ac71f536b88123a129b1c4db0e114d763df91110239037606e80d7098d07460e8922d00d54d3620485b4a663137c843530b85c61c226c9cd9300d94c0e26f86fca5eb0b9c1d3832aa55f0e641c64a6d8d6629b42ec5239982a188290bc2230442483e1ce82eb06da0c6a6bcc2af1af143ae0e490eaa3f70e6414f41138a72044a744c53f1d113f3e1cb9398975f06ec7e742d1855a49bc3c482d08dfb1bf421c9111023a00440018bae9bbf01f46ef51e180a244da8c9c6e50fed45263f587af11c544d61ce86daa21f017420a50e98c961972323c0c30c8d426604180870915416604280870a6940ee8a0936a866f0cdc3494ea38c82485a74bc6830d0a03c2701c39b010a02ec4738f948153031c0544d558b2a100c2da4d4b829e06d2687c5bb0b6e165420a4cdb8d1e1a041a74ae5a36e1c42382c5d10d25089e8c8815483231aec2ec4015844e1c1400a854903212b7635d84b32325005656e87050a9200541d082270d2e2b949724cc188da02c265fc597042616da647cc8f1982336a564d2af18851c1665f854b044e123400a8227197e2b24575854b07421a5c28a81e10e0a2fa2564c54b159132fe00a83a1044e1a5c9a28add197e2b960f08be915ca06c457f86cb0d9a03f48e080c3258e02c265fc51515d713e49724adda68a2b2600a869703c52b0e2cb85b6948f10ec3fc46bd8d7a4bd2427c0fd077117fe2ff8d0e802b1ef4113801506ae213c5618a47268a2b249d087f71d0a10048d6805f1aaa1a148878e02959300541ab884f1586291c2c8869719d234e465f8d710fee0d5c1e180b1270e3552561d1ad1d0a017c2c88c33043a29c635d823f0bb1213e00a8357109e4b94523c39f0d2e2fa43458d5493f727ec1b5937c93f72b041b489f2909f4b9400a884f15bd215e3738ade909f1b9c27c93888ea72b741b28a1a8e3b4c0c56146e3a26a2baa34ec1f52279157e564836913f50a4e1758d8a83bb09ec14941138abe352a00ad345044e4b9400a93a11d0a46b41f782010226396420691010cca483c8fd81dd17364e8c2c0852b035603cc96f91d724c1044e00a869725ca1b949d08113073e2fa43668753016209268cb8664822700548d68e8525ca14148a440158d2e4b943728227002a044c87c91010802483c954903b109e0922089c0150d2e4b949a28113073e2fa436687530e39044e34b92e50dca005408982498d3a310c5578a5916062f3c9b382c3040a09249bb469d8de64d7434e4113a5ca089c3718857073e044c0f08ae490af4b9400a86970dca213e3738f33243e4b7c3768c351722281c2c5863104f64ddc75186168dc74eb442792e5002a1a5c3668be9073e4cc452386e50dce29c490f92df24c21bb461a8b91181a162c171930a859f1c9c16786e2909f4eb497280150ea61a5c37293450dce4eac1cf871d8d2e1b949b190990cc11b96367839b17d100563de801525ca1a5c3658be9073e0e6c11386e521f244041f7845f109e32ec5578a5916062f3c67982050e39213e3798c0327024d3460c46e5a5ca1a5c3658be9073e164c2db91490b691a7661b93810d421e5c42786c4802b4d1411391e1002a0646206848c802b478497293930d2e1b2c5f4839f07361b9c00a84b10d961a5c0c8821d22161a742c981f704024b7c3768be1186a2e4437283b110ae2cc200ac0151c0e164c36586970b72100c2088f3325be1bb45f08c351722416435386e507622cc48a088579d2e4dc2372d2570f1a215c91c815721d218842a786270dc94e4e34b86cb17d20e7c9c951e18b264b9411393a90b7243e497286970d962fa44218201073e4d14113939323c24eb637386ed18022f841f88bf2a3c3) (q (ReplayFast.packedGroup 6 0x1f2634291ae8f8302141ca91e3130d19de7b085a71ed9171e29c85348247048c291cdf1044b02cc00c851300ed048e2918123017608942e38905121222841e288b707561adc00c802b2672090c43682231e36094478745c7844a148c09185c50b8e17942f18677283e245233bc0bb00561adc1e29339048621c4431887b1e35171e05d802b11fe227c1e288b50756090c78d42258a46048c00c802b010a34c41798393044a171c2e2867710ea21f41218f068cef171400c802b044a048c2f2802b0486218442f820b1e0d171e00c802b1a6202141798393044a02cc47d887f10ee082c121886d05aa457c7834523824606142e2842d92121bb445b41858056091405e80bb010a3c5477781850c96105c34783c71e360e5424a4185805609140438f1f030a3c942e086231201105e0438624830b3c543088f24824702ec09181850d760f1a0c2c1850f82105c08c8123017610b434684ed078e26442cc8087122a23b448588e109be3d4c22588d51cb223ca216c5d90246506c3649420830b048c0438085085a061429b86830d1a1764a0d86c91bf50616091842d0d9a02f405d80210166021c04281850ade19dc36c85230d7202ec2e3868f1b5e0f122e3c02b0bb24f74349442d810e021429c85350d061a342ec941b28321b2447e886f0bfa233a20bc5bd017a02ec0438083005a006420b85c71d6a3b943e085171c0e10b42b787c91dc6396420d47c987c210cc23b91a5084d10b67038517010e3b941f080831d6a00b400c808509ae12dc2168bab0f76106c96691cb1dc51f0605e80bb0ada15c42ae84f5086e233a2e3c12309d2171a3b4c18b03a5171e05e80bb010e00a4042812f0ade15c41a185392722064220bc123010e021420b8ef11e5a3b7c797851b0ed1105e2e381230176105c1e385bd010e01e4190833506863cf478f825b056245b220bc1230ed202ec014841708961f0409786bb066a0d0c0c885990d92242a3e0c7c10ed302ec1e38087010a1aec19a834303221a3429b86c911d9105e1f081230b7a02ec01484170ed2113c3e491f9246610b421384d7086604bc19083431d5e3c723b4c3e10b7a02ec01480850f8204bc3fe87690f86109c2198ef50a363d3a3e0c3e10b7a02ec04284d70f8210b220bc3e1024616f405d80850f96105c21787c1084d105e28b81230b7a02ec0168019010a105c20c88c70f831f048bb87fd078d231e1f085bd017600a421684d7025e0cd41a18e5911ca3cfc790850b04b621ba3fec32106863abc777851b1e411f2e1f0802d0032113c3e491f9084e10bc20c8e070a1623b22e3c5bd010e020c0168019010a3b6475a8ee71dca146c1f085c7089e1f243e591f9238a109c7d5842f08663b2c77184d30831171e0438ee5010611d475a41238b7a021c03c942111de050478487fd02463b7c2e38ee4912b47e421347fd91de050478480bd005a1c0405d8087010602142ae8e070ffa225475f8f2d118e4d740c248c7810e3cb40418ebf005a00642868419118e3caa44ac55d1c0e021c041802d003202141be8eb71dee225428684191dea231e2438437118d225605e80bb23191ff62ae80bd005a1c0405d8087010a1ff40c2856f0db213ec1c8843711291ff604380850a1a14e429a8691086e0e5444a455d817a02ec2b684f70ae1048e47781411e1216f403c81231e5e0acc38580871ea60f840168019084e10bc2198f4f0a161062091c5bd010e00b400c84df02461574216842b07ba10bc7a684191c0e140c27888da8abb02140438ef701b61efc8889290824716f4a1191f10f7e1d8c88884df010a3bc406d851b02461ff41d8855ca84716f48f891f900f20acc8ed4f098b7a021c0428f451de6508c7708f091e8d508e0438f4501063b140168019284614342818419086e3d0c24388c788ee231aa11c0871e8a020c76280bd005a1c0405d8085030a15b49aec56f0a7a13ec21b8475118d3c2606d84df26ba47c243dc0190056088c04283ab116a21ec43282091e11508648a88fd10de17f4a0fc8cf283223ce37588f29e133bb41be8f08a83b0214793c399072134c604283971a611ff60428ef11dbe3cbc8f887fd02d10a4675f8f0905223c9aa0dc0bb06660f1aa0cc02d003239649e98444a3d7151c20691eb19b14c7601884bd17564c7429754178732445c0e080c4a82b0e647ec541388b2158429754118b2600c417d862110860e4c248817b08cd503e0438842a4f7104493d540d873247eca05c2a52813032c053540786ae1a5434d8c33025613f47548154a80b0fdc70854038872355a99ac5a713893fc614b93350b5d19de36a8677030a02140624cb38dce303a573c69528062b9c645ccb306ce3fc2573c6950d362b9c6458ac6a8071a5457550ff8a5643faa00c321246908e60f5824f04714ffe3738a229037082448f470d8e1a206a9fec69b0d2e087c36b8ea90e7a0a8a8bfc58522fe16a29fdc47f08354fe634a86990d36313456d80f712dd4fde0619106a7eb124c2e953f38d2a4b929f8c6ed19a94fbe9ec865c937326e407b891aa7db1b5433d80bd20b215a2997c6af265d4fae2da85b7061a017c10a8693102a12fc01a53e9a59211a29f3d08920160ca485b53e58d320e844f653e384120d6c1708e70a7c30fa42949200a7bf438401a53dd867a09029edc055015940ee81d8034a7b3) (ReplayFast.packedGroup 6 0x1a5c8f386750cfa1a5446d8153027e38cc1a88c3291b700bc12182d30096006c03b86970cea19f434a869b0886054c09f84fd02920d4446b8c331d063a1c6e885a709be3332025c6990d2e012c1d9847111b6234c0938d2b06420354326811b0e8223763bb84a08097234c0938d2b06421a6c34b91e71a6e03546a6804b02361ce469f807f03da0f7437f48db803600c434b8699085e10642188d4c91a71a5434d837518663512253c69b0d2e479c253803d11a5129e34d869723ce006c14488db00d61c4438c92190eee237470f8b1b1b12029c2388579094d2376018801b0d2e1a6494a84a108e2029c20d8d6b08f2386246dcdb91b3a36646da8269135d235e01180290cfa19ec88381c7038603c246ad25f0941234e01d8d9c919f26e450548cba2a60a92464c13f06a1231e34a869b06ea30cc74548938066007c44948b7886210bc45b8ea9086e500a45bc42f0dae0b4c46388b70549231e21786d50dae1a6c7508d83088235349fe807702a6053c71c804f1d06386413381b51b620c040c78916916f1b5434b86990826017c24483e308311756359863d0ba922be95d91bd11430044212489f913e4194844824f1e81227e44f825d04a23c3244fd05304d23c6244ed2f5048d2236446905704e23c1a446c26504ce3c8a445c39303820e32444cdc519064d7a43fd311043d21f652686ed140121ee818825d1df521de13482511df921d61d583ad162121c6376935a90db1bac49048658ed6217637c86eb14112006076817c8ed727f43768a3c8a470eb4583450396962e8c1d38c0283f72ea45aa83a7181d07c64db81a513fd01e62888079032f065c5f186f918c1065e37686eb17ad01e633281970f8201e421b81f080f310dc03c84391dd101e632e819700f218fc24a81c709d2148c06241f1892a197431f8665032e01e46e784391e0a1a540f88f4911b2072416980cb1066140c76483210d6e1b2442e805f00ba2f2476b841308e22cfa0f8c65d0c7a10e40cb81f106520c9479181fb1e8107c632e863f087207c436486b50ed6070c77c807d01b6477c1598f308ed714442b741f18cca197431e86c706ae125431f819700f210e415e869503f63c8c15b81f11df2070c28180c5244a032c764885d00f601748ed8ed723da056a0f8c2b700fa20048ed842109b61384919916d047a07ac0f8876b04e9058606d871f0e361c848f681430eb649c48f481608a474d24291856e832f065c431c43708723d420cbc6650cba18fc24a80cf02a601dc33280cf0cba00640268dcf220e23640e381c3086e10c480890bf218e3ee48258197205d140e28184f10add2176365885d1792164c431841510ca0874421936d08be4d22432c31127d61b6c2bd924490c72054186914a90bb104c20c83e3220247fc2b64079803200b4a078079083107ee365869503f613349e147c1819e1c2e02980768c8b144427f85668a47197433284950a06158c88380cb0a46117c753855c8a474404291455d9a72104a291c8430825147623e8525277d07ee3659153179207ec12284fb803a00cc20c41fb8d2a1adc364824303f6007442544958a2223d2010cdff004110b61b68ce2881b02f432542918a8e103484c427f803200ac111427d88964ae428e42258d0a1a3c2e9408b8072183403687810e31008604580211be1048e71d8fc0812b3e0c80a818d1f9100862d5802110ca1bb44384079817a02ec703850309e215a2010c021017602f40598e5d003200ac1e380791a62507416a821d012901e605d8021017a021c015808500f21574091842d096a0892091c55d017602f404380850b7a17c42f58123044b14d429c918c8247157405e80bb0d1a12dc20b856f0c96143432e88ca80f309bc12e8021017602f40598e5d010e00ac042812300f214dc299868d096a12dc29c84170c96089414885c120fd089648488dd0aaa23c203cc021017602f40598e5d04ba048c1e38087010a01e480f907520e6146c44e88af074e222203cc021017602f40598e5d04ba048c42e8085078e021c03c8225204a3fd4811843b09be0acc385937c844b217405d83c704ba008405e80b31cba021c24a908d2002146c26f843b119213ec46b412381760f1c0429077211e1254813409584ba09bc134905081171f0433285230f82022c091827f0a22089435b80bd281e19140158243017602cc04180290032218c71593c90a96151c36481e706de087408b809504fa21da431c02b0486218c48188f10936234a431c5c10b8a3c92430c2f31b5d1ff604282f307251f063fe87c090b706347c247fd8a46048ca0780bd21d11f0605982dc8a47022c35d89911be1022e091808b017a02ec01080b31cba26a43598df084fb020c13e85c50106021478a8f071da60a3c75c885a8117048c045940f052302f405990e905b909fe739890e84fb171475e408b8116061605d83c6812b020c14880951d760a2c7604095851a0a3c785408b8246503c043808300f202142918861111a242c45f81850f82217445383a71de63ca47628f451dc209f413d827f07c2036c04a922f2356112c8e2808b02c51f063fe87c0830b061448248618246148c430885f030a22da430c1230a46503c05e885f0c96061432f80bd0c96240c484888b120218ac1d68f4a830b17140c2485f8b221acc2ec87fda2ae46b23e5c0831f49)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68e0d188e4841b1724013804b0d321a6c1068573041e176c7098dab11ca061c05181d3245a11aa2edc20d0a1e009c21c88da841f009c03386950d3603cc0aa820f04ca0c049b0420f80c6083436a80271cc216040e381250926176a106c20d004e083c1348e8a8bb73a3c47882b500fe458a235c6970d32382c224842f08263a0a107c20d1c26009c2e48e6103da00f4169828900d21c4438a87190e921d6c3bb820f0e9a176c0c3846b03a51d363268471087212822edcba51d06169c745420d8b92009c01e806700961a5434c869b05a61934132820d11ca501c28a842f00de1c643bb84a108e22e94222420d8d361a54619832115e2009c13285c9007a019c1448187041a05540cd85db1bce203c6df45db84ca00f4235420d84ca00f434a8699026e04ac28a842f00de1c3c38891b915261d242ed8da5041a003c42845db8642099401e81ed11d208346d08d990686264c6d645c9804e080413fc6d7054907be09b8350804f10e4013874d112619343ba81ef04fe360c46e844884ff009c3a688930eea07bc34b869b0c9a017c11181f51ae609fc6c884a10fba172c8fc922b1d3d09fe013874d0d2e1a6c02f822303ea35cc36a86991126106c244802504fe172416984911b1a1b7c6e9825d1ac6176c6bf41ef8d2e1a6423881ef00be106a0f7c4711aee360c01f84730892361438788cf0922363423492f522a635cc0f782b113b1233e6bb807f1b220ad48b14775804e1d34449869b0b92012c34c82d305121dd470084790ff2061c8cd8db1031a37f475092470a1e233a3bac6970d32017c3ba40c188d24acc23680c3018205f4298474d804e35bc01c843900d61c643bb82890ff2061c70084710b921a5c34c82d30c9a11d423c8e3d1c720f8c20d805d1b3a12940c68573248e37aa013c29b0b92019c02586990d360b4c32684390cba391401384450e9a233c6ce88e580aa045a467c6970d321a6c9fc896b0bf6233a3a6c29b0b9238b433e81870332068c6f583931b3a03644f488e4804f10e414d80830d2e1a6402c874d1c7a23d420d8ba5004e061c0cc81a327b237ac6ce8e4101b200ec28d938091eb1a6434d84710146128408b87dd1b3a48ac1bd474d80b21a5c34c874c91cb464471a45c9887217223bad1891c0117263ba804b0d321a6c14485c911ca23d470c8d830ff2061c0c7919b1b6123d634b869b00be088c0fa86991126106c238804b0512193447a919b1c02357c01d806b11bb237438c48f58d2e1a64449841b08e20a240c387f91ae6490c3ee922b00e209746c648e58d321a6c7048e391ade1fe40c3818f1b3a235e02e81168b931dd434b8699053638e402c85c90e9b0f8c9fd45c98eea0a6c71c80591c5a01fc704804b0daa1a5c34c869b0cf6193471e88e500d6000c01d8d9d022e066c0c380a31bd614d44f484130b9238d428788d70e9a08ac0b182b50a36391c8ce8e4091af1f0c3bb91f3252a16f47208243233a235a472c70f0e3246c43bb84a108e217248f98e450b7a17141218e288eeb0a24326803f11ea239414d843f00d648ac38c87dd0eea23fc71e47758536012c32687c30eee4a54720848f11f61dd44808e4491f7145c29588fb1bd5240623392c700660f6c97a8243084e171471448fb8d321a6c03593870e1e36740a18055022e061c0b180db026e370a472c28911ea00fc1f7804b0daa1b5c34c869b0c9a12344728d6f087e224c03587190eee4a546c488fb092623fc6c284670a2e14ac6b381b1270e466c6af48ff88e6128247dc6790c424acc25084731b092396144843f007e239247ac03f1c1224b421f8d6b11cb49d451748d79c8a391c71482b904ba48a22e4c6970d3200742e441258d2e1b5c34d922501bf020c13f82a4809704940a5802f0cea19f409280df0d361a5446b8c3306a2090c2de832101c2012c34b91e70062006c34c864d11ca00f413288f5085e106421f8dfd101e376247ac69511b623ce28792e491cb1a5c34c8dc31bd649c421c8aa90e8238e43bb87750765236e34d826526fe239246bc12501be3744025869b0d2e479c71980d50062006c34a86990c9a236c20c8e83089210fc3878719239e1ddc08e84a509ae15cc28a44a7864209020b5d1cf2521049646b867d0cf60494078869b0d2a012c03381b702aa0dd40e186d50d3216048e988d70cfa19ec09280f1009606dc0e186d70daa05ac169864d085e129a46bc04b0d361a5c8f3802f0d2a235c093813b0282039c61982411c2637dc7198dab1c9e06242bc91be91af035434d869723ce012c0118029244a00c400d86990c9a235c6ce8dc3007623cc217806b0e1e1c648e78777252212847208471091e106c71e84731c7123ce34b86750d2a1a6433d84191c7210fc22487190eee128425284730ae638f428a848f09d9235e33d804b0cea1a5434c82d30c9a00f446d88b711ae01ac38c84ed0eee4a1428a48f18e1e23b621c8e0a91cb1a5c34a869b18ce28541048ada91b7012c01e80670062006c34b86990c9a10bc03587190eee1284238841b0889012e169804b004600a433c86750cba236c32080c50bb200bc12081250cea19f433d815302920d3c0e080f091b7012c01786750cfa090c46d88e5118d236e46d802f0486012c33a867d11c22396093815306a1238634a869b06ea30cc2e28e4e91b700bc121804b0d36) (ReplayFast.packedGroup 6 0x98c8b248c79ee600f421d826900da1c3c05b91cf236200f42de807f1ac2357c6d3917b09ae00448b182b3056a3dac7ba85cf0ba2231c7ad84df023650047b848c7868604bc0749372916f033c759807f017202dc21c86fd09be382c26b8f710e1e1c648b18777056a3dd4422864d250a15ba449c32110650a8626b84df0541222e2e28f7290a3018406780c4900b0ab48b1479d887609c42138b9500e10ede1a18f6b06723da40938129064204ec7af8f65079a01fc159922f1f8a4a740c38e5b076e3d741bb817c8f1720546c7478581021d248ed4775817219223a6c4371ee51d261548f648e5b04fc7ad422b829e08ac7af42a1825e3d6a115c1f5054200ac067801d00ee10bc7b2807f00ca1cb432682a50732441c7b883c5252a3dac3bb82b304551bfe46c8b76823f0c8408f46758cb2129232dc5bd22a518de2e08f6d0cee10cc6bd8a850c11177624793e08bb749c47ae45c980fe463a119c24b1ec21724759823304a608ee0a98f688467194c15c85cb047608cc3c388311af21bb431d42338b9647e49198427002608ca11dc5c91d660ae42e5842f0e6e03340a9813f1ebe3da47ad83d5064e35e488c823a8b930ae412a8439245111868bc8f5a86030abc3298437060211846bc826f04da095c1318eb31ed23d8c7b0814d08a63d7c7b585c91af60f6c00683e10456196c0b28f6f0f3a15dc23886371ee2183c95945c9855e47e48ed846b80fe3d92230c46104de09b412b82631d663da47b18f61029a114c7af83cf1ed5118632982af0b8210dc23087dd10621294375863a88c3194c2e084370fa61bcc30543018b8210dc15786530f0e1e143c591f90f8a1ddc6bd842b0c6e18ec39784a507b60f842aa860f08e23dbc9598f70827b3dcc12d813d1ed109fe6848bc3074e2dca11ccb6b185e0e9c5dd420f841e2ca41d88b88841f0eb41d58b1283db34241d683ab162907368be8ac883772c9c1d88b8683030e64445416f9802259407b8ad4824b14fc0b7404b895e09f2023c47908e63dba013c027008e012c69981510096009c6a280471a66234c33a867d02760d441a78d2b00ca06ec0928ae709be354c0a3c4930cb9012e02386950d36012c1ba8c33028d012e0a980470096051e0a78e128097052403080470cea19f4169814f027e36fc1a8834f0472382413f8ea908862b9c32e8e2309be1182023c02700960c8446981490d361a54025832118660dd46d58289008e35f401388d30c9a051c09f8dd0828f2c6c39287770e3e47b40c780410d361a5461983750d324e5453484d70ae61454221842f12923a0a023c69b0d2a012c1908c3306ea36ac01388d300c20b4c14d8ea9009a3984719807f03da011c09f84431ba2060474180d71cfe0f7415991aa809707340138147041e0c044698d2b00960554693833301ae35240b58d3e809719d433e820f004e0c04469814b069e34ac0a3806500961b5c169846b119608fc13f805b162d11ae34c869b010623940cd8d3f030e34bc03f80db24e2477c8f682b50eb2356c0e988d90aee354a180c149028e08e40a9820f0dae1a5434d8301186609046e88e331b560a9473081e901ae056c0238ea900fe1ce422186ff07ba3a0a180c1470472054c10780650cea19f436b82d3069e060402682a48303054c0e680770a1e110c27e865d030211ac2e485db0bba15dc18045dd8aee3a1a2edc6970d2a1a6c5788dd11d063a1c26f85dc8b931a5434d8e8b1d562bc2235c8d903924fb2230c02111b20c0613386970d3636d474e83012669060634a869b1c66391457880210aee060211cc0510345083e0a38027051204fc4698141026e0d0c6a28d271a920f341078d37125a068c6918037174d083e34a869b0602215c56a420d89be28a20d1c6970d3607d41114147804e051c69d86750cfa1a5434d81531c9e23246194147839a009c36a82d3028e018c0d188d30252049405e81411a8a08349fb8580841b02f434a869b15e215dc9fb8d52834704fc0a341998dd62b7a0a3c147004e0a240cc81a31a56348c5a6814b1a4d068e0a381530333009c33a867d0d2a1a6c14483511866234c6be8dd1169a05246d5418191b239020a3c8b70536009c0c08147033209440a98d368333054c69f82b11a21051e6ab8e6f1bc2051c03f82b1018236e20c0c6750cf2176433e86950d360d4461988c711c238cc12889de8183035c8ef402781821a6c34a837503020cd419983210b92009c02588b71c161c3c8e791b9033208e412788e90b8a39ba0ccc6990d36371c0ad92711b4237bc0cd88e48303066403f80c10282009c01e81811baa0acc5ac4181804e066403f80c1029606046d682b31b7209a48e14181804e1a6c34a80c106ea0c8401e818083331a6c34a80c106ea05040a58321004e00f46e58da50303056c8888715254105ae03f91dc8183012c2e4820d05a605ac09d869b0d2a30cc34c80830daa19d433e86d70cf60d3c1a881bb21de06045d781e7232223ac297846328261184060418183760664473416b8d361a6402585c9041a068c01382891cc207b46d5816b030e06640ed8df701b2239c73f8805030224320b5c20d02761a6c34c804b0b9208340d18e61004e0b4c3268dab1ba207b403f828902d6079c92381bb1bee39fc15992a482d715cc2be816b0e1e1f642358471094505ae74380d702d5)) (q (ReplayFast.packedGroup 6 0xf442de8f730f8a3d941ec85c88f8b002412b825d1ece214475943d18026039c7ae82811ec60f44325479d9ede05a41be8f648dff4804234853d0a610f4630783d11ec908f60738f5d00fa0f6491740139eea0a047b180e71eba01f41ec91db23f249bc8bb85cb02823da41918f35047a467c119825900263d847b38eb3084e10bc39e4281824e0a0231dc02f04850f6631d83d91ee919562bd86da8c7702fc06a802f0caa124c2488f711ede1bfc12283210e9a18ec7ad84df0e0b046c889937c8c7700bc05f86ff048a0d0c31d46ff8caa12447b783e109263dc405f80d50062006c01180291ac2357c2de8f73086e109c3dd91b70dfe0ddc17c8169086603bc7ae46ff8caa16f42488f6f09263dc405f80d500123d941598f6b079248dc190867796a23d6a32ac0bf0062006c0118029005e00246b08d5f018a3d9415482b31ece3dac4288eb3048616f42e788c71ee63d8422991571ed20c849c183430caa09c40778f5b000e203c7ae44338b9e1c12214c2670f3a4a82133c007000600f408d8f610e82454c3e185bd22f508ee1328f60841b08342e08f72841b0f74217842723f21f7494a864f1ee507f6043848f0012214422241eb80fe0a2c8b241b9a37a1092096c6f72529002e3bb849e801300247b1800b1eb607147b582b7025a3acc21c81eb0b9606e47ba41eb846e09747b941b980163d6c0dc8f5f037e3d7403e80091ec607147b582b7038e3dc40968eb3087239ec32680c30b7a1922096c00b0e5904662188884801700247b1800b09be3dc40e481c31ed63d746ca82b706521f12005c00b1ed607047ae8ddf001202fe7b1802585623d92005c0091ec60adc445800a801300240128eb302520832012c025001207147b581190f55009600480bf017635846af803d007e3d847b681f50486090435d8341025a1e2a004c11908523d6c08c80b7003a07f40fa800900ee054c27e844303d63dcc2dc8677145100267ad8eb3023200247ba842903ea3d8401e80690e1e473c3e781c10dfe365408e40099d66046401280090002000c1ec91de80130464012823b00d200246f6423b8232009440791a91eba0aec0e08f6a83d73da408c84df1ee207247b581eb1ec207d4214420d823202dc123824122ae007403b813f02a63d6c7b0814f1ed21d3c0f584fd1ed63dcc93c81c90cee08347b8411982323d6c09f8432823308ec08c84328477090421981f504cd046646d823f02323dcc21e8f6704da08ea46dd15304cf3d847b98267047510ce2198f728caf0b647b344339d6609a41388f611ed2455c19c83330865176e88981208867176c7ad44299ee6090419081291eb610a426f8f710392070c0de8f6b1eba3d7c93885db0e7e10f43c486571ecd10a612081291eb63dcc19082430b7a04843a091110f861c542198eb3087601bc0038428886709040948f73016e053c21e81531ebe3d9c7b483d513f213f438589f308663db232bc6571005234e26f842a804b189c19080b70482091c0fa8f651ec201fc15a88d32386009475948d386423d9415a807f048207d47b08f6b064a3da40a991c31d6522e68ab8f611eca4ac491588ec8f9f176c7b947c580fa477a2edceb30bb609a47b0915722a60c842de843b26063dc40e18f5d24e21d0488887c30e2a3a7a2edceb31ed6176c19091571ec200f43d5c0690f3b3d9491592b08bb73acc21d930300e23dc438781c3239e176a1ecc2b51ec9009600e8077085e3d947ba82b500fe08fc0fa802f0b7a009421591bd1eb61eac38b4025805e135c38b8f5b004a137c0e48f70846b3d6c26f8f71047e48d2012cf611eb6137c7b8802b004a03142478f6f11723acc0a98f69046a0f647b946ff9eca07d47b0802b004a1e7446386fe8f3b3d940fa8f6109ae00ac01284df1ee2124c46c88b71bc6034a3b3cf6503ea3d840158025056a3dd437f876585523d9c46388b68e2f0714097465586661e747b4460986421824387922b237219547b183330eca3daa32ac43b04ba17140024609887201c4705825d1ec23d8c0fa9157067218247ad463b9ed60acc7b24609886e0084032832106660cec19882431ed616f45548f6d0c123d84705870f2362473c8bd8011023518266b08d5f0f1603540b58f64887b3d6c0a780cf1ee600841908065048616f435d807300ee10bc0a9874f1eda0f7421387bf222249c4090811b1eba137c06a8f71006a070c2cd93f510a101ce7b9805100a649e40a980531eda014433b8f611ed2099c039843d141d11ee1ce913a877b00f4220806f0e321ddc38b87670e1e1f148d883bd1eea193c2e08d7b094a12843048da723e60f747b7847b091e1f3c7b887ad0aaa18d431d82b5177d0ef601e844100de1c643bb84931ee219541de463780ca0d04349881501d612cc26043d9829e0c043278f67019e0f643a7870a87b33db41ee8636846b099c7b941eb829e3d7c0f58f63064a0f3411a83d923da1d969588f6487b3048408d84df001236547b8922f010a070c15682bb1ece3dd406783d8846b053c7af875b0af2075a0f5c32503d6093415b82350eca48cc88891db0012046a41acf6104ce3da2007c3cf03ad002e194800b23b6489c919800f0479002e004800b10691eae26b85bd085e1eaa467cf5b11970d0c7b548c780fe3dcc05c80b70166231c759885111933d9c32c82a90516) (q (ReplayFast.packedGroup 6 0x10e47b282b123a104f60f591b100c604f400284d700e63acc03485bd1b3d07ae031813d000a01cc7598d611abe07ac7b180690d72139489f824100c604f40688f5f000a13a47b8857703d63d8c3aa834306723dac7b483cd03ad07ae38780731d660f440398eb302d310e4038413d80e6018c09d80d280df3d840fa80098f163db432d8aa8800b004c004812f064201cc759843900de3dac1a183351ec63da412c80710e1e46e4445800480df004c004812f064201bc7b1888b027a3d92037c01300120edc09740639eca01bc7b1807f00e63acc21c916900c501be032806300e63acc0048f73004209bc32c8441018a07ac1808f7502d2124c24882451ee23dbc190808100de3d6c19c83431ed20b447b5406f89be1c149be80030f861c6403741eb9ee616f40398eb30882018c1808f7509223dbc8f987c30e324f12031c0631ecd04f695892331d5d01be21c806e80c73dcc0398eb30042018c2de820d027a1714031c0731d6607ac0328f6304ba21ac0f581fd0d7601943e4806306a201cc3048eb283fb07ac14080731d6601947b1825d00c63dac15b846083d700840398eb3002635846af81eb04ba09a41388f631ec23da48ab81f506760cc43c58aa91ed907ae0f58f75044a07f47b14225845207ac010800921de08940398eb3087600840098d611abe08ac7b0915703ea1aec3c58f6d054200fc5b64229804201cc7598229027b3d8c09e91531ec208ae03983bd1d6508a60f58f7503fb0ae40398eb3087608da0f5c02100e63acc00480c5088212447b791f30f861c640fe820d171e00f47b0915303d63d8a106c0731d6609741348f6322a63d820fec02100e63acc2488f6f23e61f0c38c84931ee211040f58f630ba201ac0398eb3002635846af8003007e00f47b68f6122ae07d43c58321068219da0f5c073047a3aca039c00900c23dcc01080731eea07ac0fe820d1ece0b7432080c4841b07f40f585bd00e63dd47b9802100c2002421b80c5092208a47b787dd07c222520fec1eb0b7a01cc7ba8f73004201840098d611abe033c7b3843703fa3d8c106826304da3d847b4805122ae07d4198803508660f6c1f484271ede47e43c2420d8e5a07f47b18f73019e3d9c32c843703d616f40a78f5f00c2004c10686750fba1f843ec91f90f12109c150842b100600341f08f6d1ed6458c7b780530ece4e5a106c1eb019e3d9c2de8f730e9210dc10691b122c60034213420d8cb210dc40e86f10c1507f67b98437019e3d9c05c81eb0b7a00843e282ab112107ae7b9802103fa3d8c2e281eb0172033c3e28f67055610dc44841eb9ee607f47b185c500e63dd4010814f1ebe0184004820d03d63d9c1bc80c51ede10dc24983e11ee2109c876929483d73d8c7b9825703d508367b9864d05ba19647b341fd9ee6008403080090486454c7b2801d1ec207f40628077085e08ac106864d0cb2195a106c14f1ebe01cc7ba84931ee201fc73d82a9250e3d9a0fec07f1ee6033c46440739ee617047b98301086e3d9c03981fd02a61cf441a8a1083fb3dcc1808f67086e193c0a78f5f08863db4150820d23f23dc43ee81fd07b101ce039842908863db2214c6270bae01cc7b9802100120c047b380cf21de10dc327814f1ebe0a8410691f91ee21f7424783d991fe3dba039cf7306023d9c067807300ed0de62488850854310c440f4229829e3d7c2498f710e9a15dc33a8f7283d73d8c155874d111622420b4cf7509223dbc2498f710e9a0f8404081e90026002411481f51ec23d94154828b03d649bc8ed85a50cb21dec8fc8283084a109c30982a109ba136426f82791eb60de4465413d801201a4877411f84e23dca034c24722a63d8401e80291ed20994034922b1eca4ac445b88ce80530c8419c83331eb610a47b540238b2616e2009c46b0046004c7ad83d901aa4aea011c023064200a41408f6a8047135c011402980263d6c26b811f1ec60ca4011c0131eb60f6406a91df02d23dc409e8f5d004600a400480811ede123c29593490189047e09e8f5d01de03b40098f5b07b203540178d611abe113408f8f75086611ac4118244823f11340098f5b01aa00bc21e8eb3087218ec2de842b0f7e444408f8240889b04f47ae80ef01da004c7ad83d901aa00bc6b08d5f089a3acc21e8f75086611ac2538244887b004c01782411ee610f41808f66889b004c7ad84d707b2035401785750899172624790fe8aeb10e40b48f71027a3d740188009010200047b7806b091e14ac23387190ad211c43bb8573093d05a60098f5b09be0f6406a846b257504f609e8f6300263d6c03e83d901aa4d1c8ef8f71064205a2253c32123bd04f609e80131eb601f406a83d923bd0a0600483c682d30ca491a8f6a827b00bc2534013827a00240098f6b05023d8c0738f5d00fa0f641e38f65064245d4474413d827a00a41408f630f8a3dca09ec0131ed60a047b180e71eba01f407483d9017205a409e8f75092612447b88f6f0a361d346ee922f0fb21d8c2ba84a504671ba42ad413d84663d9c09e8eb304b23da48b8839305a905a61408f631eca004c7b580e71eba01f41ec80d5001217247ba849309223dc47b7922f24de47148bb8169102e23a22e4c3d90b9617221e8c25902823da211ec25d00e1004e0738f5d01aa004c11e91c507a2124c248879d1ee10f461408f630052) (ReplayFast.packedGroup 6 0x88c2c88bb685270fa414948f18d1a23c2531ce8514c51d4e72b8b008b371d4c5f943158d7607d456c85d3062a088c2cd839d0ecd298e0fa831504460e7418d4a5f987e1ba462142c794aa26c41638a0692ab30ac4aa8c3e8ca7194c25248a981b622a2524c3d511510b6e06882da899f133c8814a2fa336235c2dc4a2989062e92505c625092218824a8c89515ca46ea400c399054504f609e8394871707041c5880091d72cd45b08421169d210642088eb12a116b62c282090b5927b62a9855118a9272686790a30c224332193c327201d26e6030804f27bd21ee43d89cf040e082452f49b7a18a172c8444337a2820cda435c3fd10d51db603f82a923b518ae315876c935f3bac968937c9327150c33284890196107a487c90f197e39e2242c1c3091e451c01892a8883f122420f84848ceb12bc0ae8674932346b44c3c2990cc925ae24890188b5b17942d6495f86ca3b3a1dcc2f707710e0e0ae838292930e0c4a2ce0d116d24d627c92e69253148c5cc4917819a1cda488c6ed0de62442487c5b5182608642dd490d997e4b5a482cb330dce2cc2420c84111d723ac482896692131b9c8be4905876224d2481c4750769240627c88fb89fe4b9247acabd157d23c60788f88870b1e841c248eda2fa34822d3d00b1ffa169c8044383874e0e0a475c3ab074e2512473c6eb17e91c16347870491c3429432990b884530b8c11448dd86ce4c02184c2b7056641c211cce0f0611083e107823891b703a438b48cf89b214d2465c6a50d3e2d52464c505118f142c972410d991e33ca080c101021a00d20f3c1e702a9173635385cc9173116c98e48b786be292243bc07f27a1095612a8876859f46d4167406d807201b244fc6b915d122560c493768bff1b042ff489180f63dfa447c06123c1223624793a691170bdc9ba487b85fe257a43bc2bd1bb521ae29e8eb08bff1a7c2ff42f585ea325241ac60f189117e62fc92f68aab314462d855518ad208e0648ba4833f03240cf40bf8a5602fa40fc05b226d205e2798d3c901f14ac88448038d0646823cec5850bc21e723f0c6af27ad1e763ce911e8f9f1e7463947c58b0a4cba3e1c3f70f3a4a223d5c6991aa11e962a185808f3b223c3f54789923617ac4b6478580f243a23bdcafd260a27241b58ad08c5718ac68b86311a3518ae315862d1a291db668c8d210c52347a245c53d08b61004245476786da4eac085913a8b9b162c31885cc8ecb300c07b89668ec70e6c9c9474d81d20bf23a4c4050b691cb69f786648e1b164449447058e0e0d4233bc36f12b519d62258ea50c29196e0ae83828caf0b9c41e463ba276256c08583148c27009434693b08c1709dc31242d189fe0dd212dc25b05a1182622184128b931ba452c45a98b5207242e483c502ea124c2b884f9233917268d181b08b5314fc2a2919c8b4b1a3c17b82f525ad16861718ab08aeb164c01244e5880a16ea26ec5e11ac907ae24781ea89b305f40c181c30a5d129e044828d1f4511ae0178033229e248c20c446180ba212a226c0f723ad10f61d383b117c510a62db85de87d70fdc74840e581ca4b621edd3d70e1a4cba1c0c6170f4a0e021ecc2eb05264cfa1e8c39d042e308a1dec0e102fd0df602a80a686f30de42a3837d0a1632921bec37906fa142c53143b786de44ea1bec3790a82125c2858d0686f31b042a092e4869b12fc25e90e686771a6c9b287010d250ce65868b22866712448304301991e341a12dc89f04b62232168c89f111a09641268f128573082411b830a808b01140c58d9b02c50aae017801b04410a061cc82a484e30fac236426d8a8e20ba134cbc900be24ca128c26d04a221ec2bb905504ba3c42128c87704d209442bb8f2084db09b481a857720dd09b6136824f207a15dc84a426d9e0a15dc7ab42679ab21db2131c3f70b5108f6175836d02160c7211dc3a1035d08de72185ac846b0bac1b6913c845742dc84f837d205508a61048e70844b1b0497541fd873a34a20f5c3e3240104f68ec838c823f021c2478dcc81a732f42aa8cd6817f070c995406580ca07f205ac6cd0a7a01ce34d913480df2f249da406984f64e7a031c1c90add00a62d0802588be1892009c39b0d9e1a644f640098d1e1a041a6400780b24e5a002c6430c9212443124003800e0c840128f63000a3d6c001806322ae3d843b28f64800f01cc037806301a600947b18003000a3d6c03180b5016601cc75980131ac2357c03480091ed63d943b282b51ec23dd48ab81f50ba2001a004c0251ec600240028f5b00e63acc13387aa804b00940014009800602fc0398eb300123dac1128029023e3da2004c0731d6607ac199800904763da2037c00300c603443a48f668013018c0fa82430d7602d405980731d66004c6b08d5f000f0cf4004400380c602d405980731d66004c6b08d5f027a000c7b1800703d60ccc19e83451ed2099403741eb800a3d6c0398eb30482091c11a86fc82d30bb49d440038006001e23580731d66458c3878168800700147ad80731d6611ac8b191db0e1e47e40f580070006477c118917a83d701cc9508eb2827b00147ad80731d663dac0f58f63065204f20f5c1eb1ed6089603988b91d6508362be85c883fb07d43c541eb864200147ad80731d6604f6235916323be1c3c00192a0800b001409e8f62800b001426b80731d66)))) (q (q (ReplayFast.packedGroup 6 0xa6c8ca4c578cba315c4c94abf8d9e2afa632c6f324b918de367863698c71b9c61b4c578c4e3a6a629c4bd0a6d313e29c86da938b313c4e249b9984e17bc4ff42218066007c1104911922226e2628d0e3091e14d24dcca450bde3432488c5e10bf629322fcc5f9137217e44884535896214ec46780e10a693136346852e988302dc97f4c2b8d321b34258869298471a642598b3e982b1b0447948578d82215a609c3bf01892fc637386f314112f7e37386f3141217ec6174105822a04125edc1c901892f0e24980c4820b041401a4bbf8402495a263c127006908e625580f70472131a403c39d05d6483c1b6880706312eee1cc9238897312e45b04bb78dda31f25d9c92926a92df62aa85530aae314a494c6e70de62f8a0d8c0a30a9606c2291c54300e510f62918b1d0a4610f45be452392520e9c2918b3a975f0b9c3d3c27b0f4d2ea60e090e2942328445ed4ba7895e1fb25ccc27b252d137617084dc9223244463147a7889612bc0ae87a70a411fde9f286990a920e6c3fb4b9582ba436a5c7c10f08592e2613d8bbe861b0c343c54b87855241c25bbd2f30f452a4e588835091530e8445442ab82fe0ef415581688157032c05547719c8616b22edc207110e0b0c40987710bb50c961928a92897b0c9425e48f1864a23c235ec3250d79207e192881e82030c94080490f864a243a19bc325066d2436192890c8ecf0c943b3472d864a1cb2305c3250c150f4619283d08b4b0c942d2434d864a0d3208fc325023d11ae192846a81cb0c940724b6d864a3e225b0c32526810cee192833a87b30c941ec4883864a220a003c325000d1e2e192878a96b30c949064b51864a505a5a5c32528292cfe192938296530c946094b23864a4af258bc3251fb12c56192939696270c949b24b11864a450217cc32505f1248e1928922960f0c9473c4b01864a373a57ec3251ba52ba6192922495cf0c945d948d9864a2362572c325220d201e192880695bb0c9487340c5864a031201ac325006912ce19284b2896b0c9425a46378d3618da55fc5450736237c835809a957b12ac35685851ca5068e0d1916e950b2f449448bd494ff1a6c1cf906a94c74ef47df4a4994fe22c2520c1071ad1284637c8c5c929305744a44a0f910e081c16181a38346204a4dcc5fb0bc22842488c5ef141d0dfe2c3844b095a0fdc55f92891ca61fac1bf92dc91a7112c6a141a1888e0682468c02f21bd233619293b102f6322422f860b0c46236404c91fe9183305431248bb815a39d402b8022915f31346de8c6684ef1a4c088c32504ed040e1928111020522a605182a487f30f741fc483d842e4da2194d0950652404a3fbd06b0fed1f3e1fa85850f9d1fb62f291668faf17948c347838a7241aa328c0db0ca11d5e28b84668ca3145c0b14495a19617148494325892a2444328425384a63c2a191c3250646400a193c3272121194632886e71181194624a88ba8c6f0e5c86e45f78bee18dc68585fd18dd18de2f885e518cd17de50a8a430bc6292a2fac68f0d0a1a2c34893848bb7179486945cf8b2e07d42db43cb85c61e3c92b87d710790c5623a87ec8247152c2464095812a048a145c9e71529025604a818f03123dea111c18b079507667d9818f2089068e3c181dc826704cc466910518ca18145204133826631e43ab8a54826717d488285f7142904ae809904f1f762d347f9409385163e3a030c1f514c609048a9809306da018409581491f9d04ae028807722a22af2030c06100a207d40d18a630e7a01dc05c83150ca202cc12091530b9e024c17586bd0d762a4c09986370b6a485a049c1f5048216ac02881f514c6454c39e8223043a3aa404988d102562f7c3778be082571bcc37b8c788127054c030805103ea068c531824100ee02cc8a983150b9e1cf405c865104462a14095821d1d522004049412b88062b72049c1f514c63aa439e805100ee454c18a821d04462a1446880610346090405986bb0b9e02e4328812b0bb6014410e828900ee02dc48b8ea903b210dc7fd90451f16010445480930e3e47b479b83c5209122a623884750aba41320ecc051043a0a241908ea903b210dc8058b4d1f650766028821d0512088c03b80b30e7a3aa40308437064207642b9849d092e145435e914108022fc43798ca283b3076406b8b4d14923eb20ecd0071ef20f540c781d91635176e0fa8a630e7a014403b9153062a2a1403081a3048202cc35d85cf017219440958321122e176c48081490a2a10dc2b98fd11fd23efc4548fe68bb707d4531873d00a201dc8a98315150a068c12080b30d76173c05c8651115e018440a878b0d2626e407785da915f3aa439e805100ee08741118a8511a202cc030914107c622ba468c991054522be0288077017223422edc4371f8d04ae1a0812b152618da18ac05114c601dc8a98061016607d418a82408373137c2ed88d2801b22bc00681b8883b14a4247841c91530f544544ad1817634c41e24aad955a0b0c620416b81ae05aa55fc44b03412aae6068c430aae305a164c2c305922aaa465c6a3119527e623a849f24be024a35ec6bd20750d8655f8361181a0d8c4fc436186c20d7c5154ac98dde281255fc9d716a60dac5914a63a2a607d42218a8500a205240a98a6305d6090255ec6bb15630bac1b6834e95271b3434984bd897e12f401a4a8580a2) (q (ReplayFast.packedGroup 6 0x178c10743eb895a0faa22ec45d0c490e06173827b0c620e025f6c0d319ce1544669430181a633f2086cc8f060204342a88cd497d31ad436446118da21b3436580b1278e18425c0c4e70d2507f60fe821716fb1a3c2db424f849e3b324e4c05f13912cde21884391e8512ee46c8660897312ec25c8034808f011c6d48fee958b00c420c4553936217f4550424f812a093c2a949f788723c624f6c9ed167525ee4fb897a94ab17142e0908a8b93172452a4621800a1882542c6210c46021c0884a7780ba10624e4d2810831184624692c684d7184421a89c884b309ac132825920a127b63748b368aab2df42aa89ed18c1296e19f8154800700ec01c800293ef31ac4fb46119eaa3cc43088f58896b1a3434184b4948328ac2108a4a8e5710c43954a1d886e10e47a049f798da31ea4dac43923c926360418087090d20961fa882518e525ee6258c768c331b3430c49798dce287245cc2f311722c424b4cd8b16da2cfa0b9c1730069026e04d8d28926b151c34c81e28d5719b4264409b8d5624d404d48db8a1e0052458c3c30161186634b91548b9b1b348aa409b8de6026a0d7c1e11481041e4bc897b084225a204dcdbb0dce34bc373895925ce22c4083850f01361a9430286c5035e303c42488270fce1b9c35286c124c212ac88f8d5d07de03cc74289290b9a236c31b90f913ce484422386610c4e185430c858b27a9236e42487e7254610845f745cd8b7205a42c18657172506be10b91ad181e085c42487e7035e447c6ae83ef01e6236c2dc41078d8230cc45892e701361a9430286c10a0a143c3628849109a1e3c3f387b50b9a041c5fb45cda4c2447c1f78e850b9a4ebc52d8ac08b9b24642e68960820f041c56348b1916225f63738d2e9163319497389590d4a181436e88b1101625f44c1c50f1251256628292e691b71a3c0fe41af97a610845fe4107a75e256204dd2e703c2151404d835711b6041c1cf81b5035e35d40aa850f1d51236e4da809a8bf3100458944858ec22b74491409ba5ce026c2878dbb070b1b0400a409ba5ce15140f086a50c0a026c1c288db073e06bc60a86c51092202c3f385f9073e1a6c31b87a517d20f0c24280b091b7026c30292e703c20e1428786a50d8a212440587e70bf235a43c789828bf3130c5f68e9315090e16352860501e6041c28786c51092202c3c78e3f159a3a4c560409ba5ce15140f086a50c0a27dc2fc839f035e055c287898d0a0a2fec04d86c51702236c42482e7070917e630292e70d4a27dc287898d0d8a21243c785050bf126360f08d690a0a263453b8bfa93ef04240838bfb158a4f8c4fb4bed97f630245ec92a317d929de5f28a7717a5328610488548cd70c0c33586c494e72c4c18c45cd846217344b34a5b88422b3a4ffc6cd0a7201ca4c1ca5b13fe29ec4c18acc94b738940d2c1a503e2081c52d48db970209ec53948598dce2fd22fccbfb14e6328456244118d362162082ccd9052204148f543d19cd2355465f85bb08220f422fbc6cd225911ae2fc85f6805700ac23548c187322302267c3e5099d22e629e88b88ec31654686433f867e236a026c761003648c436986d10d9e1b34026804f26ad0f6e35783da96471b3c59143d98d360f625a8c08316a1129e15e84a688d70074235415f9f2a057a5a5d41d16952c5e7ca8b168bdb1b9c2f64c518a6a11a40618d4718a1351640a805d0835331e14d8d6c93b30adc4ec47f78d9e1fda42dd12f1aba330a41ec17918a517d61ce883c83030604574427f989214ca0f6c1ed04fd179e33e85f48aa7179c7be885b202d034e0698553198d350e34782ef05e22c1c2da49b9937217842fd8a00972b12b45ca4d3b968e2e7e5fa83a7173d040e081831e9a670e7c0818b130635181660a86049a5f39345048363166534ae0ae921a896b4b5425a4d298de6349e3738b329a470b843e84b9985ce2e623e8c0f70fa1348608781688cc70a6c3314d1f8f1a1e64890460597e218144944c558dda315211cc2e10471294e29c88ce946f28dc52949cf939e1bac4e14d1b8dd62cd264ac6970b663252688c3a12491343620085b498cf02742444c2381d60d3a57ec40315f92f7e25e852e973705142c041cb839636ea082c5950b2e041257ec5910822308a42cc39f17d117b63798971256d072e973850f03950b3e29c82ce83974b9c28281ca87a304141e842cf8ac616020e5c6c117be005497382cf0e0217b45ef8ce91d0a164488e88591a72072c332434183be05520e5cbdf15b219048d686bb13521a5c88d802105a60a6457481cb067a2bf446c8d8b0da216020e5c6bb135202c46c39249068214e40c1857b0afe072a380c6970cba19942a18701173612448748bc9053241aa5cdd1011d020a7486e47018cba1a5c74291ad0c82264420090dd18ce1c02167c6c117be005497385ed0d2e008435d8e85235a017c5cd803108020f941f1914b1cea446c4d483d900c202c48cb82ce97373a148d6805f0b221aec34b80210bb22164588823f0cba19944c983250c7a19049088b9a9a174a1c8744d0980422c1c59485b499af18fc80c4ccd8de22bc265ec1290695328e03089a890b316d442c85b6992b13343494c83843608f263cc68f18f1248e2dd8401124531e698885b698e31cf43324c6f842a1d9a2f6c6e70bda31c2633c6cf0da24aa41e286650912) (ReplayFast.packedGroup 6 0x46b43628c371092213442382310fce1ed43cc832b065a131488f80dd0cda07b4118932f27320aec31c873e822b503c04d40ab95d6045410780ab0f7a09dc58586ed05de2a9c616424b8a7214c2055c115041e02ac6a191ad2711083e08a89a3194a2abc046820f1a26092c13c8cbb07ee0bbe1e181cd1f2239d4833427998861414971420f822a02ac177868f13463294557808d14b22dec1e181cd235a16e41228d191cea08c47cd41158a6a1ef410786e7119624446978c6524c21bcc08a40ab8156006c05682790786073418980ab003609e43de8031235a16dc2c18593070223cc0e683c3015a10543768ca5155e32ec63e83f10b3d09e604d814d0f7a02ac29a80ff04f20c7229acbc901350c4e189827716163e42189c9a3194a2abc125808d1f2102ae05583c30f7a46b410781cd25ca09dc2878413115e419a13bc24b0dda281c3588a808497344c7028aae841f026c0a6d2f51b8104565248bf481571a6c35f80ab0d9a053408a824b1a8a083c1e18b2101361e8c0e687a724c20b1c1fb90670dda081c557420f8d36053435f80ab022a1b341258d45041e1e9c13b82c706be2892163c6ed14b109de0e683c30d364b943c183130a1e22bc859420f92fa0f0c9ed820f04ee17b47d742778d360c4c5fd424b8d7e02ac0a6869b1586042c3f141158d9a1a6c08a8c2b022214d20a6c0ab063e0c740a6824b07860b1c0e688f3082609da163c0ab063e0c740a6824b04f30f0c13c820f11e609de5d98153166d083e107850304ee1b9c1fb8d3a84f323cc2094277841e07b40fd879d0a05092e97280ab063a0f0c35f869b04ee026c0e682791586143c3f18245003e4cb452985c91cea261404d81cd07860b1c0be919504964d9c7178f328497426c82d824b20e50b1e0a88997261909e616b8643058a18ac8574277863a1b3435f869b1176164c349850f0c4a14b41e1815117062fba0a6c6d90d9a1afc34d8505096231ec32e8d02820f1b2c13b40ab820e02ac35f869b04f2042c0a686cb02220b1a13cc10f0155041e05586bf0d36043c08382790707342c33241078d961fd2055d2e5063a02ac2828106829b026c59092610902253c1c18944820f0f0c0c1850f176611ac2098631166e40b4863923f029a37cc4b9810681570c7c36986bf0d36143c28289a10fea2b0c138809b048a32144a780ab124d22de161909a858f1a4c26089ab0c490b1616282c68feb164c4d043d9897a0f623f1cb2906491e8e5458c9d193e286c5f98a0f17390b2605b8f80858b0b2461f82c905891ac61038c2c8ceb03fc085803485570bb41cb9117163e0aaa32dcbf31876112c60b465780ae331a162c2c5150117ae34788f08b931a341a685b886bb12b41ae438387062dc458c8943168a2d6c2f2815d16ae50121c1c5870d62172432b82e70bd61f8c61a87a30705195e5e085e50fd117ae173858b0cae1f8c3cd87f5116e305c5ca89648b932e744ba8c9d17e62524643427981361ac424085c9128a26c42c5827916a62c644a18b79168a19d45ad42798b1623b417382790fc617ac32d49b198fe345a13cc2310b1609e43f186290cb71e8c32d45c9813617224cec6f1143d1ac63588b530d5a2dc2358c6af0d6233423d3cc2d140e1e9c600494581362dd461d894513391e9e5208a80815702ac3d3494f929e26c2520cb31186a30345c882e70d5e16145338886932f054c1274985948228524a7ca3114a2247c51589e113de2ebc50d494594de2f1a3d3c98512ea26044a7899712862674653844b0d5a2e62055ca6505862d240558a9905ce29bc86c89450f4d2a6659c8b4516b62dd41f88d2a94df33ac4a48d1481572f0458c8bb5173a2f1c118844b011a41ec0558f9c94cb26c4493ca65154a29bc493894915312d266548b49196a28844a48ba09733162c5cc49a198da16e2476cb910dee2f2a32dc9a1179623b45bc865b19dd2c4e3478b13081e16e25fdc78325c92a9e5539260915f2fec45747a78f4e2f021c1cbc1132e33941c18b708f4f265c6688ce5193a1e9c552453598a226ac29a4c85950225945988bf3181a2e4460b8baf187531fe37b8c348ceb18a433a4c7b8d263a9c4674c77a81a01541404c6d902a482a635c6c10dce1bcc975921f08962fd2004cad100110fb625e83ec92e70fc41fa897298d3021c059841e98c34d242b888d919792f368e391390a61105e5e68416982300d4232860a979b1a3482c487587ee45fa1d3c6ef17990e0604d81cd150230d461d8b3118860e045c841bb874e21d40dd495792ae30425f6c4391dad2ee65c982e71665098e1fb92d304c52dfe1c683c7163f0e340e09116961307346fa46318c6210f23e7c6ed183918c610781ed0c62140c3e781fa87632c241d883ad16fd2c2658483ab163d17e620785f8970710f40fd8b0d884207b22cfd0a120ce0a3c7da445d8b3e11721d3cbb9184a0e9c5b343398152352a0fdc1fb06720ec45868b8286032fb41804c4f986a1bb468c4c4b8dce4d4a1f6c46507d9302621c8f4897fb502c14f4bfb97f62ff46584bbd98ca2ef2590c09b17792c2e98f86ed150202345f945038a062c841d583ad16152f6663486ed17b12ff61f883f5192d2fee1f983f518fd2f9e43c827b114d1bfe2bf8072832714dc0c986fe967b321459e83ad17cd2fde3668c4e97df37d498f463183da))) (q (ReplayFast.packedGroup 6 0x1a6c4ad874319c62e3c11e86d301fe08d44b48b6d006a03941f283e90c4a0b1c28789e7115e0444834905d0cb61bb49b34111840e4d62083d0dd17361b3422b4005800a1ec42d5805b0402141428784c724c100163d885ab0fc6016c2d1835712b6338c1ce8005058a1b6468586610c96124c5cd400586ae1f8c3d88107000a08f467180ff0222256c36c82eb150a18940ff8b15092200d41f68c61173500163f1823d06ae338c07f811112b60e745c78d710f6216ac02d85a3068a090c5428033000a09dc287846b14ee07bc9ed88af0f8a428c7dc904b218e0a3c1e68a8083df43e46488664820f338c07f895b047a2e3c175869b020e07bc08886d904862a1431288d1000a14a413b8580858b177c16282d706850b1e1638a068687190c31542278686089a315c62b21611f8e2d592df0f62143c2d58adf00b61f8c3d885ab15be016c2828ae10b56016c3768c4b140e082441284f919151f8e3768c4b0bfa281a3eac5ab1b811f16457841320d91ec62d592e48f3f03dc51046f78dee1e7652b86ed14091bde37486f7141119e635b933d026e0bac33c46a5984a0d9451e42658b5a4b3c639425f8a162fe212cc6a51471094e1ab8d4e849b093412c82531e0d093612f824d04ca3c5a352c6e914791a7e375891c8d3b1f541a58803179917ce4108764898f313c30f85f3098e312a30fd3f1181917ce63e8cd51a32131e2f1882487b30bcc957434f994a0fdc65d405b8d822bac02d81cb0d821b9c37992e517e2303c54182070a0a49844128982846b008c4b442118d3e4c4a0d2c5a30349016e6ff92e710ae0e741ab895b0d36072c02d850f1b764374332873d08dd016e11a81cb10ae0d5c23d839d12b6084402d861f25cd08d60e5885706ae11ec1ce895b0422016c40389590d8230546dd82930dce1bcc4949261181e30dc2f9879c81cb1b341ec405b81fe016c175869b0d3a08d40728b6100c211ba11fc6bb16224e3c1a7823f098d19ee754848c85271b2c1498b0e8c3f27fc100810f01e619ec373861e8cf71b043f587af1c4a487a33cd15306a1187e42d8c0306d6288a305c36b138117ce1fa83f317c90d06061864a825304a41a044dd91061972139d2ef2289099e01992da81bb25f43608dc10d82037404d86cb0be6137437386f317e234a4972852325ea2a0c1038c370bc21614118880904ce09cc3cf82bd12621f122f0cc371412221c54145cb8b96424226ec5e101361b9c37984dc8bef0af433244dda5ea30da06ec0dd1b7502861cc91fb0502117404180a105f22c5c97887b081bb1b04972809b25ea1374480850112521b9c37980dd186d13762f9809b09ba4bd40bb86c125d6498496f86e70de634a42568a090fda30da0bbce590a86117c2fb91230912016404e829d0cc2184c30581771105137604d86e725ea13722ccc599004917de29e845f0bee19ec33c852f1756187c0e18c67110517ee22f862511821a3446645f38b461b0497285fb0d4a17cc3f146a58a0a34a435286e71a5e1b0452492608f9700c40bf4463a74a1f2a0b4d1fb02d2009c3c1416988c65034347801f0f4502ae1c280ab18c9015602a82a48097155c02540ab82d202ac42c836b12f102ae97386e702d202ac4138b8f0fe9209e37986e702d20d5c05581cb0d821fd44ad84f924c2303c504839d07ee4a248a48a828feb1b0456f476587ee13220b4c1690bf71bcc42c4463850250341c992af23f61ec400d81c102fe4f2c505856108c631322f6c08d1ced05a60b480ab0de61b9c5f8836d022a08f41ce80ad0bda2a0c1038f8e82d31b043de80ab03961b9c3608e370de649843b283f7141208248ea40ab97e202ac1b18d2881571bcc42c86f317e217ec36080ab05fe08241ba906481571b045f886e712ce349c3528ad725ca02ac2878be28157026c2fd86cb085e0fcc055839d0f56292460140ab918a0e14360897101562a0c0b48d21040e4f6c2098f928fc71bcc04d86c113724bd44aa44dd8d821bcc69492df186e137454147c58bca1f123dac35b19410f4610b83d08e3b02ec41e459b8e3a166a3d8c0cb16a11e9e9e1835489bb082c26e47a38c4a282c233438f871e15ba318c3f70b6118562318c488a6702140438532870b46b41c2850f0c6218521c2c3851b7519a658a8bde870b0e1433446158d82185497245ff8bfe1b1230ac6c11b822f2433486050d8200542db85bb07fe102c2c185970cba43a43138493221a3a2427a85ff0d8a212463588270c2a487a38ec8dd0e39015602a8bfc8e7f164c3128cd726e119a64ac86690012215a382c4af26151ae63738c028cd3002430286688d631d9456b46698d824b7c930832b256d18e63798ad306d22b22318c0090d82333230cc68d0d0e1c122e4d0e1145d167e2e393b30a6114d62718580870315bc24986608673052419c432d87421862195c0f70cd24b04362431f8f624ca218ccb0d08790c4e36c82a685df1ae459142798cc209de0ef81e5110500265be8009073a0c640a5831e841f165433a411586da256a004c0091ae214d2081c39f0d1e16542cb8102804708fc3398fc302520f12004d1ad004600242db4105986e2f8c06ec421181d00262cb859506da10b433a88530011008e011816902961d0a011c6c1022a02ac08286050136183c01183ef0dce1bcc3778bf11a5249846978bb90d4a) (q (ReplayFast.packedGroup 6 0x316463e8adb12de2e5c0ae925a811704fc1a54003810e4b24001846d08ce02e406184dc8007199436692c9010e1a5c0c9852d260e000c742859100be2cfc8ab808b0c7a175a045c4690922175a001c34d260e454c32b81930a4e14b43068b850d9a4b24043864d0d2e022c7448175024a2b740ad887f250e11a42c98933247a1a4c02f912910a21b6c0ce800302d606e416882208373144c35f416b8d2e1b3411f869282b70864109803481174c1c0c985270c1a1b340458299105e4b92045c34d260e064c29386cd01164654964815b247a05aa0add2c9037229d40be8d4702b506e6499816ba50e11a20adcbb10b661a5c36d912906220882045c34d260e454c32b81930a4e14b43068b850d9a4b24043864d0d2e0ddc976817915ba466c624883510fe18542c9893310a21a4c69c805f162a44a421781e9000613f428986bf0642022c25f870f0e321dcc8e791b90eee05ac0ad83ed1fe63f941378fe082d705ac94a9005201a0acc143416b9ff63fdc1378ff8811706e4045816b1dce15dc76d416b87563d1c0b58f2e8757035c0ad87410eee0eac94a8efc8757137c70d800d0b8a0adc7a441b99d963b5476b8ed30b8a06e2045c4a50fba1f648f6815b1dbe118c76e400392662c540f4842f02820eac0028525000612fc38c87770c724a540454639a10e42d44ec90c28a4b3bfc79c8f3f1d860c2403d8e7a897f000c035434d8c1a231a19dc4391e090ac60028c3284c31a0434787a719b5064e0c985b7032616d436692c90c1a021c34b852500be1b6432e833b0922438c298862b1a721a0c348834d097e0194130920702823f0a130c2990cae08041f782b1232a03140688513074630cc0d580f304c10ac6348868300ca195c8ca842f11222144289837518660ac20c9d2c90d1a164c95981928563188479c909d21023ebc158803915dd188679c908104ba42da292d3cd1a72183428992e489d74124780825d20710cee366852b083a149403792490cba3a9c14c80870c1a123c2da83e300be0cec8ca862086770a6419d831715ba0b5474b84eb188118ae17c83948c4316d402f8299091e183434b856f26da0872306c65d1d4e14142878d388c170e8c43f83948c0f07dc3a645f3939a2964503925b13dd140e349910b01da2d62130c50303761bac8eb88f515ad07c604091da834b06940f88acd040a29ea126c24d04c1177e02f80590549166e60e855f8dd630da267c863032d077613d81dd19c2484a21dc77112bd0b364808b5316e2108459c42a98732164c93f845d05f22dfa045d0450876072c5e485a301164104154860d0c0e09742de9153206d0aa6822843b17921e0438c892d276e3e1a137c5c51d5d022e81f89331792017c822802107c6072c19085a3055209bc045860d1f0e20743e9847f23721e1c47482cd206e0a242e786e1006a34cc5d844c788e64a6223dc4310941118e03f88f887db473c8d884df11424a421d5c4fd1ae90c7e7eb89f0861b1be450442c593e61bb450b424980362b12113d08f1e8e09748644199963e1f32094c4391d99042e34d830c800b06640858d31000a04a42888ad1044e503c7348dff042b4e9443788bf122a229c43c8215075622da11fc6b725c9089e43488b506d623f210acbe71215042e480819906ae08fc162810b03de3a1410a86cf243a09249e34215847e1aec085859103320bac34d91ad1d0a017c10a832506ae361c3c584cf11160d9c7e78061044d0b161ab823f0d761b246e0404b949629442c5804a84ef18dc972425397c230045f98965181a2a0432d8276847f094c094850f046a08fc1b586e7020908fe12981290a1e2fc411ad389271908863a785b483df0e7410b895a821700145de8511021506660cc850f033214441108005058a07ba110c22109f20662110c005033214440f783ed0b22088411f869708f608d48d68e8515be086438085050b36447420a84630aba33a4951911b161e1f94529877b0fe22a7c18f43ed833213e40cc8511271508d60cc851107da1ba456f41ef83de08d20ccc25303322bc2240cd4f25c911ee9bc937a88c726f4570431f863e1b8a1f6c6390ea50fa634f8920879b32fc01a821912450da6346927b09650d9e61186928687154413e423f90ae08fa18fc55f06ce182a162c8db1b8109de95183f1063d08fe13b814d047d09de09484f90252144413b4293a32a4a1c2b84277a6f6143c1108421189d012e5158a59143628c40258a50847f04a40028511046b290c57a8365185908864fd8a1515b60d945f041ff8b2618820f7c9c506d60da4566414d8d763a148d689a900be4eb2094c25325c9042e00292aa820f16d42db805f0d790146028813f152503962a58afe80b72c542444005800a016c2d58df080af34c4453891512b622fc568839d0756118c43c40058f6213e43f18d710f6216ac34d805b06ae001402b847b073a201c07980ff0216043c4ad80330402039424087d50526041c930921f0be64c22083c543020e0446908866480af00143d887e305d616ac02d85a306ae044402b913b0c7604dc33940578b4605341008d71072e143c02b86e1264e14142d188af26b2498430f931f243e4c246d9808d10223e9c3e393672546312a02bc50f062e0e5c28286d904422a3c246867b00ae04a41e2823e822316ac3f1805b06ae168c3d8800505d6) (ReplayFast.packedGroup 6 0x19c78c80cd206e15dc059800e80cf010c34786850d2209cc7278e5100ce00e45778903076a093484284790a06420a036c075206e01b40684075801a421c0218577018e42040478fff00ea003499840ed88f2379441b40c7801a421c2bb806d1f32074c059c07b0eaa0c248b1406d801a421c02182730196032483c90370aee01b40479081079e0ab40ea87550cb2458c28788b2811f0cfc26b80758ab21de43ae81d280db003484380c9206e15dc1398fff03a60fb43aa400d808609cc00680b3206e023c84180751e32112401f870f0e221c540a192190eb6031c810806d106e07440e98f990ae6032c16490790a2e0f3c0b1908101b608ca036c06d1f32023c3299082818f023c84180751e32112438787b30272010c05b80ed02fe48ec0d9406d811e420c05980751e32112438787b3027240dc02180b7031601b4810908501da05fc28b83de80eb02cc81b80c71f3201d40c781b080eb023c84180c71f3204e4021800d106e1c6c0a18075067e0e2c9a48fff0ca2408203ac0cf027202cc1398075050504e60c3808f210604e478c894d0ca63e6209cc187011e420c059903704e6033c06390791f3211e441b87210e4a1d6c3bb872f2116137409c408f816640dc13981731e32033c063805320f23e6403d844304aa0ef40a48fdf00821014047871b0cb2458c84082af0b52422a1dec0b3206e05cc78c8053018e3e6412a844300861a3c34282732112176448d878912da17bc9a58a5512de01e483e4283a0f240dc931908084ab010c05b81870316063c8108fdf149e134c92a4233867e3ffa036c18f00d905ce059903700ce19ec06590790b9e019c0b940b384aa420c05980b9160241e405b8ae71f32033478c80430d0a1a441398e4f1ca24edc3878773046611c423a908507c614b495990210c1e10143fc818d1fbe038c40f9053050641c212ac0b701722b9c7cc847901662c0483c80cd1e3208ce13984051c0106ce28b83df210905ce78c8273276e01c47cc80cb1111003626b84e91ffe05cc13980cf20f22e1c00641738ce63c62036c1731fbd01161de9020808708cc2458f9900da010c8418479019a40dc067907904e6011484584e30e5d011623c81b3210209cc022919d269215cc26b849f21da04620d9c0cd206e033c83c807b100a1c6c0d9404588f209cc28b8045204214ac84289af09ae139a022c479019a40dc02280d90361010e03680cd206e033c83c848b1f3201ec11980530886010c2388475210a0f8c9df852d082a145c81084d31fbe22548e28b87245d010e03680cf20f2122c7cc8273083a414c02187250eee0954250441d80da122c7cc823304e6393c728841d09cf033481b8273188215cc24f84e38fb648640d9441d8886014c27384e30d2616cc42584f1176501b62458f991e3201b413993b7230a1c62036c0b3017208cc245867b206e2c0483c8f191f3209cc03684710466122c7cc8475210a11e484193b3083a02cc05c867b206e2c0483c8de31c9e394427386930c3a4884845467b9f323c6413985d30eb21f7433d90830af2127c3b4847108ea40849e090848cf711e48c1448b84e6031c0658f1920f2122c9e290888ce7135c274865b8dfa3ffa32cc3cf115a2012329c0c71e3209cc01f806b091748ac2454615908a422a245c0cb091641e2119c233016e02e48438577206e0b2e57380d181a23e62119d08705963e64119903701a3034483c80cd1e3209cc838876d00db48ac036423380f609cc1198e7b23b6174c78c80cf20f2095632c9088846708cc78c80cf04a908ce13980b90ba61f743ff849f094a11c423a8479210a420c80c85170465174e13986148597032c83c82cb0b9f48ac245c76d20e10b2e0659079091641c43b682cb23f2173a165c0c71e3209cc16545cf84e6032c83c86532116129432680c71e3245ec2de87748917031c78c82730002032c12acb8720f101b612a806c80031f743ec922b22c600040354405851a41c21e6c18f12724e52139c4372111076e09f8ffe836747d40d8c1491fbd05ce0c3818b2042038490a4139920e4202081c5cf048103f608185b681cb12f49298034813f1a1c04f87610b6e16d420280e524223aa4332872708de196421b934a81cb1b4c07287c10545039636686870cfe1b2c23780a32402124421b865d0ba625ec39d40a3816204e48ab8453000a1ca204fc6970742028c04f8d690362038454d90e5065a03948e080c30c21027e2a583a10d2e41ac051854b0742076c04f91a71c9638ac20080fd036622a4109815b02e205cc2488e7d0cba43c207ed1a70802152c71580fd079905ce139848b02e5195e10b8d0f03fa01742dd464382f6304231ec5af0c771f1c3554639a58a4fa2023cbd115822f4c023895285db0bb45bf4615a4564eda023c0f7008d18066e490c113f23eca296c52b26dd1496346868f01e113362668418868712bc1a1433b80fe2492193c43706750c8e9f38323064d137687585a888db193c25044638a2e159a1d5ca3f075618045098a5c8757290c3008aa0869b47fc8809114850f007c143834d0d9e22c400f803100662c54395434d803e0a1c3679143087a1462143c6cf1d5201dc05c91590c2109be01685e7097108fe2c886b322ae17620f4c23d00ed06e662a8bd4833b452c2f3839716fd064e21c84be82d708645a5412597c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3405980c480f7003c81b80072106421c2bb804503a6075c0c38a951e3210fc000812c808b001c84187592456112478c91f9210e00f606481188023001c2189082801f003c00880072106053c78c84490e1e473c0069291023900460058fdf01ae003a003c00b1fbe001c7cc8011007a063c0c690372042053c78c89f7097e1c3c09d8fff07da0834843400787c611fc02c80f9000e142420d400780b2003423f80a71bd232fc003804520c214fc03d404581f603e421780ed008a05cc418908900b2003423f80a7091e12448438e89211629542eb8cc90c9e034c307863480f7003423f8de900b2029c1f1807b08d103ee02c800d08fe029c6f483e31ca2151468893d281f30164006847f014e37a41f18e5127ca1052076c05901d901ee1d08e4f20d501be1d0906a80cf03640c4874708a9010e0058fdf0083063c01ec03d20f201bc78c89f7080a1fe201ec06f13ee01bc03d82891e32019c0058fdf007a036481080430082252c2388475210a0f8c296908702720b6c81b406f80ce01bc02f80ec80df019c0cd806e81db0034221807680df010c037807b9e3227dc3fc406f8512003416c8116807b002c7ef804100f63c6401e908508ea27dc4a5403d80f63c64033800b1fbe010404489f70326252c3878719239e1ddc037903701f200f48439291001d00f600580890022064c38c877707c615f401e80bf01d903e681b80110936047c843848f1bc501be2bc806e80f7019c1f7800b1fbe014c221814f206e04fc7ff807b210a0f8c07d801101f103ee020801701f611c490240f9810e010c2b98577210e123c05f902101f2125c24d934a81f3002c7ef8041001a02440b08bdb210101ee020807b08ea0f84048883f0e3e1c6c39a91ed0e061ecc07c939505ca114426d84e10b1e394a033d083129a20dc78c87210eb6053c03390368317053c81b40438c9a002c7ef80410316420c23c84310085062e0c5819b801a110c385418b8c9a002c7ef80411e32253484189f7276e252c387871908e211d43bb9085002212942b9811f210e02fc9df80eda042145c076411fa52a0fb40079036822f3c648299079049a0d4a022c81700b211fc0068ba51bd20f8c26b800b1fbe10bc22184ef1e32422420d803b197e01ac003870f23621bf40228fff09d23a22008c4d7010e0034008842f08863c6484493b70e1e46c42158a550dfa12447ff84e9210e04e436f90368023045c78c84f30021045e08b84d70dfa3ffc27490870272047c81b413980163f7c0c7857700dd047e26b86fd001d047608f9086802334f47cc811707c6135c029841508e2002c7ef814f027e40dc7ff91f500221c6a08bc3e309ae002c7ef842f13ee014c40b814f09e610547cc9037027e11c48fa8fff0e3e47b49ca40ed80163f7c0c680d90e1e050c0b140dba5263ffa064c4df03b5031e332873d0b6d02ce0058fdf037a070c81b90210312074a038c4490752131a02acadd022d00f694d936e801700f40a48f190ae602cc4fb80712106134c0058471093e05cc3ee400b80e2420c02a803d0ae600345d2910f1f320f8c9db90850e3211d400540b38a1e00f2038c055007a15cc063844907524a6202ac05501663e6202ac03d030e15cc0a48f1900aa40dc4fb806f90764eda02ac1e1007900fe8e7814322c649c46cb83af06420ddc1e09080802346c48e7842500220472000c7dd0fbe0004915875b276e01c470581d71f320afc829921120f100f60a29037026e3ffc0a48f1900aa10bc37e84df210e422401080ed204201f40b9875923b600fc83c803d1f3215e43b4403f801a1d2c156908b11b2420201ec1491e3204dc7ff80550dfa137c84380c901da408403e842f01b642241f784db09c2144c01f8e4f1ca204e4038870f2362473c938881920a600f40c5908508fe0f8c28e93bf0a5201bc756418b87c24ee46c985bf05d2394c4ce8a2082e73c6491593b700e23e644448139925a096a076d0891e32015421781c301da48ac9db80711f32222412d819b242103b601080d1801a0314249908b067641c2064c149088a0152063c00d08e20df423c8f988167069c0d48e4f1ca21b6a047c30f233501fe1708d1f250501560a48f19007e015409b8fff0a2a27dc37e84df210e01d49a590890c9e422c2498a6d108901d632e8079092623bc874405589ae052478c81370cb500fe01f847100a900fe269908300ea130c0a48f19007e1124388875f07f101d621f81491e3101b63ad80678af2074a02ac4d32106130c006843107ba04240a4837d1e323e6401f844908f243443884045a6fa10ac842833314a9010e46a8090801f04ec7ff400d801a122c7cc400d801a421c02190370aee09cc02a849f0fbe1d6c0e980671fbe010c81b800f016e061c0c5804480ab11e402a908280cf00348438043206e15dc1398041031e03b484180551bca024202ac00f017211c423a90192109010e05c80b70595003e28b806d001e40840218f99031a3f7c0c58145206d010e00680430d22145c00785310a7a1b64871902100da061c064903703123f7c07193db11ca0c3c02a400f80da061c006908700860e2c8409071001e3e6406580c920f240dc43b8577079e1d6c0eb400f808601b40c3838b210241c40079079019e3c642e992b0801f010c036818720e201fc1c590810612003484382bd051a) (q (ReplayFast.packedGroup 6 0x264c924857504fe15842b185dd10fe43a43058d87078d020629e86cd02ea0e6c04086da802f005c2ba8090812b091c00340918a7a005c69691ad00fa032400b91ad08b243a200bc6cd0a7a027404c80d108b6312440785dd0166005c04882f3105a02a4219865c812302cc62485dd048e1c8c2e8865c802f01f400b86cd0a7a02740d286ed10f62914551820515ed005e06f853d0d9a0264068809d1892116c407845900fa02d406d83770a2e11c406580d9000a0bcc4168c130cca1cb487480cf032203b42b980910d3a04dc00b40918ae60c8419a850f0296025407a85eb01f200dc0488fc914d63ef2076c56f227a052c0764017a0663e3c00b8fd481b3032c29e809901a21b3404e8c4908b6203c03e80b501b60ddc28b8471091a48d43158037080e0174029872d012a03d407c80911fa6036476840f9a0363bb406cc44104ba246a048c0d902ce471439080911f1a3e0c75d825d12a103d67ee9035203a3e5c44a815923e903b604a8750819701f404c80b501a2037c29e86cd013a312406d866501962b9206fc07d232a199206dc53d18d1034e1ab86c90561034629e848900fa026405a8e55083d026629e845f082e184c01486250c46190c0bc868d110614bc04c834c819312248c5841e816b05d48c980b38dae020204ec69b22b901f629e83990d9a1b6c92480b500fa009c33e839901be0a8c957809d097502a61a28706810319f488b407d8a7a14cc03e853d0d9a0e64992852e80fb17ec05a8c4880f70bc456e8b1280e30014530406d800a1bac599406b818602e405e8ae505b9011621b8c0880872ae411889ca80832604210896e807f503c5688214807b1bac4ed403596f60d7c6214011872e0bb2007c9c714020d644ef400d9f9642da005c0bb0386149401a4007800e40dc09d8001000e062a000c001210a002c7ef8f19007600344fb8a9726f9003678c800d1ffe135c26f908713ee001c81b857d037a002c7ef803b000242141f0806b0e1e1c648d887b30eee4ee47758451094218a428b92fd211500367ff847100024214003903708ea11cc7cc908300b2208c0cf81872042002c7ef80d7000e40dc0009085001a1ce48f691b703e2058c28d9087037a2b9c249908b056a41c2006c00b1fbe035c0009085000e40dc0409291210e06f40a78f1913ee00ec035803f0e1d001e0058fdf001a001c02185771f32003c841801108e22e940c381d30eb247b401e80da8023001c2bb8001210a020407a80111ffe010401ec03d027e27da01ec001210a0f8491591f900163f7c212803d06f63c62020c0431f32003c84180590106001c2bb854f0002002c7ef800d0eb21f740e981d70946061c0c482c1014a28a481090790536039c961866921fa14ba008c0070aee004402091ed0eb20a12020c00b1fbe035c94880068023002c7ef80d7000e15dc25187dd23da4a42007c00f00863e640038577000242140388010801f10bc020800f21050106000908507c2001c2bb847300e2127c78c87dd007a47e4212400f885e010c7cc80070aee003422181730eb21f7400781d2807b0324003400f830e4a6c5d24007a10e001c007804313ee3aa47cc400f80163f7c843800f1e3200ec035870f0286473c9158001210a02040218f9900823ffc06b811b22c600f40e181c9204242041d784548083421c0218f9900163f7c0078f19007601ac91581c7007b020c068400f801e001c006870a80233aa478c400f800242141f080112106010400787db007a109c04088ff152219342de862f0c2901068418001210a002c7ef857308e601c424f8f190fb61f7c90c875b23ea3e6494f828a807b004400090850f7647e43ee800f0ae611cc24f400f80024214966800e80230004842800b007a3f7a003c001210a002c7ef842f0022143c003803d89ae13a49be80a91ffd00462178001210a0f840058fdf001a110c78c9089007601ac01081730e1e46c42138a5511b242049589070801f118c1ef4007a10600048428473085e422400390210386003c23d87dd0fb647e496682a107be295428b92fc801f0084006864f1786422a003c02100024214239800b1fbe003406c8189000e11b484588d90165001e0c4806d0fbd00060058fdf001e40dc00080411f3100060058fdf001e40dc01e9021031201f4000807b002211c40039083010e003402280c503920c2484040458862059437a882a807b01ec00680870002070c06240018022001c8418431001e40dc2389087008a15dc0e9849f030e1f7400091f9007a3c6203dc011000e420c218800f206e11c40058fdf091e116484380450aee074c24f818703121f6481083ed25863ffa008c00f206e001c841800b1fbe003400880c3091e12448438045211610c42bb81d3030e062454a80a720423c6400d8449155200040bf870f252a145c87d862d0ab50046003908300163f7c03d801109ae13a47ff8431110a02a68899394802301ec007800b1c9e004478c8a9501520e84069857b047641ac29592fa81a7004478c80a9152a061c03d800f00163f7c05f90210476036429f8569039202ce84089e920e10046003908307ba004403d854f001e40dc0058fdf0092111c2248aa90e1e46c40a181190d5a02cc2b980bf204201f406c81890e66058c22a86fb21aa12bc171858d224902ce003908308921c543ad807b010e) (ReplayFast.packedGroup 6 0x2742da93a3014616543468e85265a14bc2b090e8814716d42cb86810d1e1a34742869703c6090c04d8a75179a0d5204ec09d00ca0e142d9805f0a0a01ec34b80410a72143c88e914f19d234e42cf84d903c6087204ec065070a16cc28280410a721b3404e850f223a33a469c8a528123304c04d40758302197a023c4df079901062878065000201ec2888505008e19fc34286810b6e16d4065911d0122052c020865706da0c44208809b0cca06640569195078a060c03a40418a1e011c33f850500ca1a042da809106ae0fbc3428ce909f214441ba8d8700824bac30285ff10921f9c89340418d2e011c33f86810b6e141428780650b6a453c065821d11be024428883750d0a33a46c3835707de080427c8c4f25be010422692608123144428780470122005433f868500ca14146748d87000a1a042db85b5223a0294000807b0d2e19741a0817f01460a242fa919b02aa0d1c87a80d08147143c02380910a0a019433f868519d2361c03d838281231414032851100f613e428780470d0216dc2da911d0196105404d914f0d0a02940008103012200540518657033a094c16383c3039a13ac1eb8620814708748cd8155258604bc38b90f3016e4c340e68ba51be9024627c80470a221afa03acb09263d011e02385b500ca141428780cb082a00b488e914f0b6e028c04880752302042a03ac50f008e16dc051809108a626a403285051a7233a428880a500ea236c05a846f246215ac38986050b8a339205ac6970d260cbc1ba409181460d5c02385b500ca141428780cb082a00b488e914f07de34e42db8ce90a221a5c05886930216005416f80908147011c2da80650a0a143c065911d229e34e42db8ce909f2144405280010d2e028c0588693002a023c0aa80b5043a0ac414480c905e60346288850f002a019428280cb0b6e080469c80a50ae6199450e94090c02181409240c980f604bc2f380c8816b01942da911d0cae0bac3329195025d028e02385b500ca141428780cb082a34e42db8ce909f2144405280010d2e00540518693101a296a023c5050a1e01943438597016a343c02385451a22104410e40478a1e1414032859100f6011c32b8382808f143c34380b5014a034428280650d2e1a3c4e8807b04e21444332940910c6011a068c14b026e1a5c2c8807b01a2186404d40d18a22143c27c8234816b01ec05a85bb043216441c140b58a22143c00a85110b22019402f8385189e01642ca850f0a0a443c27c8597014a000405a81552586090c0688040816b019402f838500b216542878505221e006c2c884f919d21444052807500021a5c0a085810db202d41ba86872786313c130804101a207049e540cba73616da05ac01f0032007410d86751c4216da052c50f00ca1a5c05285b70b761a1c347868100a614144e840a58a1e31c203ac4f900ea029405a806500f64bec34b80c3039202c487489910ca903261a0865c816b13e41498664814b4d245724075920202f405d857080cb00043d28e590a8601ec34b80a50a1a197403a866506e6124c363864b135246b4742885f08a60cc405a8bb1278e0192052c8db00021e942a1807b0d2e032c8d680a517ee1b6c343809f0b7207ac06440a58196139400087a5235a150c03d80db2316037c052923f0192007c207848f24020b3c00b80d9001208f41e281cd166e4d5206cc07b00021e9406591ad0a86037c06480db2316123c052801f01b2480206fc07b019646b406d80010f4a0a749a8866081b7032c00087a500f646b42a18489091e43a2065c0010f4a39642a1807b0d2e032c3698111091243e422b83e30bba203c24785b300be0b3c00b866515ca43a405a9151167e0e8c04d81cd062e37d498640cb80021e9403d869717ee044422b4047808e24a45db400180021a5c2bf8665019644a414c81e30db6464430680b0819719942bf8001225202d614c809f249100fe1e181b903f60112000c51100f607840ef8001001202d41ab800500e21d0c0e683c30a1e053c2be84f90a0a051428c831d0dfe1a443478a4f007e0b1c2dc824b0bf20d7c12940b58afe032c000800903be02d4287814f02a24d541e284391e71032e00080090afe02d40e6836d028a338a05ac6cf013900062be81df03ca078403d857f0a1e053c0a8813b000202d420f82b118921ca41d19248816b1c04000d1ad0d2e0e145618c4f016a078c1588243078a0b1c000834b04620b3205ac2d515860e148d68243019502ce35386ad19a901eea07807b04f202cc894807b8cca02d434b854320d64734332807b05aa02ce38080b480f702d42a1848908be1e9487c93490cca0b4c05a8401081e164c3a486970a8641aca0786cb09ee02cc00a807b05f20e8a06cc0170745034612789848197093416340b58c1a210a059c5810a6a2e02054c9b31949024698f92df0fa24982040d0b72056411484f90ab04463eca03ec9e1140e0eb452c406394aa26da00bc07d0a7a1b3404e80170102087c5d88697249215d40318533189209fc2978bad07121a0c03289a9019100f601e89e280c714f400b808100c61994908848880c7024429e86cd002e01f404e8081043e49242ba914b08b2203c2ee821f10fe182c03190e901331a5c386409180fa005c04086cd0a7a027410f85752296264c048880f1891024603e801701021b3429e809d043e))) (q (ReplayFast.packedGroup 6 0x1561b68005143900ce019805480bb0db4175869b15620d44568805d0d9e0e5c3a1881503ea1d9a02ecab106da0bac568869b000a45448c881d102aa1ca4087805d08c203fc40a848508290156017801d1a620e5c1b68d710e8a3f3c02a8418820b2fc416340fb817246cc30840ed87ee082401a81890cde19c42d792cf0ec902662498fea80db438c0869172806b00d41af836301da01b452f4071896e0262036c06d0a1e0412036c0ed0f7a01c401a836306be03b46168be10bfa01b434d8c0101f6042c08c84ab02221b34970878321ba30ec3f48bf2822303b408c8071006a0d8c1af8c2d07ea17f40ec8aab015e108441487e5189e30ec3f88b0f088e266a085c4f9020b03b497240fb8bfa00d41b1835f18860e7c1ce839712ca2a045c88207268620944048c0d25ca488c925815702ba044c0ec40ed86ae1444477803506be166c27f8511006a0d7c94785110a2610840cb406d86ae01b447782b080db01b428982b080db00d4036836306be0d5c56a8acf15822fa42108ac680e301c4068c00125c901c6000803506be0d5c4778be90a26041437580d1183900d6076807106d600d40028c15163903b62898035000a03b459d4035806a03ec373807081f7144407d403581f600140888511006903ee002810b01f60d5c4778b7309fe10845aa40fb821610bc00283570dd623bc07d410b80e21b9c088807080db042c0ef835b06ca01b20efc2ff0a2202720edc6eb16d5076600281db164a0d9455986ed03b1076e1b1835f03af305c28880d70dd6108a06bcc19044a33cc0eb80d718b507661128cf3267628cc5ae81d9044a33cc1b988ef19ce08c404a41d986be30620ebd2e903b61acc2858cab03b24cf442f89eb19be075c60c41d999e214440ec41db99ce13fc2108cc283b31bd466e40d78a1a035a0ebcaed25d628cc2898c5b07ea075c5ae933d09fe339c1328cc283af28cc2fe82090f6a4ccc3c98ced0f5e4bd42d68ce681af1be466e40cd9f46129c147905e809f052402780cd208a033c8558ea91f663fa472f81d916361c843ad8907216e04fc80588931699011e2bb8046809f01dc0278ea901ae3fa40a781d881af069438590bf07ba01dc0278fe90e6e419401b8ea91f6611e441b84310e3e0b143db83fb027e169c10180d70e0507563cf89cc832b33d451a823116bd05fe9458384803746640bf801b0329074e99b916e83a31cdc0f441c3821a06f684b8c4e8363311c62c8c750686317a0d2c1a50de606c20d9cd550f4506c60d286e71185069e000928c834b069445e86ed1225069628881a4823b05c408e41a5a5f222cc37688f6833f164c2da8843004a000c2ae8ba9079106761cb819d189e0dbc33b8679076d0676379855f183a318c2888c4e8337072c00286c50cd6199c724419999f208c45b14195962e1f2c1c84193940e247c0e78a3a8317008404180850456397c439404380862be20c4c20907ee0c1c3c987950f5e18f20c1c23106b6001a0b9ccd316e632dc52684ab06b61e420b3c99901ee32da03dc07b131505963768c0a82c708c45a04161800a0f0a0acc3a1032905162c287b504121794724414381ee04e6104830b057218ec3ca412f8d8e287202ac05514e501fe1ac807e807300e44a5412d994646b208fc3e50999047617b884e823300141b0408f81c6023a08bc59d14e102ce35080b282230014697410b800a435a011c691004503e636785910d2e32fc06582ef09720bcc13740f58d961b341438cc081db1bb458e40db93da2cec5ec80011a3501d604e851310be01d206cc0f5164d01d606c928d00ea0dd427f80db01f22fe407686ad0d5e2d3a076d27301da13fc7ed8cbf048a03ec1e181170216044451385f10b95045e2c1866d0b6e16d41e5820107de1e6c92b87e10f2a45ac51341118216289c2f883da821712ac987930b07de1e345df85ba81f713fc47540f980ea142c1ba40f58dda2d9a076c4ff166a28340dc8c5d0d5e1f843cd83cb0956097a06dc0db0b7616d410c8595074a2d2c0dd40dba51a01d406d837481bf162c98740db874a13fc0dd80db0b6e1a3c95740db83760e641f783a5040208649578b1705be100c5fc844d01b634d43f740db837602bc88f89570ec625fa068cbd70842301a03accbf048a001c97380c90d921a1434085b70b6a034403a80db255e06ea03ac3c325e20e643258daf00e9034665f80d1078606ec06dc00d01b31f3c67e40d18b26503c3128b5905525042064ccfb16c902d61958bf881470ffc742409d813a00144ed9321138502760028acb164e0d9455a40498416161c171827b24ae32bc57987930f1a01240d687b92446480c30b861b1072063423b82bb241101ee07b8bf880cb22742ea404199b20e12018c54303c50006287804100ca029404e853900021a5c5fb807b0062007c6aa88cf1a1e0e5c0f1914a80f7010429c8065014a0274297856100f643a48d68e8500be07ca04ed2c90145000602086cd00f60cb42088001029a0e0a000c0410a72000403d85810ac243a404e91ad20b2455c34189a8813b0194020832d0d9a104403d8539000216042b08d81059e1a5c37283c3013a19948748851235a040c10089a9096a1acc2e38375039a0ac40ab86210be502962588ce8813b027436088da8147010429c8065000201ec9598580813b019403d80410a72) (q (ReplayFast.packedGroup 6 0x1a3c02092ae80a30544028403d807a2bea028c25110b9010634b81e301824bc405c83990d1e36bc2ca868d189216ac02880410a7a14dc0bd815b054a2e942dd405187321a3c6d7868d002a047448740418d2e078c06092f107321a3c6d78001008214242a6805109c9010634086cf0d2e164434680c10e0e4bc42d581e30172312400085150a8e0de426886650b76022c020811f021a155437981cb04d6301460f411f8dce06f2028c5910b2a1a048a985b3088a054c02840918c9636bc05b83bf012209140e140c18b2243a2051c0a3034e1134060411b957608c44e641018e6e079a078c017111a3122036c06d032503268c58ba480db313c06482311662073c4a140418a121cdc100800109e6159c002866501e20214a0787fd081a0104036812481e30a642798d550a121cdc10982190c4e000434b84b31622056c080812701e248c436d84d1126616d443183790b0606e437381b08233164ca088843121a34e2088c16519a50156100805501be2b3c6058b2b0472258202ac00100a9017e035878480ab4a34376803d82ce05ca017c11707de022c01c80010d2e00bc18f87f707361d8c54d8b7f0e7e0b7c27f80a3007a0d743578e530b1628da017c11700be24b40458039048e00040c385a3005e10f43b191fd279e087414480db09fe191411885551f3e1fe4790402f89fe022c2f8846f006a045c2d980010d2e015468886db022219749439195073600bc0fb89a7025e15bc64a819f18d901562f88035125a022c01c82470002061c29f8567143a45cc0a0815102960c9c5f68047056e15dc02a40479f42011c8014117811600e42dd85b50d0e1a3c2cb81110db20e34431843c807300e402282c4822717042e54039848e000427f80390a7e159c11380450aa900e628c824709fe00040c386971a221b6c93e9287232a0e0c1cd8045021e15bc2c98625033e000c2aa847100723d1a088c6971a221b6c32e839f134e09a410e410f9f6e3e6c12e8ec482173c6c523909081d70e64367882f0002153206fd2650a222fe201ec001007903562108bdd01be2f4a060c00107d102b635682e110aa1e343cc9362814700045fc408b8e7a1f042dd40818dce2e8a020c08b05fe0534045800500ce21243c785910082080492b80a30d2e1aec109836901021b4473686928147019c42487f3281e0a4444d88a31cc6225c70a8557115502062c8804104260204100808b00ce21243c78369014648c47428d5509a60ee40ad40818a921b0404080ad002a164402082130116001403388490f1e080492b884d0ede072c4528369014604d406082bd0dde09d43ce40c1a36a3aa423740a38b221a5c35d800515fa028c34940ad81160bfc0a640a38d220b7c73584d48103142404086f30b2205fc100808b05fe019c424878f000a028c36782f31b0e452c5d884c10182445c0ba80ad06150306045859102fe1bcc051839b00ce21243c78201000a0c2c17f80ad8dce1ac2051c00500ce21243c7820124ae1bc49398001074d0206045800500ce21243c7859102fe080492b87e726d616d41f780810ffa226c88f88988103072c35d812d08de16442da83ef014602049b586f300ce212434b87e7167e12a426286b88117022c004836d0041022e9268083800236ea040c21924fe0e12033c1cb000a1b1437986e70d8237049728001185e084403392df2636066a033c4f50011018e34b85c880bb44748a782fc809306940244057834a030202ac1a5105500ce0d28dd6804316442da8ad9258a0ffc019802108162c4435d86970b22045c192896b000a46b465187291a1243841b3884300aa08747e79197078a199432340558d7600cc8d6800519461ca401083ff08162c446c381171a1203bc1c983ff006600842058b110d761a5c2c88117235a001465187291b0e3424075836721c246443a74033a35a16440c880610066045c56c8445000a01847a080552182124431c405589fa10bc2de800527720f843dd87bf23f24b3490c911100aa0cf484f92b1216d015620480051d1a164434b86bb1b0e01545838c6d0106145c7d9844f062a02346d14055800a0c8406a80eb0236402a019c591022e4b1434b86bb281e032c05185a5064a1e8a004c033001200ee2888196806700249aa80091251008e10b85ba80130db40028009136a0744011806102923f3c8a8808a8047338c0a48009000a26d2004c033004600cc09b800506da00cc004813f0e52017c6b8869b241e3f3c90b89c914ea07e4261850b0276047c17a834708d63d047f49045045640ac01d8066801300cc09f803306da0bac0048137063500261b681ef190635c402a8401015a00cc17580050e521a6c40a83490d6e0f9c1f2834707c6002409386d9072e136402b8317108601740e5902b216e3ecc7f4909f031a4ad202ecc4f058e018c4d3888880af008c0194055806600141b681ef024e01741cb8055004704dc216400986da07bc09382eb0d36001435d8d87102a01741cb88ef00aa10b4004802300ae19d202ac05515b901761b681ef05d6001418d811518de04c4042808300422b449d2808080ab2b449d2818a806700cc02e915103a2015202ec36d0696017435d86b70d02001402a87c1009e018433284288067017435d836d0066042c121834a8217017435d836d033a00141a2806300aa07443e086650ee9) (ReplayFast.packedGroup 6 0x1a5c36b86950d3222bc055803f051e0ce469b403f8daa1b5c19c8d3e807738e41478e668073143c9f94033887200b2017c50125c900b601d8bb280473e8c06680931f51008652c82071a25003665f821703fa083c2db400b80024b94001c5ab0a26000c03c800b10be0e0a001c5ab0cca002c943885f21d219940059195078e00340018842801b199400584ff10be144c0458247232a0f1c000800d008a0b1411385750aa900363b0866500162f2427f885f0a26022c8ca83c7274a00841b98add01fe3f3c006843c80432f2427f8c79176215d409e8b8280370c3451e401382261252006c03f06320112005c00b00b20032005c00d0b261a04364851306e6002c332808b002632fc2c8824300a2008a009c513001a004c2c986650b6619742c88341078a16ac08b4013801a16cc34385930d2e1a3c34080130cba4c54332829b090e0a6492480010a161532009c00d0d0e000434b832d002644b4332801b0b66144c04584ce803716ec2ef8bfc802700342c9868d0db200b4297800d0b22164c3fd400d8b6e261c2d5800d0d9a1a5c896850b002600bc2da8513014a34e488e885f0cba199402f853710860d040be400d8a16004c01785b7042e16d40118001051216ac28980c700721b442a6848308fa210c1e181030a2600cc2db801b0d661ad402a86c7025e10f4006401b8b6e1974081851300021b240318151047e21741a0801b00422104094843c807316ac289802f105e0f0c04f80f4805f16dc10b869703c6015c00a85470a7606ca009c02f0026015a017c5ab0a26217c06383c30b6e199401781ed0071008e000804700ae008c2db82170081008e2c9859100ba01ac734839d042e03f401180c91cc901ae34086c90002011c02b806a80bb011c02b86810d921a1c000805d00d70dc403a405d873a008c03984831cc9015e34b81e300ae016634085930d920dcc00a40578b6e16d410b8015281e046423e8624808f0f446aa80470d9e0e6400a93cd04da164c3d1404787a20004020c5ab00e900ce0008019806a217404e400b802a32fc34b8019006602ec06181c90016159496580b109fe0ac4020809b039a0dd41208007216e011c2c880cb0971011e1a08c4f0b8642e2020c697020e01648f7400b997e00cc06180bb005a006400085670d9a0344417800b043243a434b85910d660c92019c0010066051c2b740338032000401985911d4615b436680708067005400c8cbf01a21ad4364824309d20b441e283548017071c05b8cbf0b6e16ec15285950bbe28a40d4800a805b00044808987235a43a4061806b0701006600c868f130e16da010c10f008a37d449b8a110462042a00cc68f019616d43488001003202140168087017602f4023856d09e62eac27e84148033008402b80010ace310434785b70b6a1a143458015003200cc38580410902181a020c00102aa134c03193930a2900ce347890f01c603a411040198032144c2d2837480331a3c2da868b002a1a5c00c83710a1644b402e40198d1e032c00083751622355428a40158d2e000465f8399002a0064020803300da1a3c17d890f012101b61cc8cbf00020e3c24983d3048500ce34b8001197e0e6400c803280b316441214033997e03e41214019803200b44308033008d015e00080990cb9011e05d80bd0add01060008399002a008402390e9017a0102023c7c90bae124c1c74041802a00040108c4121d2030c5724021800223ea00accbf0d2e005417980210d9e1ff4083868d1a49005665f82410136008465f8015235a13f42db85bb0d1a1a042ca8041011613b443384ff02820ac4627825b00fa0032020c399054e0164276886702bd0056010809b0cca08641cc8cbf00021a5c2d18b7f0d221a1434785b5008200cc1ff808b09da05045f4813b002a0ac4627800700da046c16387310306036a019cb7f0d1e1a140198b2280830e6444f80f90067061458b4021800201042db8021012200cc4d486850d661aec1588375000e026c1cc8daf0bae19040c08047058e222412b8917215210dc62f4047809e222464c40338082008404885b507de16dc1008c49073200042d1828901c2039c0608d550a2a031c332838d072224b416f86851aea1b24069814b02a202b406a802f014600cc7f1903d008e4252019c231045e036c075803300ae3fb2075cffb1f7e3ddc210818f127500ce019805723da298c09040d5925a000402a91c900720c04194812a815b24b40008515189202b443e8055030e472401c83011e0603547cf8a471e41035612e8ec71dce44c476a40ad8002145410085a3005e028c2f881b901b608c406a85bf015a1bb49878ae281cf038497890e881c3008402085b500020f640708d5507ca262428a40e1877e0bcc3fe80cb0b6e0e6436780010d2e056c1c9817101de039c070833702020b4c83e86630545024665f8243197e09042db85b50d9e32fc00086970ffa0bcc35d8d8715fa1e2c077839508a623bc28a40218082032c2da85b7073232fc1ff8091162e090c8ab845300410246020809101a21acc2ec4091808216d41ff80cb07320244701890f05f205c488b4091808216d41ff934d0e92032c6248399197e0004086811d25e20f1c05d871d05f203ac048411d80824d343a480cb189232fc3fe890f023a03ac068411d82f6314a086c5b507fe03060b585b68083)))) (q (q (ReplayFast.packedGroup 6 0x1569a280d500aa041c0858109020a0fdc25685850db217943eb826310124c7c48080cb01e61fc40ae80b30a3e21d42ab82df05ce0c6c1b6807e82174b942a180c682134b942a09260820f038c972407580ea4b9205dcd31017501d603a8bbc8147028c972410380022ef2080c03f157901e603c80f7151903fe376808481d703ac01780f913b903ae4ef80f516d1014602889df01d62dba028c05101f21e72016c431005903f621b802c81f317c401640f58bfa00b2078c49d005903be210802c81d7180c016403b82f200ea074c4650075039e293803a81cb14fc01d40e38a7200ea070c6cd0075037601a822881b700d43f040d7806a1ca2064c01123f901ee03d928c807b1bac01e40c593ae0d644df40c39a822e22049ca01159e309c5c58229186101f637c808480cf082c265809107de1e4c87c81ad011217dc14b405f895a161c98b827c80ab496405a404b8b5e1fbc33793228063081c0824017892e00b2008d2e50cca0e6403e803b0d9e1eac02f80310002036c00b80c3077e07140e081c900220ac41ba804b00aa024c1d988d70c12055202ac50f0191012e1cc807d00be00c400092c708ce099c0b44011802e0efc008401785a60e6403e805f078e1ff40628055073201f401d805f006200045de86cf0f560384025801725bd012e0008bbd0cba189c32080d508d613d42f2804a80ab0e64640920e802f487c06e80170412019c02a80d707d503861cc807d00be00c40008bff23ce05a206ed21f263e498436180c681b74b948c8857f00b502b636781610e51005e00b80ac8043005c01040d7802e075206ac017189d012e00b804a81a7005c1a740cd802e4d62065c0170c3d032600b88ae818f005c98440c1802e05ba05ec017194d02ee00b8880816b005c5c840af802e2fca055c0171501021e00b8c428107005c5e74081802e341a03fc01716f501e600b8b0280e3005c4b24067802e286a02cc017140d015600b8a20805f178c01640298a8601b2012c0d103fd005e36092e50106319400b800501b9005e00b8025005203740e580671092202c0178059015500be05a802f0d124f94012402f81ba00bc01280550a024b9a017c025002e01c4055810900f200bc012801700e202ac03388491016072c8fb83ef1c2249dc10486f3140501e6012801700e202ac2a4806f016901c603388491016072c014802500b308042d883f30a1200b2017c0290396019c424880b0b6200941f9802d0a023894936402581ba1b0493081cb00ce21244058025040218c4014c6f3002e2162012c06710921f9c60a802d004a00a401d4025816a005c05583a100f1005e05a80dd0396005c17f8025005e1b3c1cc82f300fe36ec03880f1257e016203fc0b5126a00be48080810dce00bc05a807f0a7a1b3414486f321ee017203fc0dd00ce21243f38c15005a31cc35180170f1e202c42381cb05c649a4079807f0b0e3844379870907de12a411680de80ff03740338849182a00b43f38c73004a1b0437980df0a0a33fa017c025002e037403388490fe61e843c78847064211c405a803b005e021c03f80bb095e161c2c486e70de6267c0ae8bc524ce148415983bb08a24b343d4407f805e01fc373801701ba019c424878f09e6495c1048a2c81031bcc042407f81ba019c424878f002e00bc92b82090fce3054016803b18524ffa017c02f0de21414939402f81ba019c42487e7182a00b401d8c290101009636080251b8100a661486dc804b1b043de8c15005a037403388490fce02d436092e702ee00ec6149260802f38dc05a80dd002e201c72c8e1c802f03740e580671092202c05a8e37073a04541008e25002e015490780f3005e019c42487e710d600ec8978cb8802f02d471b80dd002e263422e8806802f38dc02a83fd080e02d41ce86cb1b7601c406e807f002e14f422f80291c6203942cc802480ff03741f7806710921f9c01d80af1c6e015405a86c1005e0e7436580711959009636588b9097a4ec4644802514ea44e4340807f06a902ee3518704816b037403388491016072c05a86f30dce2a0c61e8e27141102d606e80671092202c3798dbb25ea1b9c2f040b186420ec45cf40ad903624ba052c3f10059028e2a2805a813f2ddc9ce409ba2c200ea04cc03125c9024e85e90bb0a3640a2048c20b0615022e85990ad07aa411a042d28f0a220212043d257040222a2042ccb3181901560048054804f009c61c406f804e01ba03fc0270e0d01f60138bf680f3009c2e64075804e2afa038c02721b901b6013906a80d7009c8724063804e223a02fc0270dc9017601386da805f141c017405b804e078a02cc6c1226602d492740578a7a00ea02ac6e700aa002c6db405581ba3192028c5e90059011e0138a9a808b1264016403b807608940eb4041846201fa01fc3f5005900ee37680d68063009c0184039804e0e5c367800117ee10441554027a55a009c332402b8dda037a013c02b007600e401686970d2a04cc01386050aa500ae01c80411aae3aa439e802a80771a5c34d8289043e00ec144803e808300e4019403f807200b401f8d8d1d52500a01fc039005a1a5c34a869b0c0a0eac6b78ea9269d00ae01686d50d2e1a646ab84311d42104c124802b00a6016a01dc039007600b43e084391a7e0a3c69b403b8076022436a848d007200b421a82890daa) (q (ReplayFast.packedGroup 6 0x1b459e8003005a42f2007cea90356002400780cf048e03ec03280070026011c03591591c9602fc3ba80150f3a066485486eb1559005607881bb11c1004e00a8023002603c40b18c8c80471e7464d82311685005600b804503321e72007c077009a1c2c39b8ea90356003c091801507420c4c0da4015801201940138023002900d6031806c802b2a1c0788a88801f0b5c0ac8054800b23240188005001600e49358009120200a40078035048e001c0218199002a05240a7803b01ee3f340e7808512562cba00ac00f0056005201cc00f006a00a4015803112020024123800701e24a345fc893d005a348c475400f800a002c37b4005801200e40158901000a00c4077800e807300a4018802b120200f4432807317f201c44958111008203e401c8cce80830214020811080e72194004926b01d64a3401c8072807b00ac01880290012091c003803d24d601d407b89ce80eb21b449e403d800e2404004803d24d601d494680f701de24ea03acab701ee24fa01ec231007a01ea039c07316be24ac662407383b624ac03e407180124a32036c02d2165017e01a805e801f00d4007405f93ea00d44dd835913a9009e0048065002e0114013805f18421e7416190a680d3022c85383cf2085019601a80610139018e05883b1168d000e2a8855700050016002808480c303c43ce405f814a2fe2000c5ab00010176032800080b3353c000405587420172002c035000a0312029c12300a6092427d8b151c95006e014801a80a31434000404f8df2000e0008d05000633dc02780f51479013e000850b0002012c94686a51a0a000c67b8bf9007e013c51e82090286263c0238c930c62204440987c70f2e0c0c33884c4809f0004682800319ee2fe401f804b251a49cc51e8001000633dc612843b01ba33f497a8d00809700041b98008807725040c18994807300d401f8138804f005c0228a9c802703c40228a188013000499d801300121bac01a830c8027002401a80290ed500260008513004e004c004803380663ce2013c0270785004e000933b002500c6477800080270004009803111de07b2018c00109fe00ac00985bd170500ae2898000802700042898026801300241b98000801300040a4915b0002002401383c3063a018439b873d0cca1b2405c813f0d6619240158051009e00d418f801313bd00ae0048027078603f419140298a22000200ac0350029009e1cb800905d900960428c1b13fa2c9c5d38c1c80434a3437586ed183a2c9c0a289fc80034b942828000801b12ac354870880033704013802500424b7c97292610dda00a40008adf0fde2ef43cb802b24b2003403a80cd00f20242015d2e500022ef44af8104804f009401080df010e490401380b51202032c97284ab0d5200045de80290fca4c2c2c28587012d00a6480911f0195009e06f800d1202021425580ab0042490401292e500022ef403a820b01824c6402584c8804b49849728001177a143c01f40218042003401d92e524c200a4063802724b2009490f802b01c2038c039402ba5ca00045de85870052031c48080cb08964a241c387ea804b4b940008bbd073a00340124027807600849308029018e4b940008bbd1202032c1ce800d010e02d4015921f004b01b4012802700aa4c7c587815d034100ae3548001177a00ac039837f01c100ae071855700bd00a69728001177a240406584ab073a00342918029035e0384918921f263e161c0158087016a1aa42ab815d1d3237e41b68904805748c4070925902ba18cc0a98df8804300ac01880cd020a1bb497282c3000218dc5de802124b2016401c921e80b34c5c0ee403980022ef497a80d50bb6018c03f403181660164055802b040e00c405a8069243e00e404492e521f244041f78447018636ca034c0310156016404392f501aa221c97288090f32488c034890500c7143c0044039815601641038031016a09ec14a877d0f5a4c5c70b403184ee00ae082803101a22ef4031802b010202bc05580711202032c9728039040e023405a8083243e4bd406a85850bca1f0a041c27b03a502063768063806204148a68a8d01520234928808705861be40408001177a008406985ed1fe21dfc3368d1c806304149a2839f00c600c40548087229a494404182c301a22ef40108a7f0346487a018c0d124c22ef49a28031011d01a61908909016a02ac06d8069012f035497a921e80630e7c03183211212033437680c7006229fc05a83f7243e0b9c04f408f8dda35c448240638d9e492403a403b806a0412012c0e300d9007e367872901ae02b4002831f0a31005607e80331e81004601680331e75003600692e501c6016a006cdc1002247f400f8157001a2ef400a921f0146009401d8099120202f493080c70eca44ac86d402587321b3c012403b81821bb4081401f9b82004479340159b820044a0e800d01460e6436780c907b223045dd92af072218fc348868505f6023c00f8015036e06fc01d809708ba018c74a409784ce1d5a00acbbb0c7e50744418ae9002a200200fc63f07321b3c14f80a105020b4c02e801f01cd023e6e0801107b24abc05183990d9e023c0508c76811f023c012c7ab25c9007e053801f0ead005695782fb07320e4446080b7012e4eec07482f8801b005405d800d25bd005617f8dc1002a4e84012410380f24942059c10325c9) (ReplayFast.packedGroup 4 0x26c9394021985e00a4953401d803a002c01492aa803b00b4000801d00422ccc37c802901b100862de802900410036042800d0f19007601589770062007448080fe803b00fc01785850036082400e403192ee0b84080400b8016001a002c0e1000900b6464926a804f00a4946802b00ba1bb458289d3165a03d406e401d846e0072004c00900cd0096004809280470024024401f8012050a00ec00910a9006600485a0802b002422640138012475a008c00924ad003e004830480070544001400986ae000e02c8002800f00a4682400581ca0152001c031005600a400280090016000c4648412800700a40018007002100260038013012900160148005002a003c12c4005800a152c0148003000e007c004800b00aa011c10f83c3048e096c18f8032802b0184007c0050006091c00f806b05ae2222003c0090031000e0028029001200ac46489010292053c754800f0016014c001809d002e017a001c8c90052001401589010292053c007800b1d52014c209800900064a345fc8015019e20cc123806d000e06ec0ca809b188a01a40124015919200a4002802b120205240a7800f1d52002c029841300062fe40c380090e6e01dc00e8037048a001c0ca8c4520863ec483189ad14d1000e00b8003078600d2001cea90356026c0b68463078e))) (q (ReplayFast.packedGroup 3 0xfc07a88e3004a01bc53e4009801230da006c01d186e004c004c6eb00a23072001c005004200740018a0112ee232400392f501be006c50189190b0e03dc006887105c600242a189e500b62692001c005004225dc02380150006001c97a801b140627942c382e3001a03cc0118d691349003646480df001e24040064015803a2802002c02b00520012009c8c901be00fc00e89771402258407a801e800b00840038005002e239a002c8c901be00fc00e8977183a2fac97a8c1f002600544ae865d13fa001431380f511a5005646480df01ee03b44fe40139192307c00180df12ee29e41058013002a332c079802312ba) (q (ReplayFast.packedGroup 2 0x37c010800500060824004800725ea0004015803f01ea007c4b1858701ba36cc66589471012015c3d6805b18ae1d42000c02b119200140108047001225dc001800725ea082406f803f01ea00645c98b8d27c60004013400980420034464801d12ee00840018209000a037c2a58047171600443c987af0012) (ReplayFast.packedGroup 0 0x2b0096002c01480010dda013a000c8c912ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38739 : (runProg 6 (evenMask 217) (s38739,get4 s38739 0) p38739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h35 h40 h64 h76 h84 h85 h87 h96 h99 h104 h108 h116 h118 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u39 := (R u40 (R u35 (R u7 Z1984 7) 35) 40)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s38739 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,Z7218,(R u1 Z4 1)⟩,⟨Z864,(R (R Z5122 u84 84) u96 96),Z864,Z864⟩,⟨Z1744,(R Z5615 u96 96),Z1744,Z1744⟩,⟨Z2684,Z6272,Z2684,Z2684⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4308,Z7588,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5245 u96 96),Z1044,Z1044⟩,⟨Z1959,(R Z5716 u127 127),Z1959,Z1959⟩,⟨(R u121 Z2955 121),Z6536,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4696,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1302,Z5415,Z1302,Z1302⟩,⟨(R u108 Z2279 108),(R Z5849 u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3320,Z6784,Z3320,Z3320⟩⟩,⟨⟨Z649,Z5027,Z649,Z649⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5511 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6068,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3531,Z6923,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3799,Z7322,(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R Z5155 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u35 Z1773 35),(R Z5635 u96 96),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R (R Z2767 u85 85) u118 118),Z6340,(R (R Z2767 u85 85) u118 118),(R (R Z2767 u85 85) u118 118)⟩⟩,⟨⟨Z292,Z4404,(R Z7652 u85 85),Z292⟩,⟨(R (R Z1125 u85 85) u118 118),Z5301,(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),(R Z5749 u127 127),(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨(R u57 Z3020 57),(R Z6622 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z4920 u84 84) u127 127),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1341,(R Z5433 u96 96),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5872 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,Z6815,Z3376,Z3376⟩⟩,⟨⟨Z687,Z5054,Z687,Z687⟩,⟨(R u126 Z1546 126),Z5549,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2551 121),Z6118,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,(R Z6969 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,Z7434,(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5180 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u40 Z1837 40),(R (R Z5651 u96 96) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2857,Z6390,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4466 u96 96) u127 127),(R Z7757 u116 116),(R u71 Z329 71)⟩,⟨Z1191,(R Z5340 u96 96),Z1191,Z1191⟩,⟨Z2131,Z5794,Z2131,Z2131⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4963,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1381,Z5457,Z1381,Z1381⟩,⟨(R u126 Z2386 126),(R Z5984 u85 85),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,(R Z6846 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),(R Z5080 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5579,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u35 Z2619 35),Z6176,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3649,Z7054,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4128 u84 84),Z7513,(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R Z5209 u96 96),Z982,Z982⟩,⟨Z1908,(R Z5692 u127 127),Z1908,Z1908⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6454 u85 85),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4616,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5380,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u35 Z2209 35),Z5828,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u64 Z3221 64),Z6755,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4986 u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1401,Z5489,Z1401,Z1401⟩,⟨Z2429,Z6032,Z2429,Z2429⟩,⟨Z3498,Z6887,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z797 76),(R Z5100 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5596 u96 96),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2668,(R Z6226 u116 116),Z2668,Z2668⟩,⟨Z3694,Z7104,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,Z7249,(R u1 Z12 1)⟩,⟨Z879,(R (R (R Z5126 u84 84) u96 96) u127 127),Z879,Z879⟩,⟨Z1752,(R Z5619 u96 96),Z1752,Z1752⟩,⟨Z2689,Z6294,Z2689,Z2689⟩⟩,⟨⟨Z247,Z4340,(R Z7595 u116 116),Z247⟩,⟨Z1076,Z5265,Z1076,Z1076⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5731 u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2959 121),Z6560,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4708 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5420,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5854,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3327,(R Z6794 u85 85),Z3327,Z3327⟩⟩,⟨⟨Z653,Z5036,Z653,Z653⟩,⟨Z1479,(R Z5515 u96 96),Z1479,Z1479⟩,⟨(R u57 Z2515 57),Z6090,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,Z6937,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,Z7354,(R u65 Z28 65)⟩,⟨Z917,(R Z5159 u84 84),Z917,Z917⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z5639 u96 96),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨Z2826,Z6350,Z2826,Z2826⟩⟩,⟨⟨Z296,(R Z4418 u127 127),Z7694,Z296⟩,⟨(R u7 Z1132 7),(R Z5309 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5766,Z2083,Z2083⟩,⟨(R u57 Z3030 57),Z6672,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4936 u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,(R Z5437 u96 96),Z1358,Z1358⟩,⟨Z2332,Z5960,Z2332,Z2332⟩,⟨Z3384,(R Z6820 u85 85),Z3384,Z3384⟩⟩,⟨⟨Z696,(R Z5065 u84 84),Z696,Z696⟩,⟨Z1555,(R Z5558 u127 127),Z1555,Z1555⟩,⟨(R (R Z2581 u54 54) u58 58),Z6128,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3608,Z6982,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R Z7459 u116 116),(R u1 Z44 1)⟩,⟨(R Z969 u87 87),(R Z5184 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1877,(R Z5662 u127 127),Z1877,Z1877⟩,⟨(R (R Z2876 u87 87) u127 127),Z6400,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4484,(R Z7794 u116 116),(R u71 Z362 71)⟩,⟨Z1200,(R Z5344 u96 96),Z1200,Z1200⟩,⟨(R (R Z2161 u46 46) u58 58),Z5800,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6729 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4968,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1387,Z5471,Z1387,Z1387⟩,⟨(R u126 Z2393 126),Z5994,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,(R Z6854 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),(R Z5084 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5583 u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u35 Z2630 35),Z6184,(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3665,Z7068,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z4168 u84 84),Z7540,(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z986,(R Z5222 u96 96),Z986,Z986⟩,⟨Z1920,(R Z5697 u127 127),Z1920,Z1920⟩,⟨(R u57 Z2940 57),(R Z6464 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4632,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),Z5393,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2222 108),Z5832,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6762 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z625 u15 15),Z4992,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1409,Z5494,Z1409,Z1409⟩,⟨Z2449,Z6040,Z2449,Z2449⟩,⟨Z3506,Z6891,Z3506,Z3506⟩⟩,⟨⟨Z811,(R Z5108 u84 84),Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z5600 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,Z6236,Z2672,Z2672⟩,⟨Z3710,(R Z7135 u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R Z7270 u116 116),(R u1 Z16 1)⟩,⟨Z895,(R Z5133 u84 84),Z895,Z895⟩,⟨Z1758,(R Z5625 u96 96),Z1758,Z1758⟩,⟨Z2735,Z6308,Z2735,Z2735⟩⟩,⟨⟨(R Z269 u8 8),(R Z4371 u96 96),(R Z7603 u116 116),(R Z269 u8 8)⟩,⟨Z1088,Z5277,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5736,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z6568,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z483,(R Z4730 u127 127),Z483,Z483⟩,⟨Z1325,Z5424,Z1325,Z1325⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5860,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3352,Z6803,Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5046 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1497 u85 85),(R Z5519 u96 96),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u121 Z2535 121),Z6098,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z6950,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,Z7398,(R u65 Z32 65)⟩,⟨Z926,(R Z5170 u84 84),Z926,Z926⟩,⟨(R u40 (R u35 Z1819 35) 40),(R Z5643 u96 96),(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,⟨Z2836,Z6360,Z2836,Z2836⟩⟩,⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u39 39),(R Z4442 u96 96),(R Z7732 u116 116),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u39 39)⟩,⟨(R u7 Z1141 7),(R Z5314 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z5777,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),(R Z6712 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4951 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1369,(R Z5441 u96 96),Z1369,Z1369⟩,⟨Z2344,Z5968,Z2344,Z2344⟩,⟨Z3390,(R (R Z6827 u85 85) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z702,(R Z5071 u84 84),Z702,Z702⟩,⟨Z1566,Z5562,Z1566,Z1566⟩,⟨(R (R Z2586 u54 54) u58 58),Z6138,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3613,Z6993,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,Z7490,(R u65 Z64 65)⟩,⟨Z974,(R Z5188 u84 84),Z974,Z974⟩,⟨(R Z1894 u39 39),Z5672,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u64 (R u40 Z2886 40) 64),Z6412,(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4524,(R Z7852 u116 116),(R u71 Z368 71)⟩,⟨(R Z1207 u8 8),(R Z5348 u96 96),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u108 Z2173 108),Z5809,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3198 126),Z6734,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4978 u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1391,Z5477,Z1391,Z1391⟩,⟨Z2402,Z6008,Z2402,Z2402⟩,⟨Z3456,(R Z6861 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5088 u84 84),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u64 Z1615 64),(R Z5587 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2657,Z6194,Z2657,Z2657⟩,⟨Z3674,(R Z7080 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R (R Z4188 u84 84) u127 127),(R Z7568 u85 85),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨Z990,(R Z5236 u96 96),Z990,Z990⟩,⟨Z1924,(R Z5701 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R (R Z6488 u85 85) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,Z4656,Z436,Z436⟩,⟨(R u121 Z1271 121),Z5401,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2271 108),(R Z5836 u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6767 u85 85),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z631,(R Z5001 u127 127),Z631,Z631⟩,⟨(R u76 Z1430 76),Z5501,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2453 u127 127),Z6048,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3515,Z6898,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5114 u84 84) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1723,(R Z5605 u96 96),Z1723,Z1723⟩,⟨Z2676,Z6244,Z2676,Z2676⟩,⟨Z3733,Z7149,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,Z7298,(R u65 Z20 65)⟩,⟨Z909,(R Z5141 u84 84),Z909,Z909⟩,⟨Z1762,(R (R Z5631 u96 96) u127 127),Z1762,Z1762⟩,⟨(R (R Z2743 u54 54) u61 61),Z6318,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z286,Z4384,(R Z7633 u85 85),Z286⟩,⟨Z1113,Z5290,Z1113,Z1113⟩,⟨(R u40 Z2042 40),(R Z5742 u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6596 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4908 u84 84) u96 96),Z493,Z493⟩,⟨Z1336,Z5429,Z1336,Z1336⟩,⟨Z2308,(R Z5868 u127 127),Z2308,Z2308⟩,⟨Z3359,Z6808,Z3359,Z3359⟩⟩,⟨⟨Z680,(R Z5050 u127 127),Z680,Z680⟩,⟨(R u126 Z1535 126),(R Z5531 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2544 121),Z6110,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z6961,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7414,(R u1 Z36 1)⟩,⟨(R Z941 u3 3),(R Z5175 u84 84),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u40 (R u35 Z1825 35) 40),(R Z5647 u96 96),(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,⟨(R Z2849 u39 39),Z6370,(R Z2849 u39 39),(R Z2849 u39 39)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4456 u96 96),Z7740,(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5324,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z5785 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z6716,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4955,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1375,Z5452,Z1375,Z1375⟩,⟨(R u126 Z2377 126),Z5976,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z6839,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z736 71),(R Z5076 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1577 u15 15),(R Z5571 u127 127),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R Z2611 u118 118),(R Z6162 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3642,(R Z7014 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7502 u85 85),(R u65 Z68 65)⟩,⟨Z978,(R (R Z5192 u84 84) u127 127),Z978,Z978⟩,⟨Z1899,Z5685,Z1899,Z1899⟩,⟨(R u40 Z2897 40),Z6440,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u1 Z392 1),Z4595,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5357,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u35 Z2200 35),Z5819,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R u126 Z3209 126),Z6748,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z605,(R Z4982 u96 96),Z605,Z605⟩,⟨Z1395,Z5484,Z1395,Z1395⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6024 u116 116),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3471,(R Z6883 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5094 u84 84),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u64 Z1626 64),(R Z5592 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6202,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3689,Z7087,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z194,Z4248,Z7578,Z194⟩,⟨Z1027,(R Z5240 u96 96),Z1027,Z1027⟩,⟨(R u40 Z1937 40),Z5705,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2951 121),Z6524,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4672 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1279 121),Z5409,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5844,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6777 u116 116),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z641,Z5012,Z641,Z641⟩,⟨Z1458,Z5506,Z1458,Z1458⟩,⟨(R u64 (R u40 Z2474 40) 64),(R Z6056 u85 85),(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3522,(R Z6915 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5118 u84 84) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,(R Z5610 u96 96),Z1734,Z1734⟩,⟨Z2680,Z6256,Z2680,Z2680⟩,⟨Z3739,(R Z7190 u85 85),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z7225 u116 116),(R u1 Z5 1)⟩,⟨Z868,(R (R Z5123 u84 84) u96 96),Z868,Z868⟩,⟨Z1746,(R (R Z5616 u96 96) u127 127),Z1746,Z1746⟩,⟨Z2685,Z6284,Z2685,Z2685⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4316,Z7589,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R (R Z5246 u96 96) u127 127),Z1046,Z1046⟩,⟨Z1968,Z5718,Z1968,Z1968⟩,⟨(R u121 Z2956 121),Z6538,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z472,Z4700,Z472,Z472⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5417 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2280 108),Z5850,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3321,Z6790,Z3321,Z3321⟩⟩,⟨⟨Z650,(R Z5028 u127 127),Z650,Z650⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5512 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,Z6070,Z2507,Z2507⟩,⟨Z3534,Z6932,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3800,Z7323,(R u65 Z25 65)⟩,⟨(R Z914 u84 84),(R (R Z5156 u84 84) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u35 Z1779 35),(R Z5636 u96 96),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R (R Z2769 u85 85) u118 118),(R Z6342 u116 116),(R (R Z2769 u85 85) u118 118),(R (R Z2769 u85 85) u118 118)⟩⟩,⟨⟨Z293,Z4408,(R (R Z7665 u85 85) u116 116),Z293⟩,⟨(R (R Z1126 u85 85) u118 118),(R Z5302 u127 127),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),Z5750,(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨(R u57 Z3021 57),Z6628,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4924 u96 96),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1346,(R Z5434 u96 96),Z1346,Z1346⟩,⟨Z2322,Z5954,Z2322,Z2322⟩,⟨Z3378,(R Z6816 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z689,(R Z5056 u127 127),Z689,Z689⟩,⟨(R Z1547 u96 96),(R Z5550 u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2560,Z6120,Z2560,Z2560⟩,⟨Z3593,(R Z6972 u85 85),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,Z7445,(R u1 Z41 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5181 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u108 Z1859 108),(R (R Z5652 u96 96) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6392,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4467 u96 96) u127 127),(R Z7766 u116 116),(R u71 Z331 71)⟩,⟨Z1193,(R Z5341 u96 96),Z1193,Z1193⟩,⟨Z2136,(R Z5795 u127 127),Z2136,Z2136⟩,⟨(R u64 Z3089 64),Z6721,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4964,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1384,Z5461,Z1384,Z1384⟩,⟨(R u126 Z2388 126),Z5988,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,Z6848,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),(R Z5081 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z5580 u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2620,Z6178,Z2620,Z2620⟩,⟨Z3651,Z7055,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4136 u84 84),Z7523,(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,Z5215,Z983,Z983⟩,⟨Z1911,Z5693,Z1911,Z1911⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6456 u85 85),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4620 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5381 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2216 108),Z5829,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3231,Z6756,Z3231,Z3231⟩⟩,⟨⟨(R Z621 u15 15),(R Z4987 u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1403,Z5491,Z1403,Z1403⟩,⟨Z2431,Z6034,Z2431,Z2431⟩,⟨Z3501,Z6888,Z3501,Z3501⟩⟩,⟨⟨Z799,(R (R Z5101 u84 84) u127 127),Z799,Z799⟩,⟨(R u65 Z1692 65),(R (R Z5597 u96 96) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,(R Z6228 u116 116),Z2669,Z2669⟩,⟨Z3696,(R Z7105 u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R Z7255 u116 116),(R u1 Z13 1)⟩,⟨Z882,(R Z5128 u84 84),Z882,Z882⟩,⟨Z1754,(R Z5620 u96 96),Z1754,Z1754⟩,⟨Z2691,Z6296,Z2691,Z2691⟩⟩,⟨⟨Z265,Z4352,Z7596,Z265⟩,⟨Z1077,Z5266,Z1077,Z1077⟩,⟨(R Z1975 u118 118),Z5732,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2960 121),(R Z6562 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4716,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5421,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5855,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3328,Z6795,Z3328,Z3328⟩⟩,⟨⟨Z654,Z5037,Z654,Z654⟩,⟨Z1485,(R Z5516 u96 96),Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z6092,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,(R Z6944 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R Z7360 u116 116),(R u65 Z29 65)⟩,⟨Z919,(R Z5163 u84 84),Z919,Z919⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u39 39),(R Z5640 u96 96),(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R u35 (R Z1790 u3 3) 35) u39 39)⟩,⟨Z2827,Z6352,Z2827,Z2827⟩⟩,⟨⟨Z297,(R Z4420 u127 127),(R Z7695 u116 116),Z297⟩,⟨(R u7 Z1135 7),Z5310,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z5767 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),(R Z6702 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4939 u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1363,(R Z5438 u96 96),Z1363,Z1363⟩,⟨Z2336,Z5962,Z2336,Z2336⟩,⟨Z3385,(R Z6821 u85 85),Z3385,Z3385⟩⟩,⟨⟨Z699,(R Z5066 u84 84),Z699,Z699⟩,⟨Z1557,Z5559,Z1557,Z1557⟩,⟨(R (R Z2582 u54 54) u58 58),Z6130,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3609,Z6983,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7466 u116 116),(R u1 Z45 1)⟩,⟨Z971,(R Z5185 u84 84),Z971,Z971⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z6404 u85 85),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4504,(R Z7796 u116 116),(R u71 Z363 71)⟩,⟨(R Z1203 u8 8),(R Z5345 u96 96),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5801 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6731,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4971,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1388,(R Z5472 u127 127),Z1388,Z1388⟩,⟨(R u126 Z2394 126),Z5996,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3447,Z6855,Z3447,Z3447⟩⟩,⟨⟨Z754,(R Z5085 u84 84),Z754,Z754⟩,⟨Z1611,Z5584,Z1611,Z1611⟩,⟨(R u35 Z2632 35),(R Z6186 u85 85),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3666,Z7069,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z4170 u84 84),Z7543,(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z987,Z5224,Z987,Z987⟩,⟨Z1921,Z5698,Z1921,Z1921⟩,⟨(R u57 Z2941 57),(R Z6472 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4640,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),Z5395,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2234,Z5833,Z2234,Z2234⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6764,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z626,Z4996,Z626,Z626⟩,⟨Z1412,(R Z5498 u127 127),Z1412,Z1412⟩,⟨(R Z2450 u127 127),Z6042,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3508,Z6892,Z3508,Z3508⟩⟩,⟨⟨(R u1 Z814 1),(R Z5110 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5601 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2673,Z6238,Z2673,Z2673⟩,⟨Z3712,Z7137,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R Z7290 u116 116),(R u1 Z17 1)⟩,⟨Z897,(R Z5135 u84 84),Z897,Z897⟩,⟨Z1759,(R Z5628 u96 96),Z1759,Z1759⟩,⟨Z2738,Z6310,Z2738,Z2738⟩⟩,⟨⟨(R Z270 u8 8),(R Z4372 u96 96),Z7604,(R Z270 u8 8)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5278,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5737 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),Z6572,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z485,(R Z4731 u127 127),Z485,Z485⟩,⟨Z1326,Z5425,Z1326,Z1326⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5862 u127 127),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3353,(R Z6804 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5047,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1498 u85 85),(R (R Z5520 u96 96) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2538 121),Z6100,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,Z6951,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7401,(R u65 Z33 65)⟩,⟨Z928,(R (R Z5171 u84 84) u127 127),Z928,Z928⟩,⟨(R u35 Z1821 35),(R Z5644 u96 96),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2840,Z6362,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z318 71),(R Z4443 u96 96),Z7733,(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z5319,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z5778 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z6713,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4952,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1372,(R (R Z5442 u96 96) u127 127),Z1372,Z1372⟩,⟨Z2345,Z5970,Z2345,Z2345⟩,⟨Z3413,Z6829,Z3413,Z3413⟩⟩,⟨⟨Z703,(R (R Z5072 u84 84) u127 127),Z703,Z703⟩,⟨Z1568,Z5563,Z1568,Z1568⟩,⟨Z2596,Z6148,Z2596,Z2596⟩,⟨Z3620,(R Z6999 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,Z7491,(R u65 Z65 65)⟩,⟨Z975,(R (R Z5189 u84 84) u127 127),Z975,Z975⟩,⟨(R Z1895 u39 39),Z5673,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u40 Z2888 40),Z6416,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R Z386 u104 104),Z4536,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1224,(R Z5349 u96 96),Z1224,Z1224⟩,⟨(R u108 Z2177 108),(R Z5810 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3199 126),Z6735,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4979 u96 96),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1392,Z5479,Z1392,Z1392⟩,⟨Z2404,Z6018,Z2404,Z2404⟩,⟨Z3458,Z6871,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R Z5089 u84 84) u96 96),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R u64 Z1616 64),(R Z5588 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6196,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3675,Z7082,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4200,(R Z7569 u85 85),(R u76 Z182 76)⟩,⟨Z992,(R Z5237 u96 96),Z992,Z992⟩,⟨(R u40 Z1925 40),Z5702,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6492 u85 85),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,Z4668,Z440,Z440⟩,⟨(R u121 Z1274 121),(R Z5402 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5837 u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6770,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z632,Z5006,Z632,Z632⟩,⟨(R u76 Z1436 76),(R Z5502 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2454,Z6050,Z2454,Z2454⟩,⟨Z3517,(R Z6899 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5115 u84 84) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1724,(R Z5606 u96 96),Z1724,Z1724⟩,⟨Z2677,(R Z6248 u85 85),Z2677,Z2677⟩,⟨Z3735,(R Z7170 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,Z7307,(R u65 Z21 65)⟩,⟨Z910,(R Z5146 u84 84),Z910,Z910⟩,⟨Z1763,(R Z5632 u96 96),Z1763,Z1763⟩,⟨(R (R Z2744 u54 54) u61 61),Z6320,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z288,Z4388,(R Z7634 u85 85),Z288⟩,⟨Z1114,Z5292,Z1114,Z1114⟩,⟨(R u40 Z2044 40),Z5744,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6600,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z4909 u84 84),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1337,(R Z5430 u127 127),Z1337,Z1337⟩,⟨Z2310,Z5869,Z2310,Z2310⟩,⟨Z3372,Z6809,Z3372,Z3372⟩⟩,⟨⟨Z683,Z5051,Z683,Z683⟩,⟨(R u126 Z1536 126),Z5534,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2547 121),Z6112,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z6962,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,Z7420,(R u1 Z37 1)⟩,⟨(R Z942 u3 3),(R Z5176 u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u35 Z1828 35),(R Z5648 u96 96),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R Z2850 u39 39),Z6372,(R Z2850 u39 39),(R Z2850 u39 39)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4462 u96 96),Z7742,(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z5325,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R Z5788 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z6717,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4957,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1376,(R Z5453 u127 127),Z1376,Z1376⟩,⟨(R u126 Z2380 126),Z5978,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z6840,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),(R Z5077 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1578 u15 15),(R Z5576 u127 127),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6168,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3644,(R Z7034 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R Z7503 u85 85),(R u65 Z69 65)⟩,⟨Z979,(R Z5195 u96 96),Z979,Z979⟩,⟨Z1902,(R Z5686 u127 127),Z1902,Z1902⟩,⟨(R u64 (R u40 Z2898 40) 64),(R Z6444 u116 116),(R u64 (R u40 Z2898 40) 64),(R u64 (R u40 Z2898 40) 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4596,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5361,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u35 Z2204 35),Z5821,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6749,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z606,(R Z4983 u96 96),Z606,Z606⟩,⟨Z1396,Z5486,Z1396,Z1396⟩,⟨(R (R Z2425 u15 15) u39 39),Z6026,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3472,Z6884,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z785 76),(R Z5095 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1659,(R Z5593 u96 96),Z1659,Z1659⟩,⟨(R (R Z2664 u99 99) u116 116),Z6204,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3690,Z7092,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4264 u96 96),Z7582,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z5241 u96 96),Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5706 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z6528 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4676,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5411 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2276 108),Z5845,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3317,Z6779,Z3317,Z3317⟩⟩,⟨⟨Z644,Z5016,Z644,Z644⟩,⟨Z1459,(R Z5508 u127 127),Z1459,Z1459⟩,⟨(R u108 Z2481 108),Z6060,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3524,Z6918,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5119 u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R Z5611 u96 96),Z1735,Z1735⟩,⟨Z2681,Z6260,Z2681,Z2681⟩,⟨Z3741,(R Z7200 u116 116),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R Z7235 u85 85),(R u1 Z6 1)⟩,⟨Z875,(R (R Z5124 u84 84) u96 96),Z875,Z875⟩,⟨Z1750,(R Z5617 u96 96),Z1750,Z1750⟩,⟨Z2686,(R Z6288 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4319 u96 96),Z7591,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,(R Z5257 u127 127),Z1047,Z1047⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5724 u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2957 121),Z6548,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z476,Z4704,Z476,Z476⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5418 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5851 u127 127),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3322,(R Z6791 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z651,Z5034,Z651,Z651⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5513 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6078,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z6933,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,Z7326,(R u65 Z26 65)⟩,⟨Z915,(R Z5157 u84 84),Z915,Z915⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R Z5637 u96 96) u127 127),(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R u35 (R Z1787 u3 3) 35) u39 39)⟩,⟨(R (R Z2770 u85 85) u118 118),(R Z6344 u116 116),(R (R Z2770 u85 85) u118 118),(R (R Z2770 u85 85) u118 118)⟩⟩,⟨⟨Z294,Z4412,Z7688,Z294⟩,⟨(R (R Z1127 u85 85) u118 118),Z5305,(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),(R Z5752 u127 127),(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R u57 Z3022 57),Z6664,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4929,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1347,(R Z5435 u96 96),Z1347,Z1347⟩,⟨Z2323,Z5956,Z2323,Z2323⟩,⟨Z3380,Z6817,Z3380,Z3380⟩⟩,⟨⟨Z692,(R (R Z5060 u84 84) u96 96),Z692,Z692⟩,⟨Z1553,Z5551,Z1553,Z1553⟩,⟨Z2563,(R Z6122 u85 85),Z2563,Z2563⟩,⟨Z3594,(R Z6973 u85 85),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7451 u116 116),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R (R Z5182 u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5656,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R Z2874 u87 87),(R Z6394 u116 116),(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4468 u96 96) u127 127),(R Z7768 u116 116),(R (R u71 Z333 71) u87 87)⟩,⟨Z1195,(R Z5342 u96 96),Z1195,Z1195⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5796,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6722,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4965 u127 127),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1385,Z5462,Z1385,Z1385⟩,⟨(R u126 Z2390 126),Z5990,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z6850,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R Z5082 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z5581,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R u35 Z2623 35),Z6180,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3661,Z7059,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4140 u84 84) u96 96),(R Z7529 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z984,Z5220,Z984,Z984⟩,⟨Z1914,Z5695,Z1914,Z1914⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z6460 u85 85),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4624,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z5386,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2219 108),Z5830,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3237 u61 61),Z6758,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4989 u96 96),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1405,Z5492,Z1405,Z1405⟩,⟨Z2440,Z6036,Z2440,Z2440⟩,⟨Z3503,(R Z6889 u85 85),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5102 u84 84) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1694 65),(R Z5598 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2670,Z6232,Z2670,Z2670⟩,⟨Z3707,(R Z7115 u85 85),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z7262,(R u1 Z14 1)⟩,⟨Z885,(R Z5131 u84 84),Z885,Z885⟩,⟨Z1755,(R Z5623 u96 96),Z1755,Z1755⟩,⟨Z2692,Z6300,Z2692,Z2692⟩⟩,⟨⟨Z267,Z4364,Z7599,Z267⟩,⟨Z1079,(R Z5267 u127 127),Z1079,Z1079⟩,⟨(R (R Z1976 u104 104) u118 118),Z5733,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2961 121),(R Z6564 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4718 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1316,Z5422,Z1316,Z1316⟩,⟨(R u108 Z2285 108),(R Z5856 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3339,Z6796,Z3339,Z3339⟩⟩,⟨⟨Z657,Z5038,Z657,Z657⟩,⟨(R Z1495 u85 85),(R Z5517 u96 96),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2522 57),(R Z6094 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3563,Z6946,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,(R Z7368 u116 116),(R u65 Z30 65)⟩,⟨Z922,(R (R Z5164 u84 84) u127 127),Z922,Z922⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),(R Z5641 u96 96),(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,⟨Z2830,(R Z6354 u85 85),Z2830,Z2830⟩⟩,⟨⟨Z298,(R Z4423 u96 96),Z7697,Z298⟩,⟨(R u7 Z1137 7),(R Z5311 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z5772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R Z6704 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z531,Z4948,Z531,Z531⟩,⟨Z1365,(R Z5439 u96 96),Z1365,Z1365⟩,⟨Z2339,Z5964,Z2339,Z2339⟩,⟨Z3386,(R Z6823 u85 85),Z3386,Z3386⟩⟩,⟨⟨Z700,(R Z5068 u84 84),Z700,Z700⟩,⟨Z1560,Z5560,Z1560,Z1560⟩,⟨(R Z2584 u58 58),Z6134,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3610,(R Z6990 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R Z7477 u116 116),(R u65 Z62 65)⟩,⟨Z972,(R (R Z5186 u84 84) u127 127),Z972,Z972⟩,⟨Z1888,Z5670,Z1888,Z1888⟩,⟨Z2878,Z6408,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),Z4506,(R Z7806 u116 116),(R u71 Z365 71)⟩,⟨(R Z1205 u8 8),(R Z5346 u96 96),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u108 Z2164 108),Z5802,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6732,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z589 76),Z4975,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1389,Z5473,Z1389,Z1389⟩,⟨Z2396,Z5998,Z2396,Z2396⟩,⟨Z3449,Z6857,Z3449,Z3449⟩⟩,⟨⟨Z758,(R Z5086 u84 84),Z758,Z758⟩,⟨Z1612,(R Z5585 u127 127),Z1612,Z1612⟩,⟨Z2635,(R Z6188 u85 85),Z2635,Z2635⟩,⟨Z3670,Z7072,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z4172 u84 84),(R Z7544 u116 116),(R (R Z164 u3 3) u8 8)⟩,⟨Z988,Z5227,Z988,Z988⟩,⟨Z1922,Z5699,Z1922,Z1922⟩,⟨(R u57 Z2945 57),(R Z6484 u85 85),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4644,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5396 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2241 u99 99),(R Z5834 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6765,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z628,Z4997,Z628,Z628⟩,⟨(R u76 Z1423 76),Z5499,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2451 u127 127),Z6044,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3509,Z6893,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z817 1),(R Z5112 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1706 u99 99),(R Z5602 u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2674,Z6240,Z2674,Z2674⟩,⟨Z3713,(R Z7143 u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3784,Z7293,(R (R u1 Z18 1) u3 3)⟩,⟨Z899,(R Z5136 u84 84),Z899,Z899⟩,⟨Z1760,(R Z5629 u96 96),Z1760,Z1760⟩,⟨(R (R Z2740 u54 54) u61 61),Z6312,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z271 u8 8),Z4376,(R Z7630 u116 116),(R Z271 u8 8)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5284 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5739,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6580,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z486,(R Z4732 u127 127),Z486,Z486⟩,⟨Z1328,Z5426,Z1328,Z1328⟩,⟨(R u108 Z2289 108),Z5864,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3355,(R Z6806 u85 85),Z3355,Z3355⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5048,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1499 u85 85),Z5524,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2541 121),Z6104,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,Z6956,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R Z7409 u116 116),(R u65 Z34 65)⟩,⟨(R Z938 u3 3),(R Z5172 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u35 Z1822 35),(R Z5645 u96 96),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R Z2846 u39 39),Z6366,(R Z2846 u39 39),(R Z2846 u39 39)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4448 u96 96),Z7738,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5320,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z5781,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),Z6714,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4953 u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1373,Z5447,Z1373,Z1373⟩,⟨Z2346,Z5972,Z2346,Z2346⟩,⟨Z3415,Z6833,Z3415,Z3415⟩⟩,⟨⟨Z704,(R Z5073 u84 84),Z704,Z704⟩,⟨Z1571,Z5564,Z1571,Z1571⟩,⟨(R (R Z2607 u116 116) u118 118),Z6158,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3633,Z7001,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,Z7498,(R u65 Z66 65)⟩,⟨Z976,(R Z5190 u84 84),Z976,Z976⟩,⟨(R Z1897 u39 39),(R Z5679 u127 127),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u64 (R u40 Z2895 40) 64),Z6420,(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩⟩,⟨⟨Z387,Z4548,Z387,Z387⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5350 u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2187,(R Z5816 u127 127),Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z6745,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4980 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1393,(R Z5480 u127 127),Z1393,Z1393⟩,⟨Z2407,Z6020,Z2407,Z2407⟩,⟨Z3469,(R Z6872 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5091 u84 84),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1623,(R Z5589 u96 96),Z1623,Z1623⟩,⟨(R Z2661 u116 116),Z6198,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3677,Z7085,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4232,(R Z7572 u85 85),(R u76 Z185 76)⟩,⟨Z996,(R Z5238 u96 96),Z996,Z996⟩,⟨(R u40 Z1928 40),Z5703,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2949 121),Z6500,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z458,(R Z4670 u127 127),Z458,Z458⟩,⟨(R u121 Z1276 121),Z5406,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2273 108),Z5838,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6771,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z635,Z5010,Z635,Z635⟩,⟨(R (R Z1442 u84 84) u96 96),Z5504,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6052,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3519,Z6900,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5116 u84 84) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R (R Z5607 u96 96) u127 127),Z1726,Z1726⟩,⟨Z2678,Z6252,Z2678,Z2678⟩,⟨Z3737,Z7175,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R Z7318 u116 116),(R u65 Z22 65)⟩,⟨(R Z911 u84 84),(R (R Z5147 u84 84) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1764,(R Z5633 u96 96),Z1764,Z1764⟩,⟨Z2757,Z6328,Z2757,Z2757⟩⟩,⟨⟨Z289,Z4392,(R Z7643 u85 85),Z289⟩,⟨Z1116,Z5295,Z1116,Z1116⟩,⟨(R u40 Z2047 40),Z5745,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3018,Z6618,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z4914 u84 84),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1338,(R Z5431 u96 96),Z1338,Z1338⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5870 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,Z6810,Z3373,Z3373⟩⟩,⟨⟨Z684,Z5052,Z684,Z684⟩,⟨(R u126 Z1544 126),Z5540,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2548 121),Z6114,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z6965,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R Z7421 u116 116),(R u1 Z38 1)⟩,⟨(R Z943 u3 3),(R (R Z5177 u84 84) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u40 Z1830 40),(R (R Z5649 u96 96) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2852,Z6378,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z326 71),(R Z4463 u96 96),Z7745,(R u71 Z326 71)⟩,⟨Z1182,(R Z5326 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5791,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),Z6718,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4959,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1378,Z5455,Z1378,Z1378⟩,⟨(R u126 Z2382 126),Z5980,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,Z6842,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),(R Z5078 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1579 u15 15),Z5577,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2613,Z6172,Z2613,Z2613⟩,⟨Z3645,Z7039,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4072 u96 96),(R Z7504 u85 85),(R u65 Z70 65)⟩,⟨Z980,Z5206,Z980,Z980⟩,⟨Z1903,Z5688,Z1903,Z1903⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z6448,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4604,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z5371,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u35 Z2206 35),(R Z5822 u127 127),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R u64 Z3219 64),Z6751,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z609,(R Z4984 u96 96),Z609,Z609⟩,⟨Z1398,(R Z5487 u127 127),Z1398,Z1398⟩,⟨(R (R Z2427 u15 15) u39 39),Z6028,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3475,Z6885,Z3475,Z3475⟩⟩,⟨⟨Z788,(R Z5096 u84 84),Z788,Z788⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5594 u96 96),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R Z2665 u99 99),Z6212,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3691,(R Z7093 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4292,(R Z7586 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,(R Z5242 u96 96),Z1038,Z1038⟩,⟨Z1955,(R Z5707 u127 127),Z1955,Z1955⟩,⟨(R u121 Z2953 121),Z6532,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4688,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1282,Z5413,Z1282,Z1282⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5846 u127 127),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3318,Z6780,Z3318,Z3318⟩⟩,⟨⟨Z646,(R Z5020 u127 127),Z646,Z646⟩,⟨Z1461,(R Z5509 u96 96),Z1461,Z1461⟩,⟨(R u108 Z2487 108),Z6062,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3527,Z6919,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5120 u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1739,(R Z5612 u96 96),Z1739,Z1739⟩,⟨Z2682,Z6262,Z2682,Z2682⟩,⟨Z3750,Z7205,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7246 u116 116),(R u1 Z7 1)⟩,⟨Z877,(R (R Z5125 u84 84) u96 96),Z877,Z877⟩,⟨Z1751,(R Z5618 u96 96),Z1751,Z1751⟩,⟨Z2687,Z6292,Z2687,Z2687⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4320 u96 96),Z7594,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,Z5261,Z1049,Z1049⟩,⟨(R (R Z1973 u104 104) u118 118),Z5730,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2958 121),Z6558,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4707 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1312 u58 58),Z5419,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 Z2282 108),(R Z5852 u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3326,Z6793,Z3326,Z3326⟩⟩,⟨⟨Z652,(R Z5035 u127 127),Z652,Z652⟩,⟨Z1476,(R Z5514 u96 96),Z1476,Z1476⟩,⟨(R u57 Z2512 57),Z6080,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z6936,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,Z7329,(R u65 Z27 65)⟩,⟨(R Z916 u84 84),(R Z5158 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),(R Z5638 u96 96),(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,⟨Z2825,Z6348,Z2825,Z2825⟩⟩,⟨⟨Z295,Z4416,Z7689,Z295⟩,⟨(R Z1128 u118 118),Z5308,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u40 (R Z2056 u8 8) 40),Z5759,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R u57 Z3029 57),(R Z6668 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4935,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1349,(R Z5436 u96 96),Z1349,Z1349⟩,⟨Z2330,Z5958,Z2330,Z2330⟩,⟨Z3382,(R Z6818 u85 85),Z3382,Z3382⟩⟩,⟨⟨Z695,(R Z5064 u84 84),Z695,Z695⟩,⟨Z1554,Z5552,Z1554,Z1554⟩,⟨Z2576,(R Z6124 u85 85),Z2576,Z2576⟩,⟨Z3595,(R Z6974 u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,Z7453,(R u1 Z43 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5183 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R (R Z2875 u87 87) u127 127),Z6398,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4472,(R Z7774 u116 116),(R u71 Z361 71)⟩,⟨Z1197,(R Z5343 u96 96),Z1197,Z1197⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5797,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3107 108),Z6728,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4966 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1386,(R Z5463 u127 127),Z1386,Z1386⟩,⟨(R u126 Z2391 126),Z5992,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z6853,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),(R Z5083 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5582,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u35 Z2625 35),Z6182,(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3663,(R Z7066 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,(R Z4150 u84 84),Z7531,Z141⟩,⟨Z985,(R Z5221 u127 127),Z985,Z985⟩,⟨Z1919,Z5696,Z1919,Z1919⟩,⟨(R u57 Z2939 57),(R Z6462 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4630,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5388,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2221 108),(R Z5831 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6761,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z624,(R (R Z4990 u96 96) u127 127),Z624,Z624⟩,⟨Z1407,(R Z5493 u127 127),Z1407,Z1407⟩,⟨(R Z2448 u127 127),Z6038,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3505,Z6890,Z3505,Z3505⟩⟩,⟨⟨(R Z808 u96 96),(R Z5107 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1695 65),(R Z5599 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2671,Z6234,Z2671,Z2671⟩,⟨Z3708,(R Z7126 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R Z7263 u116 116),(R u1 Z15 1)⟩,⟨Z887,(R Z5132 u84 84),Z887,Z887⟩,⟨Z1757,(R (R Z5624 u96 96) u127 127),Z1757,Z1757⟩,⟨Z2719,(R Z6304 u85 85),Z2719,Z2719⟩⟩,⟨⟨(R Z268 u8 8),(R Z4368 u127 127),Z7602,(R Z268 u8 8)⟩,⟨Z1082,(R Z5276 u127 127),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z5734,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6566,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4724,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1322,Z5423,Z1322,Z1322⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5859 u127 127),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3351,Z6797,Z3351,Z3351⟩⟩,⟨⟨Z663,(R Z5041 u127 127),Z663,Z663⟩,⟨Z1496,(R Z5518 u96 96),Z1496,Z1496⟩,⟨(R u57 Z2525 57),(R Z6096 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,Z6949,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R Z7375 u116 116),(R u65 Z31 65)⟩,⟨Z924,(R Z5169 u84 84),Z924,Z924⟩,⟨Z1818,(R (R Z5642 u96 96) u127 127),Z1818,Z1818⟩,⟨Z2832,(R Z6356 u85 85),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z309 7),(R Z4440 u96 96),Z7704,(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5312 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z5773 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z6708,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z545,Z4950,Z545,Z545⟩,⟨Z1368,(R Z5440 u96 96),Z1368,Z1368⟩,⟨Z2342,Z5966,Z2342,Z2342⟩,⟨Z3388,(R Z6826 u85 85),Z3388,Z3388⟩⟩,⟨⟨Z701,(R Z5069 u84 84),Z701,Z701⟩,⟨Z1564,Z5561,Z1564,Z1564⟩,⟨(R (R Z2585 u54 54) u58 58),Z6136,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3611,Z6992,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R Z7486 u116 116),(R u65 Z63 65)⟩,⟨Z973,(R Z5187 u84 84),Z973,Z973⟩,⟨(R Z1893 u39 39),(R Z5671 u127 127),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u40 Z2884 40),Z6410,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u71 Z366 71),Z4508,(R Z7817 u116 116),(R u71 Z366 71)⟩,⟨(R Z1206 u8 8),(R Z5347 u96 96),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2171,(R Z5806 u127 127),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6733,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4977,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1390,Z5474,Z1390,Z1390⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨Z3454,Z6860,Z3454,Z3454⟩⟩,⟨⟨Z774,(R (R Z5087 u84 84) u127 127),Z774,Z774⟩,⟨Z1614,(R Z5586 u127 127),Z1614,Z1614⟩,⟨Z2652,Z6192,Z2652,Z2652⟩,⟨Z3671,Z7073,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R Z4184 u84 84),(R Z7564 u116 116),(R (R Z165 u3 3) u12 12)⟩,⟨Z989,Z5233,Z989,Z989⟩,⟨Z1923,Z5700,Z1923,Z1923⟩,⟨(R u57 Z2946 57),(R (R Z6486 u85 85) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4648 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5399,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2270 108),Z5835,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6766,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z629,Z5000,Z629,Z629⟩,⟨Z1424,Z5500,Z1424,Z1424⟩,⟨(R Z2452 u127 127),Z6046,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3512,Z6895,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z823 1),(R Z5113 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5603 u96 96),Z1712,Z1712⟩,⟨Z2675,Z6242,Z2675,Z2675⟩,⟨Z3715,Z7146,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,Z7294,(R u65 Z19 65)⟩,⟨Z908,(R (R Z5137 u84 84) u127 127),Z908,Z908⟩,⟨Z1761,(R Z5630 u96 96),Z1761,Z1761⟩,⟨(R (R Z2741 u54 54) u61 61),Z6316,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z285,Z4380,Z7631,Z285⟩,⟨(R (R Z1102 u30 30) u54 54),Z5288,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 Z2041 40),Z5741,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6592,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z491,(R Z4905 u84 84),Z491,Z491⟩,⟨Z1331,Z5427,Z1331,Z1331⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨Z3357,Z6807,Z3357,Z3357⟩⟩,⟨⟨Z679,Z5049,Z679,Z679⟩,⟨(R u126 Z1533 126),Z5530,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2542 121),Z6108,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z6957 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3825,Z7413,Z35⟩,⟨(R Z940 u3 3),(R Z5174 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u40 (R u35 Z1824 35) 40),(R (R Z5646 u96 96) u127 127),(R u40 (R u35 Z1824 35) 40),(R u40 (R u35 Z1824 35) 40)⟩,⟨(R Z2848 u39 39),Z6368,(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4452 u96 96),(R Z7739 u116 116),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5322,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),(R Z5782 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3048 121),Z6715,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4954,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1374,Z5451,Z1374,Z1374⟩,⟨Z2347,Z5974,Z2347,Z2347⟩,⟨Z3422,(R Z6837 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5075 u84 84) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u15 15),(R Z5565 u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6160,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3635,(R Z7007 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R Z7499 u116 116),(R u65 Z67 65)⟩,⟨Z977,(R (R Z5191 u84 84) u127 127),Z977,Z977⟩,⟨Z1898,Z5680,Z1898,Z1898⟩,⟨(R u64 Z2896 64),Z6428,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4592,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z5351 u96 96) u127 127),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2189,Z5818,Z2189,Z2189⟩,⟨(R u126 Z3206 126),(R Z6746 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,(R Z4981 u96 96),Z599,Z599⟩,⟨Z1394,Z5481,Z1394,Z1394⟩,⟨Z2413,(R Z6022 u116 116),Z2413,Z2413⟩,⟨Z3470,(R Z6881 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5093 u84 84),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R u64 Z1625 64),(R Z5591 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6200,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3679,Z7086,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4236,(R Z7575 u85 85),(R Z190 u84 84)⟩,⟨Z1025,(R Z5239 u96 96),Z1025,Z1025⟩,⟨Z1931,(R Z5704 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2950 121),Z6512,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z459,(R Z4671 u127 127),Z459,Z459⟩,⟨(R u121 Z1277 121),(R Z5407 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2274 108),(R Z5842 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6773,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z638,(R Z5011 u127 127),Z638,Z638⟩,⟨Z1447,(R Z5505 u127 127),Z1447,Z1447⟩,⟨(R u40 Z2463 40),(R Z6054 u85 85),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3521,Z6904,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5117 u84 84) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R Z5608 u96 96),Z1729,Z1729⟩,⟨Z2679,Z6254,Z2679,Z2679⟩,⟨Z3738,Z7189,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R Z7320 u85 85),(R u65 Z23 65)⟩,⟨(R Z912 u84 84),(R Z5150 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u35 Z1767 35),(R Z5634 u96 96),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨(R Z2766 u118 118),Z6338,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z291,Z4400,(R (R Z7650 u85 85) u116 116),Z291⟩,⟨(R (R Z1124 u85 85) u118 118),(R Z5297 u127 127),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z5748,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R u57 Z3019 57),Z6620,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z4919 u84 84),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1339,(R Z5432 u96 96),Z1339,Z1339⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5871 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,Z6812,Z3375,Z3375⟩⟩,⟨⟨Z686,(R Z5053 u127 127),Z686,Z686⟩,⟨(R u126 Z1545 126),(R Z5541 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2550 121),Z6116,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,Z6968,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R Z7424 u85 85),(R u1 Z39 1)⟩,⟨Z958,(R Z5178 u84 84),Z958,Z958⟩,⟨(R u40 Z1831 40),(R Z5650 u96 96),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2854,Z6380,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z327 71),(R Z4464 u96 96),(R Z7746 u116 116),(R u71 Z327 71)⟩,⟨Z1187,(R Z5339 u127 127),Z1187,Z1187⟩,⟨(R u121 Z2128 121),Z5792,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3069 u127 127),(R Z6719 u85 85),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4961,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1379,Z5456,Z1379,Z1379⟩,⟨(R u126 Z2384 126),(R Z5982 u85 85),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,Z6845,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),(R Z5079 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1591,Z5578,Z1591,Z1591⟩,⟨(R u35 Z2616 35),Z6174,(R u35 Z2616 35),(R u35 Z2616 35)⟩,⟨Z3647,(R Z7051 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4124 u84 84),Z7512,(R u65 Z71 65)⟩,⟨Z981,(R Z5207 u127 127),Z981,Z981⟩,⟨Z1905,Z5691,Z1905,Z1905⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6452 u85 85),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4614,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5372 u127 127),Z1235,Z1235⟩,⟨(R u35 Z2207 35),(R Z5827 u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u64 Z3220 64),(R Z6752 u85 85),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z618,(R Z4985 u96 96),Z618,Z618⟩,⟨Z1399,Z5488,Z1399,Z1399⟩,⟨Z2428,Z6030,Z2428,Z2428⟩,⟨Z3489,Z6886,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z791 76),(R Z5097 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1666 1),(R Z5595 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,Z6224,Z2667,Z2667⟩,⟨Z3692,Z7097,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4296,Z7587,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1041,(R Z5243 u96 96),Z1041,Z1041⟩,⟨Z1957,Z5715,Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z6534,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4692 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,(R Z5414 u127 127),Z1288,Z1288⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5848,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3319,Z6783,Z3319,Z3319⟩⟩,⟨⟨Z647,Z5022,Z647,Z647⟩,⟨Z1464,(R Z5510 u96 96),Z1464,Z1464⟩,⟨(R u108 Z2493 108),Z6066,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3530,(R Z6920 u85 85),Z3530,Z3530⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z5121 u84 84) u96 96),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1741,(R Z5613 u96 96),Z1741,Z1741⟩,⟨Z2683,Z6264,Z2683,Z2683⟩,⟨Z3753,Z7217,Z3753,Z3753⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38739 ok38739)
