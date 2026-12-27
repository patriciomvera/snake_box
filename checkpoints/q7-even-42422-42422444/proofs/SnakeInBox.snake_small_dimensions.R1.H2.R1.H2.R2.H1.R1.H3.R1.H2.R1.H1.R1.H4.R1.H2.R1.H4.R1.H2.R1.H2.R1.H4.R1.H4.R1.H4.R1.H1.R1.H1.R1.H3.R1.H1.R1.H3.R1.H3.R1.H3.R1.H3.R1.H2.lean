import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s14151 : Store4 := (node (node (node (node (node (lf 155653) (lf 95119165653132) (lf 1876069) (lf 131953878499386)) (node (lf 1433739) (lf 34638307581975) (lf 8523800631) (lf 9150666053121420951658)) (node (lf 12416376969) (lf 4362469408) (lf 3162407) (lf 7453376399873705295892)) (node (lf 8338730055520019054755) (lf 7449862223) (lf 1116998268757737500) (lf 7453376408669798318116))) (node (node (lf 4630585349) (lf 16040452263) (lf 2040009) (lf 9371972915721065496640)) (node (lf 3288604689) (lf 1515703) (lf 69826907979838) (lf 891813890416492552)) (node (lf 32437673631771) (lf 15235326147) (lf 3260743) (lf 972878684648833046)) (node (lf 125905692565637) (lf 14027399313) (lf 94564845781036) (lf 7674755353052736733222))) (node (node (lf 1630343) (lf 132504104607917) (lf 132507192090799) (lf 16107044948)) (node (lf 14161191059) (lf 104466155454618) (lf 3211529) (lf 7453178237092054122508)) (node (lf 4228128799) (lf 113812943986883) (lf 1116987274916986924) (lf 855785094605422618)) (node (lf 1351817) (lf 16577667271) (lf 837769591886659638) (lf 909831590682116158))) (node (node (lf 1155085) (lf 12282388643) (lf 974899) (lf 17046683750)) (node (lf 1252017190627065862) (lf 140200686117039) (lf 3227927) (lf 7453340366678639755276)) (node (lf 14966579351) (lf 15772278987) (lf 1138772) (lf 7453340377673756033056)) (node (lf 129205167022243) (lf 50033349713947) (lf 9371972910223507357750) (lf 7674728344649111994430)))) (node (node (node (lf 548883) (lf 4228259887) (lf 15369789637) (lf 9371972912422530613306)) (node (lf 1433759) (lf 100617327796375) (lf 2089207) (lf 7453151213295266594824)) (node (lf 14563942549) (lf 106115288670369) (lf 3309863) (lf 7010456384819777716246)) (node (lf 55528894275589) (lf 13893198023) (lf 16107044892) (lf 8781587017975575740452))) (node (node (lf 4630814725) (lf 62126769446957) (lf 130857656139978) (lf 9372062987713613070400)) (node (lf 11879456909) (lf 1515701) (lf 140204243271902) (lf 7231979435594699227144)) (node (lf 85232590957989897410068490) (lf 8338874188302428700867) (lf 3318163) (lf 8191210135125922136086)) (node (lf 12282355879) (lf 6107586627) (lf 139649520484396) (lf 909828291207708714))) (node (node (lf 1188989884648439812) (lf 8855301943827497320592) (lf 140203773485231) (lf 1144050653250650196)) (node (lf 14161240211) (lf 35738356244535) (lf 3195149) (lf 7453223273088327909388)) (node (lf 6375596059) (lf 44535120453701) (lf 12214951990) (lf 7453367395972985421850)) (node (lf 1515657) (lf 14966907031) (lf 8412580088802280210486) (lf 1071961177267748926))) (node (node (lf 11611021453) (lf 1482805) (lf 2023651) (lf 139654083887216)) (node (lf 1237139) (lf 140200551866551) (lf 3195163) (lf 7453160227091591118868)) (node (lf 1297054836638056464) (lf 14027415693) (lf 835595) (lf 8191264183819008819232)) (node (lf 8633913990596238000266) (lf 139652943691934) (lf 9150666024534118629430) (lf 7674755366246876266558)))) (node (node (node (lf 1597579) (lf 7449468967) (lf 61029808136231) (lf 9150666026733141884986)) (node (lf 1187857) (lf 9076653869361651925142) (lf 8121139288) (lf 7453205256490795139080)) (node (lf 14563942537) (lf 106115624206496) (lf 3260715) (lf 7453223278585886048278)) (node (lf 12148056227) (lf 16040714439) (lf 136347495743516) (lf 972878685722574886))) (node (node (lf 11074183301) (lf 11216124835161333678096) (lf 1957999) (lf 136352864600136)) (node (lf 14027202705) (lf 2039993) (lf 3162371) (lf 8781505937789120135176)) (node (lf 18143888236557) (lf 13490495683) (lf 3219847) (lf 8781559988681230073878)) (node (lf 1368229) (lf 48384216547348) (lf 9150666019036560490540) (lf 972878686393663536))) (node (node (lf 106507) (lf 3557187619) (lf 1144046262788145326) (lf 1080992560946430042)) (node (lf 46732801187861) (lf 69823216705591) (lf 3162383) (lf 7453250294686092181516)) (node (lf 10805829787) (lf 44535120437257) (lf 12483387450) (lf 7453223284083444187168)) (node (lf 90067113590792198824411146) (lf 1108004269683425430) (lf 1116992771199762486) (lf 972888582535184458))) (node (node (lf 253969) (lf 99517816152213) (lf 1859763) (lf 9150639028225121796196)) (node (lf 12282224791) (lf 9371810785588751548574) (lf 3326235) (lf 7453205263087864905748)) (node (lf 2617548835) (lf 1712269) (lf 16644137080) (lf 7453250307880231714852)) (node (lf 26941055131661) (lf 7181492323) (lf 9150449853951027707962) (lf 8781587032269226901566)))) (node (node (node (lf 7158066364012550996100) (lf 11745452199) (lf 2040037) (lf 1116998268757901376)) (node (lf 5435957261) (lf 12416639157) (lf 2089087) (lf 7453232278088559411208)) (node (lf 972878685320429716) (lf 5570601027) (lf 3244337) (lf 7453250300183650320406)) (node (lf 15369347237) (lf 1513254010252492816) (lf 9150422824656682041388) (lf 8781505954281794551846))) (node (node (lf 319495) (lf 16174686383) (lf 62129856897071) (lf 136347495645268)) (node (lf 1812127763) (lf 34088820293674) (lf 3260675) (lf 7010429357724455305228)) (node (lf 15944663597068) (lf 1630279) (lf 128652189450268) (lf 7453223280784909303834)) (node (lf 11879620745) (lf 14564352151) (lf 109963242962996) (lf 7674755358550294872112))) (node (node (lf 1155211) (lf 12550840499) (lf 132507191877809) (lf 136354743648356)) (node (lf 12147925125) (lf 106115691405471) (lf 3293455) (lf 891813890684928012)) (node (lf 10671579287) (lf 13490512069) (lf 1116998270033264704) (lf 7453250305681208459296)) (node (lf 129204361732267) (lf 66526426865737) (lf 131953610063926) (lf 999917876880851032))) (node (node (lf 1302673) (lf 99517749035156) (lf 8523817079) (lf 9372063007504822370404)) (node (lf 14563860629) (lf 1581121) (lf 3277089) (lf 7453277320681902964756)) (node (lf 11476983971) (lf 5436465227) (lf 1144050654123114616) (lf 1071957877390688292)) (node (lf 97318390292621) (lf 15369789603) (lf 1144016568389894202) (lf 97318390292621))))) (node (node (node (node (lf 286725) (lf 96768634421388) (lf 6778798148) (lf 136351925076026)) (node (lf 1695883) (lf 531458844581576742) (lf 7986798647) (lf 9372063010803357253738)) (node (lf 14564139159) (lf 106115691389105) (lf 3211559) (lf 7674755343157132083220)) (node (lf 1351717) (lf 14027448519) (lf 688156) (lf 8781541981979301953572))) (node (node (lf 1409392645) (lf 16040583343) (lf 136355549839560) (lf 1116998268758048832)) (node (lf 5436219409) (lf 16711622839) (lf 69826371108926) (lf 909828288926007304)) (node (lf 50031738724379) (lf 13624729795) (lf 3342667) (lf 1071957876451164182)) (node (lf 10846928735012479320070) (lf 16174948497) (lf 1116987273641623596) (lf 8781587019075087368230))) (node (node (lf 1188959098322862084) (lf 12953460881) (lf 140203907735759) (lf 16643981396)) (node (lf 10403111059) (lf 104466155389082) (lf 3227913) (lf 7010483400919983849484)) (node (lf 6375612447) (lf 13490512067) (lf 1144008872681259052) (lf 909828290133966874)) (node (lf 12416589961) (lf 14564253847) (lf 8412553067204515938358) (lf 936853188446388286))) (node (node (lf 80999653353768227677749252) (lf 12282388627) (lf 811059) (lf 131957099724906)) (node (lf 1252030385236402182) (lf 140200686117023) (lf 3277079) (lf 8781505939988143390732)) (node (lf 14966841503) (lf 15772246211) (lf 1138778) (lf 7969849211738563002400)) (node (lf 6862972516324592599178) (lf 1826911) (lf 1116992771199909942) (lf 8781532989073698357310)))) (node (node (node (lf 77978150488493595035746308) (lf 3154468903) (lf 15369789605) (lf 1116994970223165498)) (node (lf 1695903) (lf 135802505322647) (lf 17114783927) (lf 7453160220494521352200)) (node (lf 14563844233) (lf 869299194036617376) (lf 3162411) (lf 7453178242589612261398)) (node (lf 10773132750418740527108) (lf 14966972619) (lf 16643981340) (lf 7453250308979743342630))) (node (node (lf 9463472261) (lf 62126769446929) (lf 130857656139946) (lf 13422608456)) (node (lf 14026940557) (lf 1581241) (lf 140204243271870) (lf 7305766411889671651336)) (node (lf 86871821664394) (lf 1613893) (lf 3285391) (lf 8781532967083465801750)) (node (lf 819750800901554310) (lf 1728707) (lf 8855464070661142249516) (lf 7453340383171314171946))) (node (node (lf 1188989885118226438) (lf 1466419) (lf 1144046262788374734) (lf 16643981402)) (node (lf 7748434236364146507923) (lf 69823350956091) (lf 3244301) (lf 828753600296828940)) (node (lf 4228112407) (lf 40136939708425) (lf 1053942377691824182) (lf 7674755346455666966554)) (node (lf 828759099600830600) (lf 1108007568621060294) (lf 9150449851752004452406) (lf 909834889216999492))) (node (node (lf 11610988677) (lf 3557179428) (lf 2023635) (lf 139654620758136)) (node (lf 1302679) (lf 140200551866543) (lf 3244315) (lf 7010456383720266088468)) (node (lf 1297071879269629968) (lf 1663173) (lf 16107266160) (lf 8781559994178788212768)) (node (lf 8633913991695749628042) (lf 1859683) (lf 9372062982216054931510) (lf 7969903271426765963326)))) (node (node (node (lf 1335443) (lf 11879702699) (lf 531485236082262086) (lf 9372062984415078187066)) (node (lf 1140957193) (lf 9076626847213796245654) (lf 991350) (lf 7453223270889304653832)) (node (lf 14564139169) (lf 106115221553312) (lf 3309867) (lf 8781388851895389683734)) (node (lf 15369281699) (lf 16040845519) (lf 1117021358502264860) (lf 1071957877524906022))) (node (node (lf 13221666949) (lf 11879702701) (lf 62129856929895) (lf 139651399532616)) (node (lf 1543675923) (lf 1531963) (lf 3195139) (lf 7674755336560062316552)) (node (lf 15944730714125) (lf 15369543875) (lf 94567328481308) (lf 8781587010278994346006)) (node (lf 11879637129) (lf 46734747664404) (lf 9372062976718496792620) (lf 7453340386469849055280))) (node (node (lf 221195) (lf 3557187603) (lf 1974385) (lf 1117021358502264922)) (node (lf 10182836931262867980292) (lf 96114251527134608856825886) (lf 3211535) (lf 7010555458514021908492)) (node (lf 10805829783) (lf 48933166948361) (lf 1116994970222804999) (lf 8781388857392947822624)) (node (lf 90068884478223274941366282) (lf 1108007568620961942) (lf 1144014369366638646) (lf 999910180299456586))) (node (node (lf 385041) (lf 101167217918116) (lf 1728691) (lf 9371999957110039068772)) (node (lf 10805764245) (lf 9371810785588751483038) (lf 3178785) (lf 7453223277486374420500)) (node (lf 2885984291) (lf 1613965) (lf 1144042957541720170) (lf 7010555471708161441828)) (node (lf 24741897609229) (lf 6913024067) (lf 109963645616186) (lf 24741897609229)))) (node (node (node (lf 872488965) (lf 12819226795) (lf 1876169) (lf 1144019866924777536)) (node (lf 2214731785) (lf 12416639157) (lf 69826438225983) (lf 8781397851398063046664)) (node (lf 972878684649324680) (lf 13356277955) (lf 3211583) (lf 7453277321781414592534)) (node (lf 12148056197) (lf 1513271052884099088) (lf 9150449846254446313516) (lf 7453367402570055188518))) (node (node (lf 581639) (lf 12953460909) (lf 69826572574799) (lf 15301640276)) (node (lf 10134659219) (lf 34088820293658) (lf 3293443) (lf 7453151215494289850380)) (node (lf 1302559) (lf 56629748359235) (lf 136348770959388) (lf 7453232287984164061210)) (node (lf 1450149) (lf 14967054535) (lf 12080283700) (lf 7969903263730184568880))) (node (node (lf 1269899) (lf 12148170915) (lf 132507124760752) (lf 15704342630)) (node (lf 98966046916740) (lf 140200686117051) (lf 3195157) (lf 909828289194442764)) (node (lf 12819095707) (lf 7969930299079227113608) (lf 1144019867797536832) (lf 7453277327278972731424)) (node (lf 102815948431523) (lf 1777865) (lf 136351656640566) (lf 1071975470918910040))) (node (node (lf 1433745) (lf 101167217803412) (lf 8121147495) (lf 1117021358502264934)) (node (lf 10805764233) (lf 35738356162593) (lf 3195173) (lf 909828289731313684)) (node (lf 12013854883) (lf 5436465223) (lf 1116992771199516700) (lf 7453340379872779288612)) (node (lf 97318390243469) (lf 15772442819) (lf 1116994970223067194) (lf 97318390243469))))) (node (node (node (node (lf 548869) (lf 3288719403) (lf 6778798116) (lf 8855464078357723643962)) (node (lf 1433735) (lf 531458844581576726) (lf 17114800375) (lf 9372063014101892137072)) (node (lf 10805747849) (lf 106115691389089) (lf 3227943) (lf 7969903248337021779988)) (node (lf 55528894275619) (lf 14966989007) (lf 136347495596060) (lf 7674755351953225105444))) (node (node (lf 2483134469) (lf 1450033) (lf 60480320979018) (lf 9150639008433912496192)) (node (lf 9731940489) (lf 12953526453) (lf 140204310388927) (lf 972878683709308936)) (node (lf 85231410240267290920763402) (lf 15235342531) (lf 3178833) (lf 7453340372176197894166)) (node (lf 10847144907794593103878) (lf 1080978823360086160) (lf 131952938975276) (lf 7010555475006696325162))) (node (node (lf 9740205138888510980100) (lf 16174817457) (lf 140203907735727) (lf 17046683732)) (node (lf 14161207443) (lf 102816283967642) (lf 3260681) (lf 7453205258689818394636)) (node (lf 2080595991) (lf 927851487757353094) (lf 819754097556504628) (lf 7453340374375221149722)) (node (lf 1515697) (lf 16577667223) (lf 9150422830154240180278) (lf 972881985465417790))) (node (node (lf 9887580933094851559428) (lf 12550824099) (lf 679987) (lf 136355146301546)) (node (lf 10256632915856606773254) (lf 105015911309487) (lf 3293463) (lf 7453367388276404027404)) (node (lf 1318945) (lf 1053955576127045770) (lf 136348770959450) (lf 7453376406470775062560)) (node (lf 8633859947400709554314) (lf 17114587343) (lf 1144014369366786102) (lf 7453376422963449479230)))) (node (node (node (lf 1204357) (lf 4228243499) (lf 15369543845) (lf 8855491099955487916090)) (node (lf 1695919) (lf 7010591510958326464662) (lf 2023607) (lf 8781325793804024987656)) (node (lf 14564139157) (lf 106115624272048) (lf 3195179) (lf 8191048005539336503318)) (node (lf 10773348923200854310916) (lf 16040714443) (lf 17046683676) (lf 7453277330577507614758))) (node (node (lf 10000375941) (lf 11215908654132681342992) (lf 130857655943338) (lf 128656283091016)) (node (lf 11879456905) (lf 16711688377) (lf 140204243140798) (lf 7453340364479616499720)) (node (lf 102265185853578) (lf 55531042021443) (lf 3252619) (lf 8781541974282720559126)) (node (lf 11879637157) (lf 1728659) (lf 9150611975841031946284) (lf 8781505956480817807402))) (node (node (lf 1187977) (lf 3691421747) (lf 1144046262788374702) (lf 1117018059967332442)) (node (lf 1220629) (lf 69823350956087) (lf 3260685) (lf 7453232280287582666764)) (node (lf 6375596055) (lf 44535120453641) (lf 1116992772475125814) (lf 8191264180520473935898)) (node (lf 1400875) (lf 999917878626533526) (lf 109963377180726) (lf 909835988728627270))) (node (node (lf 774698310208405636) (lf 3557179412) (lf 2023603) (lf 1117018059967348836)) (node (lf 1499287) (lf 7084410014100092207262) (lf 3277083) (lf 7453178241490100633620)) (node (lf 12953329809) (lf 1712325) (lf 16644104312) (lf 7453232293481722200100)) (node (lf 1417261) (lf 6913040483) (lf 864793388674187322) (lf 8191264200311683235902)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 531485236082262054) (lf 109964048269376)) (node (lf 2214731789) (lf 9076653869361651826838) (lf 991320) (lf 8781388844198808289288)) (node (lf 828750302433935496) (lf 1597507) (lf 3178801) (lf 7453232285785140805654)) (node (lf 12148121765) (lf 8781650092566125297862) (lf 1117024657037197340) (lf 7453340380972290916390))) (node (node (lf 73735) (lf 106114751783085) (lf 69826572574827) (lf 9372062992111659581512)) (node (lf 1812111379) (lf 34638576050203) (lf 3227907) (lf 8191264170624869285896)) (node (lf 18143888187405) (lf 15369543813) (lf 100064886702108) (lf 7010483408616565243930)) (node (lf 1450151) (lf 48384216432660) (lf 102266661453876) (lf 7969849220534656024624))) (node (node (lf 352267) (lf 3959873587) (lf 7584202800) (lf 15301656676)) (node (lf 10182981046450943836164) (lf 106115691405495) (lf 3244303) (lf 7453277316283856453644)) (node (lf 12819112095) (lf 48933703852041) (lf 1116994971498381370) (lf 7453232291282698944544)) (node (lf 90068884532267570048622602) (lf 1108007568218308758) (lf 12214550582) (lf 999913478834339920))) (node (node (lf 81605370723245044590002182) (lf 101167217918100) (lf 135255098540210) (lf 9150666049822886068324)) (node (lf 10134659209) (lf 9371810785588483047582) (lf 3211553) (lf 7453232284685629177876)) (node (lf 2886000675) (lf 114362766885004) (lf 1117024658312331376) (lf 7453277329477995986980)) (node (lf 26941055082509) (lf 15772459235) (lf 12482936890) (lf 26941055082509)))) (node (node (node (lf 1409359877) (lf 16040452267) (lf 2040049) (lf 136352327729216)) (node (lf 3288473609) (lf 12953526455) (lf 69826908110942) (lf 7453250292487068925960)) (node (lf 972878685320429704) (lf 13624713411) (lf 3350935) (lf 855785094336987158)) (node (lf 15369412773) (lf 14027448521) (lf 109962706092076) (lf 7453376409769309945894))) (node (node (lf 1237127) (lf 11879686289) (lf 69826438324327) (lf 835668)) (node (lf 10403094675) (lf 32438948806682) (lf 3318163) (lf 7453160222693544607756)) (node (lf 2214846491) (lf 56630151028807) (lf 819749699509993516) (lf 7453250302382673575962)) (node (lf 12416491657) (lf 16577716441) (lf 12080431156) (lf 8191264192615101841456))) (node (node (lf 1400971) (lf 12148170899) (lf 974947) (lf 16107044966)) (node (lf 1237015) (lf 106115691372719) (lf 3227925) (lf 972878683977744396)) (node (lf 14966579355) (lf 12175256455500754599946) (lf 688135) (lf 855785095008075808)) (node (lf 129204227498147) (lf 2040025) (lf 8855464076158700388406) (lf 7305793463174249873470))) (node (node (lf 1695889) (lf 1499191) (lf 8121147447) (lf 1117024657037197414)) (node (lf 12416458903) (lf 4362584112) (lf 3227941) (lf 7453340371076686266388)) (node (lf 12013887651) (lf 6376005711) (lf 1116994970222805020) (lf 8781505953182282924068)) (node (lf 96768634470564) (lf 15772442787) (lf 125356808634426) (lf 96768634470564))))) (node (node (node (node (lf 286739) (lf 3288719399) (lf 55531914428452) (lf 9150611983537613340730)) (node (lf 1695879) (lf 105015777091735) (lf 2040055) (lf 7453115184498247565320)) (node (lf 12416458901) (lf 106115691323553) (lf 3260711) (lf 8191264177221939052564)) (node (lf 55528894341157) (lf 16040730831) (lf 835612) (lf 7969903257133114802212))) (node (node (lf 2483200005) (lf 62126769446959) (lf 60480320978986) (lf 9150666030031676768320)) (node (lf 10805715085) (lf 12953526453) (lf 140203773386943) (lf 1071957875511640072)) (node (lf 85232590831888008332066826) (lf 15235375299) (lf 3244369) (lf 7969849206241004863510)) (node (lf 12282290339) (lf 6107603027) (lf 136350985551916) (lf 7453277332776530870314))) (node (node (lf 9740205138888510980100) (lf 132504104607889) (lf 140203773485263) (lf 1117021358502264916)) (node (lf 12013756563) (lf 1564735) (lf 3293449) (lf 7010501415318493364236)) (node (lf 4228112411) (lf 1646665) (lf 864791193341919286) (lf 8191210137324945391642)) (node (lf 1450121) (lf 14967005335) (lf 864791189650931766) (lf 999903583229689918))) (node (node (lf 9887652990688889487364) (lf 12550824083) (lf 64877763379250) (lf 136355548954736)) (node (lf 12282159251) (lf 105015911309471) (lf 3162395) (lf 7453376395475658784780)) (node (lf 10625612834976808796176) (lf 1712331) (lf 1106022) (lf 7674755349754201849888)) (node (lf 8633913991695816810634) (lf 17114587295) (lf 9150639002936354357302) (lf 7674737351848366751806)))) (node (node (node (lf 1335435) (lf 4228243495) (lf 125909249589412) (lf 9150639005135377612858)) (node (lf 7600842271574581133446) (lf 9076653869361651925158) (lf 2039929) (lf 7453178234893030866952)) (node (lf 12416458889) (lf 106115624272032) (lf 3244331) (lf 7453205264187376533526)) (node (lf 11611185315) (lf 14966972615) (lf 1117018059967332380) (lf 909828290939273254))) (node (node (lf 11074117765) (lf 11216124826914795126800) (lf 129207784521898) (lf 131954818023496)) (node (lf 11879587985) (lf 16711688377) (lf 140203706269886) (lf 7674701293364533772296)) (node (lf 18143888236565) (lf 55531042054213) (lf 3187075) (lf 7674755344256643710998)) (node (lf 11208532105) (lf 48933972254741) (lf 1116987273641771052) (lf 909828291610361904))) (node (node (lf 1646729) (lf 3959857203) (lf 1080995317913600174) (lf 136347495743578)) (node (lf 29139004465171) (lf 69823350956079) (lf 3293453) (lf 7010528436916257636364)) (node (lf 6375858207) (lf 48933166964745) (lf 1144014370239397942) (lf 8781559990880253329434)) (node (lf 58827831877675) (lf 1108007568621060246) (lf 12214501430) (lf 936859785516154954))) (node (node (lf 139275) (lf 3557064724) (lf 1859795) (lf 8855491123045232099428)) (node (lf 12282159251) (lf 9371810785588751548590) (lf 3293467) (lf 7010483405318030360596)) (node (lf 105563922088080) (lf 14027366541) (lf 16643981323) (lf 7010528450110397169700)) (node (lf 26941055131685) (lf 7181475939) (lf 8412580091001303466042) (lf 7969930293024530235454)))) (node (node (node (lf 1597603) (lf 16040468655) (lf 1974501) (lf 12885590080)) (node (lf 3288473613) (lf 106115288719541) (lf 136905708208312) (lf 828753600028393480)) (node (lf 972865490509791368) (lf 5033730115) (lf 3211569) (lf 8781397859094644441110)) (node (lf 11611185285) (lf 62127843434569) (lf 1144050653250650140) (lf 7969849215037097885734))) (node (node (lf 188423) (lf 12953460911) (lf 69826572574823) (lf 737364)) (node (lf 5570207763) (lf 32439015923739) (lf 3252619) (lf 8781559980984648679432)) (node (lf 17594132414484) (lf 1026930679425286276) (lf 9328869404) (lf 7453205266386399789082)) (node (lf 12416589989) (lf 14564352199) (lf 9150449850652492824628) (lf 7453367408067613327408))) (node (node (lf 614411) (lf 12282405043) (lf 16175194321) (lf 131956697071716)) (node (lf 12147925139) (lf 106115691405487) (lf 3260687) (lf 855785093665898508)) (node (lf 14966595743) (lf 114912455614661) (lf 12886040640) (lf 8781397864592202580000)) (node (lf 90068884532267569981440010) (lf 1777753) (lf 12214648886) (lf 1071971072872398928))) (node (node (lf 1187979) (lf 828761849185206420) (lf 2023543) (lf 9372026978707803340900)) (node (lf 12416376981) (lf 9371806279240076607646) (lf 3244321) (lf 7453250299084138692628)) (node (lf 11476967587) (lf 1695823) (lf 1144050653250650119) (lf 909828290805055524)) (node (lf 26391299260428) (lf 15369789635) (lf 1116994970223018042) (lf 26391299260428)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 1974473) (lf 9150611986836148224064)) (node (lf 5435957257) (lf 12953526455) (lf 69826908110910) (lf 7453277314084833198088)) (node (lf 972878685320413320) (lf 14161584323) (lf 3162439) (lf 909828289865531414)) (node (lf 125906229502117) (lf 16174948559) (lf 11543412780) (lf 8781541983078813581350))) (node (node (lf 1368199) (lf 16174686381) (lf 140203907735787) (lf 15704342612)) (node (lf 12013707411) (lf 104466155454634) (lf 3178761) (lf 7010456379322219577356)) (node (lf 2214846487) (lf 12027628456416746422278) (lf 94567328956460) (lf 7453277323980437848090)) (node (lf 1515685) (lf 14967054487) (lf 136351522422836) (lf 8781560002974881234992))) (node (node (lf 1663115) (lf 12550856883) (lf 974931) (lf 16643981414)) (node (lf 10256632915856606773254) (lf 140200686117047) (lf 3162391) (lf 1071957875780075532)) (node (lf 12819095703) (lf 13893198019) (lf 688139) (lf 909828290536620064)) (node (lf 129205167038635) (lf 52232909840411) (lf 9150611981338590085174) (lf 7453367415764194721854))) (node (node (lf 1302667) (lf 30239992635415) (lf 8523800679) (lf 1144050653250650214)) (node (lf 14563942551) (lf 4362584096) (lf 3309861) (lf 7453367392674450538516)) (node (lf 15235113123) (lf 7449747535) (lf 12885426204) (lf 7453367401470543560740)) (node (lf 96768634470540) (lf 1053967672365564066) (lf 12483084346) (lf 96768634470540))))))
set_option maxRecDepth 524288 in
private def p14151 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xae02580e5005607243d4402b841201540ba80fb00560404360873703e2074c28685310a2e141a080c1750412040436d875f012e07c409885088a37146c098812f0d75146e36281330de1142602a82b503ae144c29484cf09d20004031450784121422015c50702ea015410482b503ae029401581ed03921434298851704121d7c284c0a105f608b2283c1c90e8513a602a8147056a225409240e58f161cec07d875505f6028415a820901ca1e3a003c05509f213d429585310a2213a400340e580aa06f43b6817303de142c0eb404b8096039426f44e18ef606f43e044df83921f02072c0e50e7e1e343d3871b00a6051c15a80b90072083c0ba8281112d0396104806709be1cf438c814705021ea405c803901ca00e40de888d0ee1137e10484df0e160a040ba80550072208c282852d0a1e074c0f78739037a1d0a26fc17500aa082415a81d70a1e14b428280390412208c0e4852281bf051c01c828101bd0b4e05c81d5806e141a033c1c90f1d012e03381d50f2a1ecc3a287ab0d5a1c9405c8145013a05d40298207007212dc37e82d300961d82169c0a7106a07b416944d58172051425f852f09be1392268c50d0a6213d40b444b7817212660a2809d007221f4425404b8932211c0e9850f0a1a14b429884c309a6145c021804b00ea08bc010833d0fbd126604e8207007201640f681ef0ef600bc03680ab0fd20e6c3f684e10a5a135403a837b0fca0eec07087eb09be0d54297888a8737223c1be84d10a5e13cc292816b04520e6a169c50703a507560ea878d0f161a6439d8715056a051c05c82d30a46142402a820903ae05cc0df876c887700d402142d3828e027401a82b50412037c26f852f097e00d402a883d0a52144c44481d683ab019c02c8039041e075429182810e161c6c345871900a6051c04e82b502ea075c287850d0a5a14c426184d30a2e146c03a8377096e1c3c17d887505a608b4229843b093207b40f787310e221144017807b00d912de04e810710961ba20eac20f10d61a3c39f870b013a052c413406780ce12dc29188450f1a1e2c34c873b0d9a082402a82b5013a006c0f881d50a2614a42678063026204cc3aa8893820e1bd2422c28111261c2a25bc067108a019c029814710d61e343c586990e2a1b3410482b5006a02e40f884b703a921ae0a380530072083c43587a70e360ad40ba80b9112f075c25bc4b70a1d21ae107803900a621ac15a817503ae143c2968505104521ae107814710d61c62033c7950f661d143d586ad0dc2081c0298175013a006c0f881d30a2614a426780668fbf0e5c3ef87e506ae1fa2422c73b0e7e1b0439e8039041e01440f88844912b13b40eb486b8d3a027441344ed90d613b2449c0530072083c140871b0d161c6435e809d056a05d400d81d70a1e14b426180428a471e3c140871e8a3b147429148918a5e139a0a9c153011d1fe602e87f8911f028c1be807489af135c03a44eb807213aa446c1710345147e28f84be911712fc02548898006010a443c20b1045084e02e8213011d0d9602f8364910b012c27bc4f702d5001e0eb80070249220e00d80669103213c28745098a1e14b4270c4e109cb00d407044bd89a201d20d2c4bd03490396284852909ca039243cc03510f1141e283850e90ff213c28c487d897e14bc26f80e090f700d40254879803e010a43bc09b040e209a43ac2fb0461209e01a883d0a5214240d180070006209a41ec035098e139441e44eb8172051402a82b50502049406f883909d521ce294851290e3134c03a486f89ee059a436c84f0995037e05c80de83a301540e8486b8a561442434c5130a52133a424c059015207ec42440ff87aa03fc1e544d989b201d228ac24f04d9142e2858515045921160ba88451045219e0d6828e90cb06ec186486390be0c4a430c25505a20aea42fc0a7106921761d3846690b70e1c047485987260fa242bc0a50055208603c807f10412156127826a90a714bc28548518a5a141227bc4f7109f14b4261484b8072212a426c08b05ed12de25b84e101c920ee286883b045d212e00e8042899314c42644849805e01b2423c055007205d441f884583a6140c421c5310a19210601c883e80570164015806c907f05d40d2483d8086000406f483b8a62145a41bc83700e920e629684e0906f138429684d4906b016441048338a5e137a414c037105120c629584ec905f051406f482d843e0a4a415c52f0a01147e297851e825b016c0964829817201d426a8507896e138407044e389c614ac283482781be010c26f852f097d209627a84db8a62136a0f3c05d03cd12f62848075097a13620f3c21b03cd208e0ba81a2904300b4036481f88fe127a178c47909250bbe178808905dd0136026811c903b03b41494137824604da40dc22505f9206612b82748943120425048178746116a40ac48509550ffe009801507fd204e10d81e285071204166828290230b04162805d02ee086c0f2480f854a09ca28ac52f0a29202640483d0808301041a2480d8a56138a405c25904e520260ab848907d1021e04180870031201e1c9808e900b11a423783ce9007121424b4801870a0e923ffc08902dd0f4e10b8450879b0f4c23583cc86af0e0c020835706360d123fec1570ff70e141f447f9843a079a3fbc0c902551fd612a82c905711fce0bc82190355) (q (ReplayFast.packedGroup 6 0x1acc03884d109b212f443984f303ae019c0b544d186fa0dfc35a86b7094e0aac17a4023806a000c011813d039203dc34580b9005a03840ba820503a912de09e84d086430df435b84a70d6901c613e828707e61a2a013c07105d9008e0e48689025e02d401381bf0d25000e01a817500aa00ac1638023013a000c25b832089ff10ec00d86da89df05d441588530346075c13e82b305d912de0018023013a00d40ba8205096e041c36d81f10036144a25bc003004600d427780fd02260d3c0f886bb096e1af21a7c175040a074c287884f069d13be0ba82050db61bec0f885071102074a001c00300461d7c20681bf0ea113b609284ed03ad000e0118035000600aa267c84f00890d5e18d80408007055404e835710be07b400182f90997029c0b743578996133c01780a702ea081437d83570a0d132e267802f020e044c0538175040a0d3c1abc4bf10a603840e9434f813a141c43d84cb0e0a0d541a7870306ae1c02267c40d0eee103408380fd0de612dc38844cb813a141c21d80210dfd103604e820503de1492072c175040a03940f786f3016a141c00e84bf0982214c26d81d7045b215406940e5813a05d4102852503a603943794071844612a2011c023012e01c43628687012e043c36d4071804610340488035045a132c017807101c307b40364071806a08b40388175040a074c28788390d46041c34480b501c1132e0ba84cf09961a22267c2050d2607bc0e9850f107201c405a86a301c303f4070868a845b0414116834583da215a116c03502ea08140e9850f107201c407d810f0df61c7c05a80e0804700d40ba805500560b1c116802306431b140f88320804705d410283450d0e07c40e9850f10e620e4267802301e61a2c26ec14501720382011c68700ea008c3444345858e0d140de86db03e205d402a8320868b0b1c0ba82ff00aa14041a281f10d91008e0118062845b08b420681050997041c351422d845a10362068690867f081441d81d2804f05d410281ef067e009c0e9440d83921d7a116c035045a1a8c34480a7081a07b40f78693005e01b2206c0b502ea08140e9850f107203f4345814501c1009e0ba850f09de1374439803900aa009a116c40d04590cb60f7832c881b07bc0e4832c87e7130c27184b0845b00ac1168034865b07043bb4027804e002c0c680d507e60cb4201422d82ea01541a282c705fd019e15982f905d900d627f87550142019c34c80350d9a07c4098801b00c610342654035806a1e3a001c20500aa08b41a2851900061036427843a845f04f4097801d008500d628686f501ee1c5401680a1006a07bc3b684d5087621ec010879b0a5e0d1c1a6879d081a0c6c19b4035806a028409e820500aa14b4001802103a61e6c2878843109e145c438887b045e0e5c297c36f0f4114b6050852b817210ec294c4bf10661392292c173003e144e0e9888108751436050813d0a1704bc00e843b098a137c0b44509804a05cc282c06310d2074a0eac1d503a5140602a81ef02e60d12190c2ff06890c7e190831f08e913fe3c780670d32027444980fd0e2a007405a814509fb10ec27dc4bf1066038214ac133052913e60df877089ef12341474295816a0832146c28d08da0a521cdc0a3073513a60a4882882cf00d40b34345840a0d120d2c0390349083610684e889cb04fc27244f5827e21da028c05111050cfe1058846809300d40244045806a0112092c0530249068e01c81a283a701540e9412780a6049a094c0530251018e0288062807700ec19f40e1806e0382071c03701c50d7602b835c80cb014403241d780aa075a25ac52d096913be29684fc89bb14b426e44bd8a5e12f2273c52909fd137e29584f8896714c425944bb8a6213ea005c4bb001512e625c800a896b12d400544b38966002a021c09b006a010a269c035027a027400e812f0085130e01c8886896302e401b882e808f04f402341ab80ba204a01fc03f035507ae02e81ea83c701740f141e580ba07920f4c05d03d101b602c806c8753016c3fb412b80b604aa17dc03f0fe5012e111885a8057012c01587950f660bec3b087450f56137c35682090dfa03dc3e043458a16074a104c0a1027a05d40298207007202d4097801d109612fc29784b109ce14040058209008d0bee07e87c08413049c41f882307e60ea415b848308cd010e437804281cb143c29684c30a0d01d634481330d0d00ae025802b0e7e1e343d38053028e0ad4107817503ae144c29484ef0f5e03f43ad804701ee1be2023c053016a04bc092402b8056012c023873d0f161a740a380750eb20bec07286f701ee1ea20b3c355110905061fd801881cb0274097886f109501d607e87a8808f00ac02580e50282011c347873700ea1bb407b8742808f05d402a8209007a051c15a804703ae143429884f5068a03dc3af81670d450d160a386890de2059e04e82fb02d5050610486990e761d5404e8147056a0bec0b386f501ee1e3a03ac2fb0282027427b884a808f082402a8175056a075c286853109a6143c2968505098612d40a38039016a13a40978691013a007403a883f0016011c1bb831506760d1c1a2876482cf04bc003816681cb0154104802b009603940ba80fd01e61424296850f03ae0ad43a1450989861a8c37d8507813a212a080c1bf0e71039602580fd0f1d00ae01581c90f5d) (ReplayFast.packedGroup 6 0xad4098800680c3000c03080a18d1e070c3a14061812a082c00180a101f6040403081250416034c0dc81c30eed0186030820b02ea04c428d86910ec20ad40eb850f1072037c07a870e81f705d408180fb0d5a0a54275810c81f7082c06980fb09c1040e030820b02ea040c3568075056a075c287883901be03cc3454103821e03ee1058175056a075c287885101f6070c29184c28143025410580a10206040408981258d5a1a4415a8007800e05a2089c1c70005040e050809502ea040c356820d09d602d4086c68b01e61a22050c003012a082c0ba8055007202840868101038e1ab434382b500b2075c2878843107221c406f83770d1600f404781610d6a0df41b886b2821f070c3e0410d81420254105817500aa00e408186ad0d0e0ad40a3805903ae143c421883910e2037c1bb868b007a054a081c095041605d400181030dc20ad40eb850f1072037c07d86bc8207082c0ba885703da074c287883901f6070c3e080df0e3d02ae0a381450e49028604a820b02ea000c05080ab0d5a1a4415a812f03ae1a24287883901be1a2c07b86a28157082c0ba80ab0dc2146c15a81d70a1e20e406f80f50d7904060a3813d0ec1038642b806d0d2200b409786888143000c04480a102dd02ae1198856814308d418486db10ae1a8a029c09300a5025e0b182ec812b1e3c042c1c50005019e12f82c4805f0b64047402382c600ba001c02300061eba025c15f007a012a001c02300061ea2031c31f066d010e00d8131008500be111880680570fd4217400380461d0c0178175040e00ac0f881d30a22137c04b8003027a00d609881688057008c3a180230db6000c0178023005600d4351813d00c6019c05082070e3e057c04a807b01561f3c0b380850fa221ec1a683c30f9902560ba8039012a0dc43e74095805a028407040858142081c0b540678142019c3e8808506de135408187ca810b037409e80a100aa081c01c87cf0a0213541cd887b0fa60d341dd87cc80cf028426a843b10f600841aa87cb06de1f3a031c2090df500d6011806700c600bc00183450069019e011806680c703d438f4035827a081c0ba82d303a5008e01180350f1a1cfc3d386d5010a1d6c09e8095021a1a7c00d80630df203dc080871a821b1b543c6820b0e7e1d6c098809501a606f43ba40d383e61422042c7a70e7e1b540e4869f00c6041c37c4063826602d400d809302ea082c21d84bf0982214c26d81d303ae07cc1164035804600ac0178207006a0284042873d0d8205d40f881d30a1e213c0e48062810b043404286d1003604c409e80a1058e010c21d84bf0982224426d80d30dee03dc38c80b909ea1fd409240d3816a034a042c20702ea043c00d8084821f10340df86c8821b04340e4869c821b05d410381c901421a1c0f88131096e074a042c0a1026207c42824035805e081c01180350e7a1b0439b817503e2025c0e9850f109e043c031c68f00a7006c21d40358046000c36881c90d3a006c04b843b0982132401a871901ee1bdc099806303ea13e201ac01b087612fc41984dc805f1cec01a878a804700ac0e480230f1a1cfc3d3869f010a1d6c01787b9013604f41058175058e014c21d84bf1056214c261884103ae09542418285020302e427e405380420dbc3db402f813604f402c81010e36057c07b86f9003a026c09e8053041608bc21d82f9097e00bc03d84ee820302e427e801f037e1dd2042c73f0f4e03f4083871b0df200740298145010a02e408084fb00910406089836f0f760d4c3db4085860a029c0aa80590f7200be04f820b007210ec25f84ef097a02141964023839200ac011878b0e7a1a7404e802f0dee03dc38c8145017213e4072c4fb10f100be39e82c7016a00740178759025e141c25f84c11122136c069c04701a6093c15c402f8e7a02d407e84990e31008e08080ab09a205d410281c900560b1c01780a100461a3c27986ed01ee1c2c27a827f06de1d24010843b097e214c15d81d680470404055802f09a2008c07280f7081a0dbc1cb840d01420d3c0df877e8207008421d41018392040c080868e82070cfc053850d012201e403d84d1040a07240158023027a1034081810d09a6144c0b5c4bf098a13bc26f82f902d5144e43d8355037e1e1a269c40d037e1e121a7c0210a55040e269813d012201e403d8205069e144c06e810302cf059c1aa82f90a2e21ea289c0a70122081402a81170dd202e4289837d09d1134e03c807b040a134c28382f90a2f13bc25f45138e0e14a4048887b069a0eec380450d80061cda19fc4d102ea00e40e4802b058e00bc050850d0d1e1d2c27986ed005a03dc385813f01c3038419f450d805e134401180e501ee04340df840d01421c443c2878709aa0d5443d4501827a02840ba8039040a074c19f850f0e5e20e405c84e482071c1408186e8869f0824381402f89a20724001868f0e6e103408381130e720d3c01780e08203103408044f382ea081428384bf1056214c0d181d709b3095415d4397837e1c4219fc20500aa074c19f850f1086213c438839710f503960df840d01ca04bc37944d1806a1cea196c37d065a058c3de432d86ee0dfc04782230f7d0296111845080cf000c01a832d014204f40ba820503a6144426f86fb025e05a2011c003014204f401a81750072081402a802b004601ec03c80a50156))) (q (ReplayFast.packedGroup 6 0xc1616482d10ab50b4e2a582d10ae50ade02e8059040206ec0ff40dd8a6a003e23e84928007154406e82d30a6a11f402c805d00060adc29940038a6a0954040805f00ba003c02d82050a7210bc15d83eb007e119c00183e10a6d0c0e02c805d048207fa169c5510ac608d42a4427f84aa093c13f82a70a890ade11d81fe856b03dc14ac0f3061d082e1f7840481bb020403f82ed01ba14d41058546845b0654100420b80b2016c17f8165026203dc099c20b0e8103762a880dd04aa04ca098c05900b604c4116427f8496095412782750a8904ce23e8284826304c437781330d8508b61168734846b095409182ba845f155c1648548845b1bac09a86be826304bc09886b8841b121c1ee849684171b5c098875c841310f440f4205839e0ae20bec17d02fe11d20fdc1710315075e15381d581b209ea0e9c155011d02be0578157011d05de0bb81e283870fbc20341bf84520bf201cc039007506f61c884a882eb0c94020416b842a0bb20b3c05d0436023a0a9c17303e60742089c3890225053e09f883701c505362138147858e073415f4145842a0bda0a0c39307a504f61f68404827708ec1894139832a09ca092c435093d048610d82f482270c8c020410f890e125a086c24d04d5041e238840e8203096416240fb891a0f52072c48d052103860ce827a81bf12340768290816b077c16240ad87ea10a2055c2450625028610d82f2812b0ec422f849081230fe41fb8018810b1114047407581a204e2039c19d04e501c60ef842a80df077c15f40618482116a02ac17703c9011e11d830c8087011c0a28042808f011c384814d0e8d011e0a58147029e1c32021c149028e1ca201cc51f008900d624484aa803b0ff40a04007891612a2001c003000e07143d44007800601c400380350126000c00e81c50db5007600380350136000c00e8043060e0554265401d803a001c01a809b012a01cc001804302ea217c0f681d30a1e214426180f3020e148c3e0401d800e00d4001801d013600e4021c1c50ebd00e60aa8307012205ba00ec007006a027c04d809502ea01bc039803900861d843788767056a02d400e81d70a1e213c42884b5062a012442083470676011c3b24043800e00d404f806f00e602540018043038a1bec05a801d0f8205d401c82b503ae143c4278851096a01244208315068e0cec3e6804787060102021c1750fd20ad40eb850f1072037c39780fd0f9d00d600181c7038a1a8a010c4430951001e00380850f51006e12b8272800f02540018007006a008402186c10036082c0ba843b097e214c03a404380421d0c054821504160c0c0db873910f2010c25f813b09dd010e10a820b00aa00e4292887903da12fc12484bd09de01840b1874c804300840a4813d0276085410581750086011c07d86c50ed2006c21d84bf1056214c261884103ae09f415982f7094e1dac20883c90ec9011e02181c5004204ec10a820b060e011a021c1c50042028409e813b042a082c43c84bf09de0c1c3af4021815602b401082c7044a1b6c3af82fd008502b60558021042a082c1838155008f13bc25f84fe804305d4105802103ae0acc08680ad036e05d4105802103a6039407084c509be1d44023816881cb007c0f986bd0a561b12070c8790876006c36440ad821a0c0c10a820b02aa13bc17681b7097e09f443c83f30e2102ae055820b015a12fc0ba885303a607b40e2875f01a6142c37d40d3815220d2058c03d02be023a056c879038a06ec3bb40ab842a082c18381550a2e21e40e280a190921dda01ac03500e2000a03ac1d303e61ce40db874280e307143a140478d9204c43a84035800e02541058175000601c406e8035028e011c370801b087612fc26088530992075c0908064808f051c080820b02ea011c42f86fd003a02b421d4035800602540038071041605d403a802103ae0ad4370801b0876130426284c909be028437e80f3006a1d82010c20b00aa00e42878843109e2144438843b10f621041bb802100360d1c19e86e506ae1b9a03ac003012a001c03880ab0f8202ac06e8075041605d443c80ad897e20ac42984c31082075c24182b7050902ae105817500aa00e415a81d70a1e210c424884f10a221c443c843b10f621041bb8021068e0cf43bf83570f010286099806480e3082c0ba80a10e4a0ad40eb850f109e21e421d8711003601c2050c20b0156209c14087c10172039403ac1b70ef501c642486bc808f07b40fd85250ef5001e04a8003000e011c050406187020df43a784590e95011e1058175008e01e405680a9015e02c434386910d6604c409e80610d161a8c07b810d0d120acc05a84ec80c304f410a820b02ea015401c80b909da0acc03082ed05e609f4258880d09ae0dfc190406186061a8a023c20b02ea071c030868b0d4603dc08686890566075c2888831008e03f434840618d46082c038868700c21a4409880d3036e1a4a030c061020e01d2038c3030172051410a820b02ea0154087869101c213b415984b703a607b4124807105da058c35a84e907020df435b84590d650386181810f01720514105817501c207b40ea410f82aa05ba086c15f042a0c0c14382ec820710fc21640fb827a0514387406182aa0c1c10a820b02ea051405c84ed05660bb413e83f2800f0254105800300c202b405480af0d1e1ab434886870202) (q (ReplayFast.packedGroup 6 0x126400c40af872602ba128c48907ce12b209fc15d0a910356128826c816702cc09f80d4818f10d4213409383be0b0c15f80c70125006e14c801a8b130f8422783930959161e10e81ea8aff071c189457982fa078a0b0c1610ff515d615580468ae7097400c80d704e90ade15b857e857b10dc15e8150856f15cc2c48587086e0adc2ba4573883a15ca15ec2c7057915d62b982ad0b0e0c341638151083a16222b9c2f10b1515b614b881887df0a5c00d403987de00e420244b9862e00a425c456b87ea10aa2b3c79105021f12272c18702790aee12782ba86ff09fc1bf856c888711c4234829280771a5c20886a0807314340c18009839a07f2000c03b069a20342728009000200e2042c4430109159618680af842e02ba2b1c2e305c2023a08dc04f01da0f6c08d44bd897a18fa24cc3c50931039e07382928ab711c4234829083270fe40c98557834e06022a8c16305e5140628085da8a6b14d431443ab87560ca2284c48d0a11153e0aa81208a9701041f483d483eb016c02e82c481fb03f43d286cf03ea1dba18ec05f063915260b182c08a8f096413a431d863a00622a2c5f307b217d22a1c39f08b5031610d81ea807b00f406284c28a7b0b1c072438f871e010229bc5370b6514d630982c90bd5126e3e287d909361f6a292c5250a6914ee14980c508e914de34181cf0c2514ce29987d48933123424c4441885e11040f1425d84b6097400c43c584c214da1dcc3c5077211d229cc0e9022914de13180188a6b17c416885ca8a671f5c24d87c28a6312341d6826308e914a633585290c8914be40f865e8a5b123440e428d81da0a32147c48d08e60a3a295c61d0c2e0f6430a452987b218ca293c5ed05a2171a292c2cd05961712291c0f101f50ae616582b88a4302fc06084748a3f0554179451b8596054216bc4a508e900be16b802e8623061c188444d80aa113228cc47d092102ae15280aa8a2f085417a45078a0e09ca289c1b105250bae09e862283df10cc0f7416985d605a415f43f187e2109a283c191033600620f7c20b08aa07bc28644a18942141c3344511830609ca135c26b08c61012286c3ef084d0e8640a839308bd0e761ce83a0879f0f3c1e8838f07d1133e1d584ce8a170eac1a183288a130eac23a4121858a048416045078866198214fc29f01bd0f1e1e384748a0b0ccc20745038b7e16e41ec85ba8a03173c1ec85cc89ff13e415f447d88f211f423d85e489fb0fc4219842689f7016c02e82c289f30994133801889eb0b6c1874169843a12aa06ac0d5104a05a2279c2db095905361f8843d029a207a277c1ef08a913b621a842508ba127a275c25f05d20b02274c43108a9138e16282c104360792270c471057d137e12f82e5057d137616682fc89b70bd415f44d7858e206a26ac24506190ece12f82d50581052606881490765134e0cc81fc888b111425644d1857e056c09544cf891211d2265c08b05e9132607583cc898b056c17943a18742023a261c3ab0031120624082cd093d12fe0688514897b0f6431644b787b218ba258c2c7093d056614881590707030c09543658706124a193c38d064e0d9210cc23b0431128621a843d0cb912661d6847486a710d41a941a1866a0684207448588c609b20a8c437103d053e0a8808e806f00dc0a7446781a209ba232c199081d070e19781c284330664101417982f208640f5445f890a12b222cc15102dd0cf611e820282931194136410f813e0cf201dc09f007503f608780fc8253052409441fb803e07ea049c15d025501460498050889b096415f444b843a023a222c46d057d0cb616f832c88770f6c1e6440d88e60a4a203c39302c6129c1f440318062036a071c4e301c5001e179800705d90fce1fd836308510f86225808d08990f260ef81fc8787093423343bf8a06068a1ddc3d709290e6e11483008733115c2284397839e1fd21c4c437059a207a1c1c46104d90dfe2b3836f88f6124a1abc46f08d20f421a9c479093906960b881a4869f11fc21b849c868b0b34250433f833e041e083827280771314290834d0076001402241a5840e069219ec399099e149a19dc08700810cde1c88040865b122c255412987be04a2193c3ab064e11d2191c48d08e90c86197831f87de100a18ac48b05be12b2188c40508ba124a184c15502cd0c161f6840285a710cc1f88424857b0c3415bc22508a90ad602c805d033e0802158c19504f50abe12a82d1040908be1178571041b0aac106422f801e15220f8c3db079d04c6126826c821f07cc0f786d281fb1b1c0f8877281ef034413640dd80b20174100400381ee0aac2a8800301ba083429d810f0a9903de06e80030aa201fc04082ed01fa04c407b82b10a7504c6106853b021f095415d81230ac903f629a854d07ba043c07bc0fd01ee04c206ec0030aa20374117827f87ba0ac4087422f8a9a0b242ac40dd858e000c2a880dd077e0f741e284ad045d03761638311048a000c06e85510a9a0b442bc8489058e12ac1888225086211542ba422f8a9a0b442bc40dd855e043a001c5510006037415b8309045e048c2b1422f845e09fc24482c709560c44112843108aa15aa13fc2c70106020402f805d08a20c1421682b505a609fc15e81cf0a7a0b442a1430980060b1c184824506230c3407e8310861315441178002860b0c142a782cb0a8d) (ReplayFast.packedGroup 6 0xc0e02f83630a0d0906022842a83c708740f141ff885610b402f801c813309cc12d823080c30c0c1208309013207fc1b88060846b164c30782350ca5041e199810685eb168c19085ac84630bd41864211839e168a04ec7db0d4a1ec43c886dd042202741188052856b02344264217842e113a13cc47b08f21982110c2210955067e13c82b5033e0cfc13980d906fd1676007849308f6175a1f3c41f0bdd0a5e02c820084f3067c13c829708e2141214bc19f056a09e414b8471034100f601e83cc870b0b142e3806486ff0ccc12e41bd87ce0dfa0bac1bd02e9026e12c83848003026c00041bd891206f210ac059042912e602b84b889ff16742d344fb89f613fa2cec59d0b3d14261548139056218840ca823b03fa05e428481cb020a0c2a19ec0690679136e2e384da8d1301ac343c203040208cc0f5467d801e1402317c3e50bd9128604084a08a0f0aa412e8506806b00d41f285628a0f15cc00985068bdb1224317414582c605121c2c2a90bda151a0ebc19b03ad047e1c2838705ed02ee08f80bb023900163e187c10f8e1d0400286d6889b0eb41ea443b81d604fc21d415b82c6057c1e6405584b2202c02a815b1021015612c880b00aa0afa1abc0e906ad0b6604482d90899181615786048cd7067400d465d866619721ffc16307d10d5e1fb835680fb01f4045816e87270ffc298431580f201f41f442e585ca0b9c0474263862a0e4c19640e784c6039a13bc19b04ed19761e282c28c670f1423a4247848e205a318c589095518be05785ae8c5b08cc11e808e874301ec3ff437f87ca023a042c2ad074100860108084854f0b6c27d82a70912018a02dc37f00b516be1bf85ae82db0dfc0b642c386fe0b0a273c37f09cd0a461bf829088970dfc22543a186fe0e82031c37f00c50a5e1bf829681830dfc060408586fe0212008c37f002102661bf80988b9b0dfc2e6421586fe0852048c37f012113fe1bf84fe8ac70dfc2b1457386fe15ca18ec37f063900be1bf802e84bb0dfc12e43c586fe0f121cec37f073913e61bf84f886130dfc184421386fe084a0b3c37f02cd008e1bf8022811f0dfc047401986fe0062315c3fb099d188612c82a90271186e17480de8a3b097c174851c8c2b086c14d44cd891613322c3c1eb0b0e086c25545ef84fe17ba266c37f05be13320c6c48b031917e62a28494875f0ebc1364039807211522f7c62b06de18c2270c1df09c2049a00ec37f003917b606b850786fe141a2f2c3dd1005159e2b387208bc3103407d45c9830604f22e1c1e1058905b616d84fb02d916be2b18062815f0aac0574579885210bc10e85788a13086c04f414f84c61472042c0850ac600d202dc05b029d12de25b864085ef12a417b44a180fe040417942c38a120b0a06dc03101b6103a1c6c127071a01c2232c3f508c90a060b880e282fb077c0ff414b8942198a071c14b0502038c0be435786ae20122cec3d90b3912b60a885ae887b10f4256456b83be15aa2abc1dd07fa155a29dc32f060914d602083d48a47122418d81bd0081147607682a101c913ce020852289e3048c43044eb859208d21abc38f06ad139e04083c5091a20b42e643c185921362168c2d107810aee16582ba813f11b4239809e837b0f940de42918116023404184f9078a0bb2107c26305210136155804c82fb083c0be4499853a1262010c4890041134e131853a889710a42178391089510e60ae8064881b11ac2064227844e10e422a44cd853a018a0acc48b09d6097c1748158898f08ec26944c3843e0bec15f443d898619f421e8680898710d421b867a895b19fc34284330d05125e2178429043a11420c0c1e103010bd60e5821f843e00fa0adc15b05e90dee139846d092d063616f818c80c7018c256416d85b6018c27940af82da02ba121c32f076902be121831280030dec00040858ac609440424063861e0c3405784aa806700cc0314027804e12b21d9c1a70a590b760e784fc81830304261404d82da0132146c2a103520b74146437d802e078c0f4821d07e50d760ef8200853710fc255429185aa0ecc061829d05210a5e12e827884ef095c14d80d904ed037e12b829b01bd0a2612b829b0a59074e0ca801a831b095c1f7829710ce0c32093c1df085d026611181d280cb02f4095400586fa02641ef812709e220c428e84cd06ba0014032404587c211441c6842e803f05c400f8045031a139c263417b82f60a2401f435987ea103a0d1c31b06b105f614081a2813f05f40f5401184460cdc1c88011011d011604f804486b30d6419b452f893e11e42974253847e094a1e0c5e10c420b2430442d18782172416885ee87830b3416585c2876f0f041db84748a4b149429a45d38c32160406885b68b9b0f1407240db8066036a2e3c2c502b60afa2dcc5d30bf20b2430d422d80b20174116450d839e14322d9c4510859019e02e805b00cd03f602c805d01f91636040807f045e0bb22b2c05f00ba10ba080c05d00b6040210ac1f9042a0b140ad808e89eb017402f802a84a706540fe40cf84a6033c13640a5871a0292028c86d00a108c643f8230856f0adc2c64383807e072a08cc3830241045e08b81c9023100861f2802089ab162c068864282370a8408d445f854a13521d0c2db0742117c27a88148a930ab402344f58aca13d201cc2250071126616f80468587)))) (q (q (ReplayFast.packedGroup 6 0x67c0018195006e0dec1ee803680931ac43f183510fe100de00182b1019a065409c825b08da11cc024823f083e094c2f78059006e05e40f581cb0112042c07a83ce806f094c0e68195047e080c20f80210272096c12582b100220bbc18181d9007e072c1b8810b020a03d401b852b0a520ae42a28602806f1ed43f787eb0ec61e5c2b387270146081c02b8379006d0166008805880930084001822d0a0e04e40ca81ed00220bbc1348423068e013c198807b0b3a0f84292843d0efa1f8c3588029009101ee198847108e60c0c1948341092d0166168803500b2090a024c049098212ec0c581fb02e61e6417d87ac80db181c33a861f0cf2146c33640598a4a0f6401ac5b90a4e0b2c16685c080670f0431c81230b0900860cd81d4800709fc008805903060674001859d0a4a091c0194003804201640cd8191060601b4237847108d20fec13a857301ae017403f800303fe21640f840338c0e177c3388255026d008602c819d030600442f7859d0a4a008411a80350386190a010c59d004201640cd8191060602ac1fd85710ae500860088059033a060c2ce8525013a01640cd819d03220c0c036847108d20fec13a8033004215ca036c42f03c610a202cc0f3083e09ec13980d9025603cc036801105de167402c85250212029a036c04f01a6217c03681cb023a01ec0bd410984e6096c0f4843d07c21df43d686e30a6e07cc256405981e6013c139825b08e211b4239827b01b200442b280590a0e0d0c07c40f384e611c4236824b08e609ec06680110212105c2f7811f0a4a05140798235026e090c27f85010a520abc301414581b203fa08fc47d0cfa1242084c27304b611c4236824b08e609ec06c80d700220bbc2ce8525023e04240f48107046a10f41f085730f5a15040e78554823f0044292811f0bdd04ae1ed827308e211b4125847304f60364008812b082e17bc2ce8525023d04de30382050b5903ce07985a2825709ec085827304b611b423980d901ae0044211810700b20cec07c411f81fe0cfc01a82f5064203ca084c359063a15e207fc3030af1016603c83e9062a023402c4079811201e402c40f38c8e08142fb40af8242022c09f85348157110421440998256048202cc2490705004602c818d00b20a9c09b81d7045e141c00880af01320a94055819500da0cc4084846d04ea03cc04680fe81e7158c186823701e5042603185af05c20b8c08f835f06e902ae02c8011054a203c239846d08e216bc1a080aa81ff022c1af80fe81e7158c0478217061e055c2574099845e0164152848900c60b8c170816d0c5e17b422382f680b30a9402c80990c42040404d880b05b2005412c812b1021016602c8061803606c41444059826e004420d809905f201640c1819501e60b1c03081090caa05442d4867305ba1822084c20b027a196a030c0610bb20adc334820b0c1a13c432840f380b20a94432405983ae08bc28380170022013c152827b101e016410f81450395016604c85090022026409b81d7045e141c084880f08da11cc152827b08361084027834301f20f441f1816101e60d6c185832b044a06ac02c84550382198418284330ce507061a9834f0cb506ae05381a3887a115204cc09904b20044080809b068610ec0eb82a50a8e202c00a862102560b14160821b034503fe19880fe83470cc418180fe82130f6c00840998022107c15280991032035c00d819104ae074c0eb80df051a06ac0d1409981320a9413a846d08e609ec0eb822f0a0e00441a183db079606ec18682b507fd026604c819503ae08bc28383030211026640781d7045e141c008804f054a02640a2c46d08e60d0c1ed80f907a2051414a409980360a9404c41a38346159416141a387f607fc043845082ef0d8c217414b871610b209bc41f002104261fd81088227082c09e867a821310a4217821d02ed03fe1ce830906e900d601a867881570cc41af8328814f16c434086110bd20abc3424011854a00440e0801104f604142bf40618b56177433b86050cdd016632b814b0c021694286866280230834008402f86c600aa010c059005d004600882570ada0fbc1528021015603cc1a6402f80be01dc04183a506e9008623c8011854a03fc1e6824503460c4c18681550226029c008845b073e01841e68417079a0a94122831301fe068c08980a7045e00841868155013200bc0eb85070022060c2a3827507e6092c08440a78746029c1ba4109858e042427f837f097a08142a241098a32027611a820b0cda082433c40358b1e193430384f10bbd00be1e682a5082e091404c8195030606c407f8113061a0c4c117803502aa0b1c0b281a308a60be4066810901e6217c402837507460e7c22b802f089617bc04e813706ff1964123c20b046904de1ec85450c6e04dc2c14235846a179a122c245079900d6203845b048e00d43fe40ff845e0f3415280ab048a117c0aa80990322066c1bf854701fe18bc289437f82120dfc07980c1080e150c4044513856a0fa21e6c22f03ae141c1e682a5020e108a19fc33f0bcd11e6335842281f303e41ea43cd833a108a07cc0f9079503fe1bf827508e611b407f437f81e604241e6434d891a144a1a4c34d06920d2c1a887e6869b1f84354834d0fb9068e1b681a308b50d2635583490d5d05de0bb842e867f1a0c2c9860f09e2194a184c84910c5) (q (ReplayFast.packedGroup 6 0x5c03f8098802f06d40e2859d0036197a003c005036a07140cc840f038e0ccc20c841b000e010400b80190b3a197c0f68373003500660b1815f036a07142f04017800e08f40cc8167052e18b2003c005007606d40e2823b0332103c19981a108360a440038017091a0a4a00bc23b002d001e002803b036a07140cc840f0476106c003801780ae148c1b683e50729001e0d08199081e0ccc11d8291011608cc14584d3010e064c0ed80a107ca001a002c23d036a07140e3823b0006001400b846b081a0a3c269815f01b605bc019401188a2004422740178466066420783330342105c00b8451089e122c27a8632802f066420783330342020c1e28322800b06642078333007608f40e281c7046608ec0d08419082e005c1e9804507c2024c0a080570106022c1c681dd03f204b400c816f01760f5c0748539019a00142928095006900160998004802f106c0cc840f06660cdc11e81c5038e08ec0d080030196129425380170056022c148847502de0eb41dc80db022900ae20d8199081e0ccc19b803b047a08cc0d08417089e13d401580b103ba113400c4017847a08cc20b8017089e056c0084017894e1294119823b0332103c0d0808301160bb41b9820103b6005a065c23d0466105c12880110912162201dc19906d6103a00dc03b0d4e006c36f403b8076006c36c84110d9503060d1868481731214213404785aa0a7402340a5890611fc2f5402f87ea06840ef8071024e00bc05284fa80db025c03640ab886a13b425183df057502a6155813a807310cc01c406d87ea15ac0ef81a100c213ec27c8223016a171c03683a905ad026e2a782c081270e1c228408f87ea02442058688801b023c0cc841b001a1a1c03580910a0a0062047c0930135009e20c8199011e026c07680a9081e110c2ad81b503520b1c0fe81cd03d6056421e852f004d02a604780a786660cd400c84090a61026e1fa846503421972044c48d01cd00260048426804f19fc341843d07e100561e28026801b003400a80ef075a02242e6409384c2024a04cc0f10b9901be12f806e812f097c174806e8127063c2ab408f84c20eca021c25f0085022627382f30aa2022c279407986c6006203bc17d03760d72039c24b03060192036c1df09b5019603784d70791018e1b785bc80c30fec0bb40598152085202ac1df01261112029c1df0481014624680ef075a0f3a027c22904da0c040668165022d010e0d38180807f09e4249403d84be0b5414f40378a42036a019c0ed0229009e24683c701c9008616f848b00c5006e0288052802313d40084017807a0f2a008c449088e023a001c27f0006004400d819104b20a6440c81d300ca000c008861b01550046001862100b2000c12c81010552026c13a862b0112133a001c01700b20a640018021082e02e2001c011002e029c010800303060674089806c8043005c05580588007000c00bc2a9002e00840ca813904a608fc236847104b6161c06082028043018400b8011004e029c20b8020804f0044244803f087e025c08182390195008620f80f5004217bc1978054804317dc2e88619006e1fd200bc2a9014e004400b81d3032a04e4125847104b608b40cf80210a0e034c013861d01f20c141958033065e17bc02783db0686142c1ad836306d21a1a019c0330ba1009e30585c50bee17ec1f6848310b9005e15480a7004e095c1448277034e206406b866b0ae20b0c00b83eb008609cc0c18404804f038406c80a700221224154807301be060c03b847308e2096c07f809901ea03cc07c8305065e17bc027802680ef004405382a900e6144406f4073814e00440ce8073020e01e43018077010216342a685410ab2092416480fc81c3029c00882a901c209ec0c180df81be0bac30f40df81f2037c09e858e81bf03e409e86070bbe13ac326407988e2097419a840e807f037c30a809680070aa400d8002804f122401f80790396009c1f2821702d612aa04bc43f012e0a6a07cc60b0b22193c27585e2808719c433a866d008613f207ac61f0ce2181c2ef83970b59010e021867081e7174432385a3072e17da01fc03f043e0882069c0d30c3d0266313861f0132188a06fc7f903ce12aa069c64d0b1e181c27585de81970d9c22d40c1887e116c1b48428812f025c25440b98036064400880df051203b40d481af0a3e04541c9848d04ae004413b80df01da12842a882c30182006419283d48157095c00880df051203b405584a10352005406b83ad0196026c2624017803a005c00c40ab84ee095c00880df051212840d3801d0585029e030859c81470ce42094089870a05fc032c4e300ca02240f285c6813b08cc0fe40998c4a07bc2cd408d80d6006203dc72b0e5a0d2c34640598552000a021c607039e16b2002c0430e3a1d0405c800480af02342654055860a0c7c33d40378c8e08442fb401786fa05da001c00304b2040404d80150c42004400b83f300a9005e00880030c42015c080809b002e0c6c12c8547002a00dc1ba8391013202241cc40379042026200bc0110006040404d801504b2005c04c813f0991005e02b80030202026c0088021002e11a41d5832b090e11dc1eb80030a8e033401b40578006040404d80150c42096401080110606015602a80890131005e0808547002e030412c80f9027e10e4090403789220ed432140038006) (ReplayFast.packedGroup 6 0xf61348417007a001a010c4170041014612f814d010101260688050807b006c01180d1026209b40248067011200dc00f4023804601c2013c09100bd0096012800900c50096045851d004a0194045825f010e09a401e8093010e09bc032808b010e060c0c38027010613d4053835881270094032808b04be114c0438269003e00f403f826f09de02e201ec07d01da0a8429e81be804b00f404540238082008c012804481230934047c07301ee001a045c08b010e04c402f405182620142045c03f010d0226231824b08c2093401d8050810f000c00d4085827a0202019c3070065008627a80208013107420f8009082e020a004c5ef0012020201fc03f09a9020e01f8658810300fc32f407f807e10f203ec03f0ba501ee01f857680f300fc2f84073807e162a038c03f0b2901b601f85b680cf00fc2e54065807e169a031c03f0ccd017e01f85da80bb00fc314405b807e1a1202ac03f0c25014601f85ea809f00fc324404d807e1662025c03f0aa5012601f85e8808b00fc2c04043807e15f2020c03f0b2d008e01f857a803f00fc332400f80ce01bc0ef801f0046052a000c27f00021754007864a8003000413f864a8027004c0f0826509a20102012c3890049010613285c2807f00042ce403382aa145a008c3a100fa016c0b7809b05ce0b02000c0010006124c23d846108ba12542de8655007e001a000c00100060044020849507ae124c23d8461091e00cc2de841b01da12dc27f804f0a5500ce001849308f61254230845d0caa16f4019803f875e100a008c041092a0f5c249847b01da010c01f800305be0cb41318251051a0134266806300221954188853e8087124c23d82f109321982020c495000e0f641f340338caa00cc2d0403580820efa012c0350049010601a84b2801700d4005403b818e051c092403781ee01cc2334035806a124c23d8568806b09fc2b7403380060c4400d402b8056006a018c05d00be020404185b2805f017c03c402b8a2a005a010c02f004201b2012c2cd09ba0bfc1158024804f0ff40214005817e0012012c24d09020d1408682830702050c0d2402185b6015200fc2e500dd006e031827f0b7d00660c3822903ee09bc09a839a802f00642ce80168033006400bc6030842005a00cc019019a046c00b401980060d942da4017802e17e43014017883217cc2fe85ff001314ec003c01f0c7a106431d85c9003e006430b82ad0036167c20e84190c76005c4018561004208ec18980090c7e07f40ee80068013007c00c86170036167c11d841d083218ec31e83ed0c8210cc00440198c7a007c00185bb05f2009400c86408037007c00d8617004e00f401585f4804f173c00185bb0066009c01885f4804f006c30b80270c8200d4322863d055a0af201ac01b0c2e15840424033801e190a00dc2f9003e009c32080030b7618f400cc019003500ae015803190aa061c00d4027883a190c013802b800616ea013c311082e18ea012c41d003f190c249847b0c79006e20c863a8033185c1358183030e167c1b786430032173c00d85f504be019401c863e8037173c151851b0bca191200cc26b031206140c38183060a0fb42ae855f049a120c1e18131063202dc25a850f003217d416484d905fa0bfc142822b025e02ca00cc2270b3e0acc0e884fd0c7e01941e48471044a13a403840178c7a191432080190b3e005c17886428033000c27285ba802f18f421b847f0962152200ac47b0149001613880308003106c0cc800508d20fe400082190476037403580170122083c15580a906ae001e08882308003000400283f507f211a400385870332105c00c8015013a18c200ac3f50446113c04580148033000400283f507f211a40038587095612a40b1801587f211a40cc80dd011e07f40e281b501ce05aa006c2cb0155001e0008199000e001420483f907ea105c06e868706e2106c20c865f07c210f4006852505de02943e481c90092127c31a400183321064003800508120fdc1fc83f508d211c41f5846f0836105c20081f5067a0034000847103ea11a4237816902ea18c40de84a907aa012c19380e9011a0dd2006c2a1004d00061f0843d0cbe07b405284c3001a02bc22c80150a96015c00c81c901460f54400801f00361a6c3ab87a30e2e00043cf401f8d2a1d4c3c1878900021c4a00dc1710036038c03d868d003e1cca00dc3490fe2007c35840198ef21e4c39182810f910056045815d0a6900360758118800f00141fc819901ba001c00a80170b3a0a84006401787f20fd426380c50ae90056003819901ba0014238859d002a080c0358091029e167417383bb00a100560e281b50a59001e00283f508d211c420b800702d218c4174859c800f066406e800507f20fd4234808f0b0e07f42ce81c5036a0222002c199081e00141b98202800b066420783330342000c11d8233038e071411e803b000a02b400c8083011605bc1b9800704020db400a83b9076e04541ca83bd006d005627c809e800f06642078373082e106401d801901060ddc0038005015a06d40e281c7044a0ccc0d0841b06da0054291838f002e1674060843d0a66126c36f86a70ef200941aa810e802f0f1427b4015810607140e3841903da0e5400a8016803308f40cc80190c5a084c14b40198836066420783330082001c00281c5038e068420c81ed06e6))) (q (ReplayFast.packedGroup 4 0x7421a800a803b12fc02a400b81a209bc00e82cb059e012c07b8149019e035405c84630052109418b84b9001620c4439815308c201d4094849c803b127c23080f6801b007c0208043001a000200dc009000a009200ac007008a12fc01280788027000c281808b0a3a004601f802a801f04c403340058072003c0be835d036e00e4007817d03be001426f835d0022014c0d68442802300e4007835d000a097c05a80c3032e004a007c06b0072001400a800f04be02d40ef84df0026030c120844300d2006c0088114803706cc0d783c88027077c26f80310025005612f80b503be137c01880bd005a004e00e8240801f00e401880050026097c05a80c900de0a1c0ef806905ca003c1b0842d072203ea009c1df002601840464005800a00540404005804200e404180050792060c0424005800a00bc02b82c70072077c0018059003611c421584310046127c024804e800b00bc01c81df06ba05f401985170b8e057c0dc81b7000a0452017c03900ee077c15f826504ce1384035802e8073018c010801f006b020c01c80808043021c010801f007a00d40288040806b105c010801f007a017c02d825f04fa034407b84670292033c06a846308c200a401d805d00f6020403f82d3082a089c18b803480b7014402d405f807a008400f8051009d) (q (ReplayFast.packedGroup 2 0xc03e80010012145403c8005012e003a001c0730002021c003826901a2052428a832b04de060c1ac80830032000c01b8010800700940264001810e001c00183a70001000e00180d100e5000e00580030762004c008801f004a106c01a400b8016000c036807d0036145403c400b800e006c043801f001a) (ReplayFast.packedGroup 1 0x4fe021c00180170002009402380268007093c04740018012018c0018001002a021a000c08704d2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14151 : (runProg 6 (evenMask 217) (s14151,get4 s14151 0) p14151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h76 h84 h94 h102 h107 h110 h115 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s14151 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1127 u94 94) u118 118),Z2560,(R (R Z5569 u48 48) u112 112)⟩,⟨(R u71 Z325 71),Z1358,(R u57 Z3031 57),Z5869⟩,⟨(R u76 Z580 76),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3498,Z7152⟩,⟨Z859,(R u7 Z1997 7),(R Z4989 u78 78),Z7546⟩⟩,⟨⟨(R u1 Z39 1),(R u71 Z1174 71),(R u116 (R u84 Z2712 84) 116),Z5642⟩,⟨(R u7 Z342 7),(R u84 (R u76 Z1428 76) 84),(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z6841 u28 28)⟩,⟨Z602,(R u65 Z1695 65),Z3647,(R Z7253 u28 28)⟩,⟨Z909,(R u102 Z2069 102),(R (R Z5272 u106 106) u115 115),Z7618⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1223,Z2855,(R (R (R Z5771 u48 48) u106 106) u112 112)⟩,⟨(R u65 Z422 65),(R (R Z1496 u94 94) u125 125),Z3352,Z6926⟩,⟨(R u7 Z713 7),Z1792,Z4248,(R Z7353 u28 28)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u107 Z2223 107),(R Z5421 u106 106),(R Z7735 u28 28)⟩⟩,⟨⟨Z247,(R u121 Z1276 121),(R u57 Z2941 57),(R (R (R Z5846 u48 48) u112 112) u115 115)⟩,⟨(R (R Z515 u12 12) u43 43),Z1588,Z3425,Z7003⟩,⟨(R u71 Z749 71),(R u102 Z1900 102),(R (R (R Z4564 u48 48) u106 106) u112 112),Z7455⟩,⟨Z1067,Z2313,Z5498,Z7771⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u7 Z1137 7),(R u116 Z2589 116),Z5576⟩,⟨(R u71 Z330 71),Z1381,(R u121 (R u107 Z3056 107) 121),Z6742⟩,⟨(R u76 Z585 76),Z1649,Z3505,Z7179⟩,⟨Z884,(R u71 Z2016 71),(R (R (R Z5039 u48 48) u78 78) u112 112),Z7560⟩⟩,⟨⟨(R u1 Z45 1),Z1197,(R (R Z2766 u118 118) u125 125),Z5652⟩,⟨(R u71 Z363 71),(R u84 (R u76 Z1434 76) 84),(R (R Z3258 u125 125) u128 128),Z6848⟩,⟨Z625,Z1706,Z3756,Z7262⟩,⟨(R u84 Z948 84),(R u57 Z2100 57),(R (R Z5297 u48 48) u112 112),(R Z7646 u28 28)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z1232,Z2866,(R Z5788 u106 106)⟩,⟨(R u65 Z431 65),Z1554,Z3373,Z6953⟩,⟨(R u7 Z720 7),Z1819,(R (R Z4344 u48 48) u112 112),Z7371⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u107 Z2233 107),Z5437,(R Z7740 u28 28)⟩⟩,⟨⟨(R u102 Z289 102),Z1288,(R u121 Z2955 121),(R (R Z5851 u48 48) u112 112)⟩,⟨(R u107 (R u76 Z523 76) 107),Z1592,Z3443,Z7047⟩,⟨(R (R Z780 u12 12) u48 48),(R u102 Z1954 102),(R (R (R Z4655 u48 48) u112 112) u115 115),Z7476⟩,⟨Z1074,(R (R Z2451 u109 109) u112 112),Z5506,Z7782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u7 Z1148 7),Z2632,Z5584⟩,⟨Z334,Z1390,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z6787⟩,⟨(R u76 Z590 76),(R (R Z1656 u94 94) u128 128),Z3522,Z7209⟩,⟨(R u84 Z892 84),(R u71 Z2022 71),(R (R Z5049 u78 78) u115 115),(R Z7593 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1207 u20 20),Z2825,(R (R Z5691 u48 48) u112 112)⟩,⟨(R u71 Z370 71),(R u84 (R u76 Z1440 76) 84),Z3317,Z6855⟩,⟨Z654,(R u102 Z1739 102),Z3868,Z7282⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z2159 u46 46) u58 58) u170 170),Z5310,(R Z7693 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u57 Z1244 57),(R Z2876 u115 115),(R Z5832 u109 109)⟩,⟨Z459,Z1566,Z3382,Z6976⟩,⟨(R u71 Z733 71),Z1831,(R (R Z4396 u48 48) u112 112),Z7405⟩,⟨Z1044,(R u107 Z2239 107),(R Z5471 u106 106),(R Z7755 u28 28)⟩⟩,⟨⟨(R u7 Z304 7),Z1322,(R u121 Z2962 121),Z5858⟩,⟨(R u107 Z538 107),Z1602,Z3449,Z7076⟩,⟨(R u1 Z814 1),(R u110 (R u102 Z1965 102) 110),(R (R Z4668 u48 48) u112 112),Z7506⟩,⟨Z1079,(R u57 Z2518 57),Z5519,Z7790⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u71 Z1167 71),(R u116 (R u84 Z2707 84) 116),(R Z5615 u106 106)⟩,⟨(R u7 Z338 7),(R u84 Z1422 84),Z3211,Z6812⟩,⟨(R u76 Z595 76),(R u1 Z1668 1),Z3547,Z7232⟩,⟨(R u84 Z903 84),(R (R Z2052 u38 38) u48 48),Z5233,Z7604⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u84 Z1215 84),Z2832,(R (R Z5766 u106 106) u109 109)⟩,⟨(R u1 Z398 1),(R (R (R Z1469 u30 30) u61 61) u157 157),Z3323,Z6892⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z1765,(R Z4108 u78 78),Z7314⟩,⟨(R u84 Z1008 84),(R u107 Z2219 107),(R (R Z5356 u48 48) u112 112),Z7718⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u121 Z1268 121),Z2914,(R (R Z5841 u48 48) u112 112)⟩,⟨(R u76 Z480 76),Z1582,Z3388,(R Z6994 u28 28)⟩,⟨(R u71 Z742 71),(R u116 Z1847 116),Z4464,Z7428⟩,⟨Z1053,Z2256,(R (R Z5491 u48 48) u112 112),(R Z7763 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1339 u94 94) u122 122),(R u57 Z3019 57),Z5862⟩,⟨(R u76 Z576 76),Z1606,Z3472,Z7122⟩,⟨(R u65 Z849 65),(R u7 Z1981 7),Z4732,(R Z7530 u28 28)⟩,⟨Z1105,(R u121 Z2542 121),(R Z5550 u106 106),Z1105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1128 u94 94) u118 118),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z5570 u48 48) u112 112)⟩,⟨(R u71 Z326 71),(R (R Z1363 u28 28) u155 155),(R u57 Z3033 57),Z5871⟩,⟨(R u76 Z582 76),Z1637,Z3500,Z7158⟩,⟨Z864,(R u71 Z2010 71),(R (R (R (R Z5014 u48 48) u78 78) u106 106) u112 112),Z7551⟩⟩,⟨⟨(R u1 Z40 1),(R u71 Z1175 71),(R u116 (R Z2713 u115 115) 116),(R Z5645 u115 115)⟩,⟨(R u7 Z344 7),(R u84 Z1429 84),(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z6842 u28 28)⟩,⟨Z609,(R u65 Z1698 65),Z3670,(R Z7256 u28 28)⟩,⟨(R Z938 u20 20),(R u102 Z2072 102),(R Z5275 u106 106),Z7626⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u84 Z1225 84),Z2859,(R (R (R Z5772 u48 48) u106 106) u112 112)⟩,⟨(R u65 Z424 65),(R (R Z1497 u94 94) u125 125),Z3353,Z6937⟩,⟨(R u7 Z714 7),(R u107 Z1793 107),Z4252,(R Z7356 u28 28)⟩,⟨(R u84 Z1013 84),(R u107 Z2224 107),Z5425,(R Z7736 u28 28)⟩⟩,⟨⟨Z268,(R u121 Z1277 121),(R u57 Z2946 57),(R (R Z5847 u48 48) u112 112)⟩,⟨(R (R Z518 u12 12) u43 43),Z1589,Z3427,Z7008⟩,⟨(R u71 Z751 71),(R u102 Z1903 102),(R (R (R Z4624 u48 48) u109 109) u112 112),Z7457⟩,⟨Z1070,Z2401,(R Z5501 u115 115),Z7775⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u7 Z1141 7),(R u116 Z2590 116),(R Z5579 u115 115)⟩,⟨(R u71 Z331 71),Z1386,(R u121 Z3057 121),Z6758⟩,⟨(R u76 Z587 76),(R Z1653 u94 94),Z3517,Z7182⟩,⟨(R Z885 u20 20),(R u71 Z2018 71),(R (R (R Z5040 u48 48) u78 78) u112 112),Z7572⟩⟩,⟨⟨(R u65 Z62 65),Z1202,(R (R Z2767 u118 118) u125 125),(R (R (R Z5688 u48 48) u112 112) u115 115)⟩,⟨(R u71 Z364 71),(R u84 (R u76 Z1437 76) 84),(R (R Z3259 u125 125) u128 128),Z6849⟩,⟨(R (R Z647 u78 78) u109 109),Z1712,Z3823,Z7271⟩,⟨(R Z969 u115 115),(R u121 (R u107 Z2123 107) 121),Z5300,Z7654⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z1235,(R Z2872 u115 115),(R (R (R Z5821 u48 48) u109 109) u112 112)⟩,⟨Z436,Z1557,Z3375,(R Z6961 u28 28)⟩,⟨(R u7 Z722 7),Z1822,Z4356,Z7383⟩,⟨(R u84 Z1017 84),(R u107 Z2236 107),Z5441,(R Z7742 u28 28)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2956 121),(R (R Z5852 u48 48) u112 112)⟩,⟨(R u107 (R u76 Z526 76) 107),Z1594,Z3445,Z7059⟩,⟨(R (R Z783 u12 12) u48 48),(R u110 (R u102 Z1955 102) 110),(R (R Z4664 u48 48) u112 112),Z7478⟩,⟨Z1075,Z2507,Z5508,Z7783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1158 71),(R (R Z2634 u52 52) u179 179),Z5586⟩,⟨(R u7 Z335 7),Z1391,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z6800⟩,⟨(R u76 Z591 76),(R (R Z1658 u94 94) u128 128),Z3524,Z7214⟩,⟨(R u84 Z894 84),(R u71 Z2023 71),(R Z5052 u78 78),(R Z7596 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1209 84),Z2826,(R (R Z5692 u48 48) u112 112)⟩,⟨(R u1 Z389 1),Z1447,Z3319,Z6869⟩,⟨Z657,(R u102 Z1744 102),(R Z4056 u78 78),Z7286⟩,⟨(R u84 Z1002 84),(R (R (R Z2161 u46 46) u58 58) u170 170),Z5312,Z7699⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u57 Z1245 57),Z2878,(R Z5833 u109 109)⟩,⟨(R Z461 u12 12),Z1577,Z3384,Z6983⟩,⟨(R u71 Z736 71),Z1833,Z4413,Z7410⟩,⟨Z1046,(R u107 Z2240 107),(R Z5472 u106 106),(R Z7756 u28 28)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1336 u94 94) u122 122),(R u121 Z2963 121),Z5859⟩,⟨(R u76 Z573 76),Z1603,Z3469,Z7089⟩,⟨(R u1 Z817 1),(R u110 (R u102 Z1968 102) 110),Z4720,Z7513⟩,⟨Z1082,(R u57 Z2521 57),(R (R Z5525 u48 48) u112 112),Z1082⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1169 71),(R u116 (R u84 Z2708 84) 116),(R Z5616 u106 106)⟩,⟨(R u7 Z339 7),(R u76 Z1423 76),Z3231,Z6817⟩,⟨(R u76 Z596 76),(R u65 Z1689 65),Z3608,Z7242⟩,⟨(R u84 Z904 84),(R (R Z2054 u38 38) u48 48),Z5245,Z7606⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z1219 84),Z2833,(R (R (R Z5768 u48 48) u106 106) u112 112)⟩,⟨(R u65 Z415 65),(R (R (R Z1470 u30 30) u61 61) u157 157),Z3325,Z6895⟩,⟨Z705,Z1768,(R Z4116 u78 78),Z7326⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u107 Z2220 107),(R (R (R Z5375 u48 48) u106 106) u112 112),Z7719⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u121 Z1270 121),(R (R Z2928 u118 118) u128 128),(R (R (R Z5843 u48 48) u112 112) u115 115)⟩,⟨(R (R Z491 u78 78) u106 106),Z1583,Z3413,(R Z6995 u28 28)⟩,⟨(R u71 Z745 71),Z1866,Z4468,Z7438⟩,⟨Z1054,(R u107 (R u76 Z2277 76) 107),(R (R Z5492 u48 48) u112 112),(R Z7765 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1340 u94 94) u122 122),(R u57 Z3020 57),(R Z5864 u115 115)⟩,⟨(R u76 Z577 76),Z1614,Z3489,(R Z7131 u28 28)⟩,⟨(R u65 Z851 65),(R u7 Z1984 7),(R Z4964 u78 78),Z7533⟩,⟨Z1114,(R u121 Z2550 121),(R Z5564 u109 109),Z1114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u7 Z1132 7),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z5574⟩,⟨(R u71 Z328 71),(R (R Z1364 u28 28) u155 155),(R u121 Z3045 121),Z5872⟩,⟨(R u76 Z583 76),Z1638,Z3501,Z7159⟩,⟨Z873,(R u71 Z2012 71),(R (R Z5019 u78 78) u106 106),Z7552⟩⟩,⟨⟨(R u1 Z41 1),Z1182,(R (R (R Z2740 u54 54) u61 61) u181 181),Z5648⟩,⟨(R u71 Z361 71),(R u84 Z1431 84),Z3255,(R Z6844 u28 28)⟩,⟨Z620,(R u65 Z1701 65),Z3689,Z7259⟩,⟨(R Z940 u20 20),(R Z2081 u112 112),(R (R Z5295 u48 48) u112 112),Z7634⟩⟩,⟨⟨(R Z163 u12 12),(R u84 Z1226 84),Z2860,(R (R (R Z5773 u48 48) u106 106) u112 112)⟩,⟨(R u65 Z428 65),(R (R Z1498 u94 94) u125 125),Z3355,Z6940⟩,⟨(R u7 Z716 7),(R Z1814 u115 115),Z4256,Z7364⟩,⟨(R u116 (R u84 Z1014 84) 116),(R u107 Z2225 107),Z5429,(R Z7737 u28 28)⟩⟩,⟨⟨(R Z269 u38 38),(R u121 Z1279 121),(R u57 Z2947 57),(R (R Z5848 u48 48) u112 112)⟩,⟨(R Z519 u43 43),Z1590,Z3428,Z7010⟩,⟨Z758,(R Z1923 u109 109),(R Z4644 u109 109),Z7468⟩,⟨Z1072,(R u107 Z2444 107),(R Z5502 u115 115),Z7776⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1143 7),(R u116 Z2602 116),Z5581⟩,⟨(R u71 Z332 71),Z1388,(R u121 (R u107 Z3060 107) 121),Z6763⟩,⟨(R u76 Z588 76),(R (R Z1654 u94 94) u128 128),Z3519,Z7185⟩,⟨(R Z887 u20 20),(R u71 Z2019 71),(R (R (R Z5041 u48 48) u78 78) u112 112),Z7582⟩⟩,⟨⟨(R u65 Z66 65),(R Z1203 u20 20),(R (R Z2769 u118 118) u125 125),(R (R Z5689 u48 48) u112 112)⟩,⟨(R u71 Z366 71),(R u84 Z1438 84),(R (R Z3260 u125 125) u128 128),Z6850⟩,⟨(R (R Z649 u78 78) u109 109),Z1720,Z3854,Z7277⟩,⟨(R u84 Z997 84),(R u121 (R u107 Z2125 107) 121),Z5301,Z7659⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R u57 Z1239 57),(R Z2873 u115 115),(R Z5826 u109 109)⟩,⟨Z440,Z1560,Z3376,Z6965⟩,⟨(R u7 Z723 7),Z1825,Z4364,Z7385⟩,⟨Z1023,(R u107 Z2237 107),(R (R Z5447 u48 48) u112 112),(R Z7748 u28 28)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 Z2957 121),(R Z5855 u115 115)⟩,⟨(R u107 (R u76 Z529 76) 107),Z1600,Z3446,Z7062⟩,⟨(R u76 Z801 76),(R u110 (R u102 Z1961 102) 110),(R (R Z4666 u48 48) u112 112),Z7495⟩,⟨Z1076,(R u57 Z2509 57),(R Z5511 u106 106),Z7784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1163 71),(R (R Z2635 u52 52) u179 179),(R (R Z5591 u48 48) u112 112)⟩,⟨(R u7 Z336 7),Z1392,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z6805⟩,⟨(R u76 Z593 76),Z1659,Z3545,Z7221⟩,⟨(R u84 Z901 84),Z2024,(R Z5054 u78 78),Z7599⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1210,Z2827,Z5707⟩,⟨(R u1 Z392 1),Z1461,Z3321,Z6871⟩,⟨Z663,(R u102 Z1757 102),(R Z4064 u78 78),Z7298⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z5333 u48 48) u112 112),Z7701⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u57 Z1248 57),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R Z5838 u48 48) u112 112) u115 115)⟩,⟨(R Z462 u12 12),Z1580,Z3385,Z6986⟩,⟨(R u71 Z739 71),Z1836,Z4416,Z7417⟩,⟨Z1047,(R u107 Z2241 107),(R (R (R Z5481 u48 48) u109 109) u112 112),(R Z7760 u28 28)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1337 u94 94) u122 122),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5860⟩,⟨(R u76 Z574 76),Z1604,Z3470,Z7101⟩,⟨(R u1 Z823 1),(R (R u102 Z1973 102) u118 118),Z4724,Z7516⟩,⟨Z1088,(R u121 Z2538 121),(R (R (R Z5544 u48 48) u106 106) u112 112),Z1088⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1171 71),(R u116 (R u84 Z2710 84) 116),(R (R Z5636 u48 48) u112 112)⟩,⟨(R u7 Z340 7),(R u84 Z1425 84),(R (R (R Z3232 u61 61) u64 64) u191 191),Z6823⟩,⟨(R u76 Z597 76),(R u65 Z1692 65),Z3613,(R Z7248 u28 28)⟩,⟨(R u84 Z905 84),(R u102 Z2057 102),(R (R Z5251 u48 48) u112 112),Z7612⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u84 Z1220 84),Z2836,(R (R (R (R Z5769 u48 48) u106 106) u112 112) u115 115)⟩,⟨(R u65 Z418 65),(R (R (R Z1472 u30 30) u61 61) u157 157),Z3326,Z6911⟩,⟨(R u7 Z707 7),Z1771,Z4196,Z7337⟩,⟨(R u84 Z1010 84),(R u107 Z2221 107),(R (R (R Z5398 u48 48) u112 112) u115 115),Z7720⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u121 Z1271 121),(R u57 Z2939 57),(R (R (R Z5844 u48 48) u112 112) u115 115)⟩,⟨Z493,Z1584,Z3415,(R Z6997 u28 28)⟩,⟨(R u71 Z746 71),(R Z1893 u38 38),(R (R (R Z4561 u48 48) u106 106) u112 112),(R Z7444 u28 28)⟩,⟨Z1056,(R u107 (R u76 Z2278 76) 107),Z5496,Z7769⟩⟩,⟨⟨(R u71 Z322 71),Z1341,(R u57 Z3022 57),(R Z5866 u115 115)⟩,⟨(R u76 Z578 76),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3491,Z7139⟩,⟨(R u65 Z854 65),(R u7 Z1986 7),(R Z4977 u78 78),Z7538⟩,⟨(R (R Z1124 u94 94) u118 118),(R u121 Z2551 121),(R (R Z5566 u48 48) u112 112),(R (R Z1124 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1135 7),(R (R (R Z2585 u54 54) u58 58) u178 178),Z5575⟩,⟨(R u71 Z329 71),Z1373,(R u121 (R u107 Z3047 107) 121),Z6725⟩,⟨(R u76 Z584 76),Z1640,Z3503,Z7160⟩,⟨Z882,(R u71 Z2013 71),(R (R (R (R Z5037 u48 48) u78 78) u112 112) u115 115),Z7553⟩⟩,⟨⟨(R u1 Z43 1),Z1191,(R (R (R Z2741 u54 54) u61 61) u181 181),Z5650⟩,⟨(R u71 Z362 71),(R u76 Z1432 76),Z3257,(R Z6847 u28 28)⟩,⟨Z621,(R u65 Z1704 65),Z3691,Z7261⟩,⟨(R u84 Z945 84),(R u57 Z2089 57),(R (R Z5296 u48 48) u112 112),Z7637⟩⟩,⟨⟨(R Z164 u20 20),Z1228,Z2865,(R Z5784 u106 106)⟩,⟨(R u65 Z430 65),Z1553,Z3357,Z6950⟩,⟨(R u7 Z719 7),Z1818,Z4320,Z7367⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u107 Z2228 107),(R Z5433 u106 106),(R Z7738 u28 28)⟩⟩,⟨⟨(R Z270 u38 38),(R u121 Z1280 121),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5850 u48 48) u112 112)⟩,⟨(R u76 Z522 76),Z1591,Z3441,Z7016⟩,⟨(R Z779 u12 12),(R u110 (R u102 Z1952 102) 110),(R (R (R Z4654 u48 48) u112 112) u115 115),Z7474⟩,⟨Z1073,(R u107 Z2446 107),Z5504,Z7777⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u7 Z1146 7),(R (R Z2611 u118 118) u122 122),Z5582⟩,⟨(R u71 Z333 71),Z1389,Z3071,Z6773⟩,⟨(R u76 Z589 76),(R (R Z1655 u94 94) u128 128),Z3521,Z7196⟩,⟨(R u84 Z891 84),(R u71 Z2021 71),(R Z5045 u78 78),(R Z7591 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1205 u20 20),(R (R Z2770 u118 118) u125 125),(R (R Z5690 u48 48) u112 112)⟩,⟨(R u71 Z368 71),(R u76 Z1439 76),(R (R Z3261 u125 125) u128 128),Z6851⟩,⟨Z653,Z1726,Z3866,Z7278⟩,⟨(R u84 Z999 84),Z2151,(R Z5305 u115 115),(R Z7691 u28 28)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R u57 Z1242 57),(R Z2874 u115 115),(R (R Z5830 u109 109) u115 115)⟩,⟨Z446,Z1562,Z3378,Z6973⟩,⟨(R u7 Z725 7),Z1827,Z4368,Z7387⟩,⟨Z1032,(R u107 Z2238 107),(R (R (R Z5466 u48 48) u106 106) u112 112),(R Z7754 u28 28)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u121 Z2961 121),Z5857⟩,⟨(R u107 Z535 107),Z1601,Z3447,Z7073⟩,⟨(R (R Z808 u78 78) u112 112),(R u102 Z1963 102),(R (R Z4667 u48 48) u112 112),Z7503⟩,⟨Z1077,(R u57 Z2512 57),Z5515,Z7787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1165 71),(R u116 (R u84 Z2705 84) 116),(R (R (R Z5610 u48 48) u106 106) u112 112)⟩,⟨(R u7 Z337 7),Z1421,(R (R Z3120 u122 122) u128 128),(R Z6808 u28 28)⟩,⟨(R u76 Z594 76),(R u1 Z1666 1),Z3546,Z7226⟩,⟨(R u84 Z902 84),Z2036,(R Z5056 u78 78),Z7601⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z1213 84),Z2830,(R (R (R (R Z5761 u48 48) u106 106) u109 109) u112 112)⟩,⟨(R u1 Z396 1),Z1464,Z3322,Z6873⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z1762 u106 106),(R (R Z4092 u78 78) u109 109),Z7301⟩,⟨(R u84 Z1007 84),(R u107 Z2217 107),Z5350,Z7706⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u121 Z1265 121),(R u116 Z2910 116),(R (R Z5840 u48 48) u112 112)⟩,⟨(R u76 Z469 76),Z1581,Z3386,(R Z6992 u28 28)⟩,⟨(R u71 Z740 71),Z1845,(R (R Z4444 u48 48) u112 112),Z7422⟩,⟨Z1049,Z2242,(R (R (R Z5489 u48 48) u112 112) u115 115),(R Z7762 u28 28)⟩⟩,⟨⟨(R u71 Z318 71),(R Z1338 u122 122),Z3018,Z5861⟩,⟨(R u76 Z575 76),Z1605,Z3471,Z7112⟩,⟨(R u65 Z843 65),Z1977,Z4729,(R Z7525 u28 28)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R u121 Z2541 121),(R Z5549 u106 106),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1172 71),(R u116 (R u84 Z2711 84) 116),Z5641⟩,⟨(R u7 Z341 7),(R u76 Z1426 76),(R (R (R Z3233 u61 61) u64 64) u191 191),Z6833⟩,⟨(R u76 Z598 76),(R u65 Z1694 65),Z3642,(R Z7251 u28 28)⟩,⟨Z908,(R u102 Z2059 102),(R (R (R Z5270 u48 48) u106 106) u112 112),Z7617⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u84 Z1221 84),Z2853,(R (R (R Z5770 u48 48) u106 106) u112 112)⟩,⟨(R u65 Z421 65),(R (R Z1495 u94 94) u125 125),Z3351,Z6923⟩,⟨(R u7 Z710 7),(R Z1787 u43 43),(R Z4236 u115 115),Z7347⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u107 Z2222 107),(R (R Z5401 u48 48) u112 112),Z7722⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u121 Z1274 121),(R u57 Z2940 57),(R (R (R Z5845 u48 48) u112 112) u115 115)⟩,⟨(R Z514 u12 12),Z1586,Z3422,(R Z7000 u28 28)⟩,⟨(R u71 Z748 71),(R u102 Z1898 102),(R (R (R Z4563 u48 48) u106 106) u112 112),(R Z7447 u28 28)⟩,⟨Z1058,Z2310,Z5497,Z7770⟩⟩,⟨⟨(R u71 Z324 71),Z1355,(R u57 Z3029 57),(R Z5868 u115 115)⟩,⟨(R u76 Z579 76),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3495,Z7146⟩,⟨(R u65 Z856 65),(R u7 Z1987 7),(R (R (R Z4984 u48 48) u78 78) u112 112),Z7540⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z2556 u115 115),(R (R (R Z5567 u48 48) u112 112) u115 115),(R (R Z1126 u94 94) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14151 ok14151)
