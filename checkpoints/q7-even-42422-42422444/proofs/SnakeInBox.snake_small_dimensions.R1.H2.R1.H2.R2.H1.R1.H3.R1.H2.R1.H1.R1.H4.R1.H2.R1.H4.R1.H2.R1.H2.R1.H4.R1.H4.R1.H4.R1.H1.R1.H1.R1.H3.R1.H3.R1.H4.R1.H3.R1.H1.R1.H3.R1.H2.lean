import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s37957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 136347495694347) (lf 1318945) (lf 1318945)) (node (lf 12819259563) (lf 9371846809433940754486) (lf 12819259563) (lf 12819259563)) (node (lf 17047478490) (lf 891813890416492552) (lf 17047478490) (lf 17047478490))) (node (node (lf 9740205143286557491204) (lf 3482023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 30239724199971) (lf 1026904284635775000) (lf 30239724199971) (lf 30239724199971)) (node (lf 4765294659) (lf 1116998268757999680) (lf 4765294659) (lf 4765294659)) (node (lf 199018785882154) (lf 6124994653782087483412) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 10805715085) (lf 819749693805658123) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 1053928081825824796) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399365) (lf 126450683084876) (lf 14027399365) (lf 14027399365)) (node (lf 8523817079) (lf 8191264178321450680342) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768329) (lf 109960223178824) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347856932) (lf 819754093328646196) (lf 169328347856932) (lf 169328347856932)) (node (lf 1080978823360086160) (lf 1144046255204073568) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3293449) (lf 8191210143922015158310) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 702645109854011416) (lf 106113677893777) (lf 106113677893777)) (node (lf 12685058221) (lf 8486484158687564480566) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 5682263784414951669772) (lf 15369789635) (lf 15369789635))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 8486322024707295297670) (lf 9150611964845915668504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55530505183301) (lf 1080973869248512072) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 7674611227969055965204) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 98961147199499) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 8486529180390187106332) (lf 12819243183) (lf 12819243183)) (node (lf 1053955576127045770) (lf 1144046255204073548) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2039929) (lf 7305658338692754096160) (lf 2039929) (lf 2039929))) (node (node (lf 10268876937) (lf 6443073547) (lf 10268876937) (lf 10268876937)) (node (lf 11437260579116744491030) (lf 8855337974269622157364) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641470535) (lf 5682227753418909384712) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227925) (lf 7305793455477668479024) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 8486313005409049673752) (lf 11476967587) (lf 11476967587)) (node (lf 12819292335) (lf 9372026953419035902006) (lf 12819292335) (lf 12819292335)) (node (lf 129757741859012) (lf 828744804203675660) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 774704907479523466) (lf 774702707851493400) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101166882259080) (lf 8486313007608072929308) (lf 101166882259080) (lf 101166882259080)) (node (lf 56630687948871) (lf 1053952271081799752) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114652879) (lf 6493974572352735019030) (lf 17114652879) (lf 17114652879))) (node (node (lf 10537312403) (lf 100060658843659) (lf 10537312403) (lf 10537312403)) (node (lf 11216124835161333661712) (lf 8043645201829859950636) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6376005711) (lf 1144040757645852758) (lf 6376005711) (lf 6376005711)) (node (lf 17249067231) (lf 7674728328156437577760) (lf 17249067231) (lf 17249067231))) (node (node (lf 1286173) (lf 6443155467) (lf 1286173) (lf 1286173)) (node (lf 135802505322663) (lf 1080962874132316212) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107521051) (lf 6124994647185017716744) (lf 6107521051) (lf 6107521051)) (node (lf 3326235) (lf 936859785516154954) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 15369281699) (lf 900803494800850968) (lf 15369281699) (lf 15369281699)) (node (lf 141300197744817) (lf 1116998268757835840) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108012517094375590) (lf 828753600296828940) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433735) (lf 1116976279532273688) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899528773) (lf 119852807929932) (lf 4899528773) (lf 4899528773)) (node (lf 132507057660081) (lf 7674611229068567592982) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47830836387863) (lf 105558217064459) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607889) (lf 94564443144236) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192783) (lf 9150639022727563657306) (lf 62128917192783) (lf 62128917192783)) (node (lf 3187075) (lf 999900283352629284) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 1080983766665396314) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416639129) (lf 9150611980239078457396) (lf 12416639129) (lf 12416639129)) (node (lf 794653) (lf 8191075019440519381000) (lf 794653) (lf 794653)) (lf 3162411)))) (node (node (node (node (lf 548869) (lf 3408183) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 1035953267681312868) (lf 53328528777241) (lf 53328528777241)) (node (lf 104466222563498) (lf 1035927976699068470) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510338129) (lf 7305766411889671651336) (lf 6510338129) (lf 6510338129))) (node (node (lf 13490004101) (lf 3424627) (lf 13490004101) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 1143997876692238360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6644359235) (lf 9371972915721065496640) (lf 6644359235) (lf 6644359235)) (node (lf 130307900334283) (lf 7231817312605183361044) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 11879456905) (lf 94567060308012) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488486540) (lf 981870486714236956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936859236700815496) (lf 139646433230924) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523800679) (lf 828753601236353050) (lf 8523800679) (lf 8523800679))) (node (node (lf 1261025489527668744) (lf 109960491696200) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101716973740197) (lf 9150404814656219037748) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839151171) (lf 9371981942711529554020) (lf 5839151171) (lf 5839151171)) (node (lf 3244301) (lf 7305703380186586021930) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 105563922071704) (lf 8486204919017992585240) (lf 105563922071704) (lf 105563922071704)) (node (lf 35738356211759) (lf 1026920777310273590) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 6272559594774731063308) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589991) (lf 9371981900930087698456) (lf 12416589991) (lf 12416589991)) (node (lf 11953940561512800755716) (lf 109957605933128) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16175161551) (lf 891813891221798932) (lf 16175161551) (lf 16175161551))) (node (node (lf 14161207443) (lf 98965106982964) (lf 14161207443) (lf 14161207443)) (node (lf 1433771) (lf 8855473069064303984668) (lf 1433771) (lf 1433771)) (node (lf 44535388921925) (lf 1035947767908483158) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018041) (lf 7674611234566125731872) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416458905) (lf 125351037075467) (lf 12416458905) (lf 12416458905)) (node (lf 11437512784544503480342) (lf 981883680853688372) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248672326) (lf 6493884492663606050824) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227927) (lf 8191246178216592326704) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3260753) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 8412535036313332006936) (lf 12013854883) (lf 12013854883)) (node (lf 1144019871287656622) (lf 900825485033406528) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 129757741613220) (lf 6272586616372495335436) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 647185) (lf 900803497418096664) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 7379517370382741323804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768159698950) (lf 8486529204579442917448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992568866095278) (lf 7674566193072293806102) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 10537345173) (lf 981884780365135883) (lf 10537345173) (lf 10537345173)) (node (lf 12953460911) (lf 900814489917128748) (lf 12953460911) (lf 12953460911)) (node (lf 14027448523) (lf 1035947767908532314) (lf 14027448523) (lf 14027448523)) (node (lf 17114783935) (lf 8191246169420499304480) (lf 17114783935) (lf 17114783935))) (node (node (lf 18143888187405) (lf 126452897726550) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 8412697181293080428596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 7674521149379438624776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 7674737351848366751806) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 9371846792941266337816) (lf 12148121765) (lf 12148121765)) (node (lf 106115557105825) (lf 1026926274868330560) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121098343) (lf 882806691430170636) (lf 8121098343) (lf 8121098343))) (node (node (lf 1187857) (lf 900805696441352220) (lf 1187857) (lf 1187857)) (node (lf 1351104630041640972) (lf 900805692481929244) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 4899528713) (lf 128649974693964) (lf 4899528713) (lf 4899528713)) (node (lf 974899) (lf 882806692101259286) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 981890281211904064) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 8486484153190006341676) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192777) (lf 1035953265466703968) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293443) (lf 7674737337554715590692) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413179532) (lf 125351037239303) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115288703129) (lf 9371981916323250487348) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825498701915) (lf 828753600028393480) (lf 69825498701915) (lf 69825498701915)) (lf 3375405)))) (node (node (node (node (lf 548875) (lf 3244351) (lf 548875) (lf 548875)) (node (lf 53330676293657) (lf 1080990363466727526) (lf 53330676293657) (lf 53330676293657)) (node (lf 104465551409306) (lf 1144014369366573110) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457250336) (lf 7453367386077380771848) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 13490135177) (lf 3408249) (lf 13490135177) (lf 13490135177)) (node (lf 11745419427) (lf 1026904284635856920) (lf 11745419427) (lf 11745419427)) (node (lf 15235326147) (lf 9150666030031676768320) (lf 15235326147) (lf 15235326147)) (node (lf 15772246187) (lf 828750302298767380) (lf 15772246187) (lf 15772246187))) (node (node (lf 14027202705) (lf 94564442800139) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 981870487116922908) (lf 3288719403) (lf 3288719403)) (node (lf 99740291179273090748661770) (lf 1117018059967332428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986667575) (lf 936849887898239002) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 1117002667811340360) (lf 10268893333) (lf 10268893333)) (node (lf 846777897163571348) (lf 8412580087702768582708) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1728659) (lf 9372063007504822370404) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 7305793452179133595690) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 7084324427007554584600) (lf 2617548835) (lf 2617548835)) (node (lf 11732417495893667069982) (lf 1116992771199860790) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098442) (lf 98965106622475) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879620745) (lf 7084324429206577840156) (lf 11879620745) (lf 11879620745)) (node (lf 15369576645) (lf 1144024264971305032) (lf 15369576645) (lf 15369576645)) (node (lf 16175128751) (lf 7674728321559367811092) (lf 16175128751) (lf 16175128751))) (node (node (lf 1220629) (lf 1035926879402246196) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 9150666010240467468316) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 125351037239382) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941693) (lf 8191147090228696973344) (lf 1941693) (lf 1941693))) (node (node (lf 10404098780955983101962) (lf 131950455947340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015777091735) (lf 1053941275965358132) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040009) (lf 7674476113383164837896) (lf 2040009) (lf 2040009)) (node (lf 3408153) (lf 999903583229689918) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 864774697781821464) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926223028256) (lf 9371846814931498893376) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400238163494748198) (lf 7674539165976971395084) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 647215) (lf 981868290710913048) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 8412535038512355262492) (lf 129204227498147) (lf 129204227498147)) (node (lf 127007486173379) (lf 8855473093253559795784) (lf 127007486173379) (lf 127007486173379)) (node (lf 1974385) (lf 6272640665065582018582) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 1035927978913873974) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879686289) (lf 94564443062316) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 1144034160576036954) (lf 13893198023) (lf 13893198023)) (node (lf 17249067257) (lf 828753601907441700) (lf 17249067257) (lf 17249067257))) (node (node (lf 88521223397525) (lf 119855827910746) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653868811560468630) (lf 1026919677798645812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 7231817306008113594376) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227941) (lf 8191291225207982391364) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (node (lf 15369412773) (lf 1026904284635693080) (lf 15369412773) (lf 15369412773)) (node (lf 141300197630113) (lf 8412697187890150195264) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584129097) (lf 999900281742016524) (lf 7584129097) (lf 7584129097))) (node (node (lf 5435957261) (lf 85770967449628) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577771) (lf 8855337961075482624028) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416009) (lf 119853210615884) (lf 5436416009) (lf 5436416009)) (node (lf 2023651) (lf 7305766419586253045782) (lf 2023651) (lf 2023651))) (node (node (lf 819738705199775878) (lf 1026926274868150283) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148170915) (lf 1035922479141093420) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298487312) (lf 1144039658134208608) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3482023) (lf 828759099599880230) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 126452897726560) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280857) (lf 864791189114060854) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364451407) (lf 6494019600652427411464) (lf 69825364451407) (lf 69825364451407)) (lf 3178801)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 1144050653854679160) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1548445) (lf 1116992771199778870) (lf 1548445) (lf 1548445)) (node (lf 7181492323) (lf 8191246156226359771144) (lf 7181492323) (lf 7181492323))) (node (node (lf 221195) (lf 3506553) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 1116976278525444120) (lf 15503581351) (lf 15503581351)) (node (lf 14161633475) (lf 109957605851208) (lf 14161633475) (lf 14161633475)) (node (lf 15906726117) (lf 8191075026037589147668) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812111379) (lf 864790088797028363) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 1053928081825988636) (lf 4228243499) (lf 4228243499)) (node (lf 129206509461699) (lf 1144040757645852748) (lf 129206509461699) (lf 129206509461699)) (node (lf 17114783975) (lf 6272631663363885400096) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893321) (lf 119855827861580) (lf 10268893321) (lf 10268893321)) (node (lf 1499191) (lf 900818887292551220) (lf 1499191) (lf 1499191)) (node (lf 1728661) (lf 9372063008604333998182) (lf 1728661) (lf 1728661)) (node (lf 3293455) (lf 891813893100847152) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 7379508360984463310872) (lf 2886000675) (lf 2886000675)) (node (lf 12953575599) (lf 8855473083357955145782) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681093) (lf 8191020978444014092300) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 95118293049477) (lf 9060483083) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166882275492) (lf 810733699934355484) (lf 101166882275492) (lf 101166882275492)) (node (lf 1026930679425286276) (lf 9150566955237920948296) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772475599) (lf 6272586621870053474326) (lf 15772475599) (lf 15772475599))) (node (node (lf 10182728842672787832836) (lf 864791193073483830) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11215908654132681342992) (lf 819749695282135084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436448781) (lf 136347495694422) (lf 5436448781) (lf 5436448781)) (node (lf 210015244697662) (lf 936849888300892192) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 120407060603027) (lf 139647037456460) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841255) (lf 981883680853770292) (lf 105015642841255) (lf 105015642841255)) (node (lf 16644636824) (lf 7305577260705321746440) (lf 16644636824) (lf 16644636824)) (node (lf 3195163) (lf 999906881764573252) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275589) (lf 9150449835259330035736) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691389105) (lf 1026926274868248640) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577781959) (lf 7453205258689818394636) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433745) (lf 1026904287253135384) (lf 1433745) (lf 1433745)) (node (lf 8633859947400709554314) (lf 864776895462899740) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035941177416278150) (lf 9150639012831959007304) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175177905) (lf 7231871356900223533078) (lf 16175177905) (lf 16175177905))) (node (node (lf 6641530511650192507012) (lf 900825487650652224) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030833297) (lf 1080958476085723180) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695943) (lf 9371972930014716657754) (lf 1695943) (lf 1695943)) (node (lf 17249018049) (lf 7674611236765148987428) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914386186381) (lf 1026940571136852058) (lf 103914386186381) (lf 103914386186381)) (node (lf 136901614297269) (lf 1116991671688233012) (lf 136901614297269) (lf 136901614297269)) (node (lf 794715) (lf 7010483398720960593928) (lf 794715) (lf 794715)) (lf 3227943))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565637) (lf 1116976278525280280) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445602264933595480224) (lf 1026926274868412480) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1621361844068057160) (lf 7674737324360576057356) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 3288604689) (lf 1035913685262712860) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511141) (lf 981870486714155036) (lf 103915728511141) (lf 103915728511141)) (node (lf 110514274869385) (lf 1080983764853276748) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 7674728322658879438870) (lf 1859763) (lf 1859763))) (node (node (lf 100065692762246) (lf 1144019867529101376) (lf 100065692762246) (lf 100065692762246)) (node (lf 12282388627) (lf 1144008871808598060) (lf 12282388627) (lf 12282388627)) (node (lf 131955422773448) (lf 1080992560946430048) (lf 131955422773448) (lf 131955422773448)) (node (lf 3178761) (lf 891813892429758502) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 128652189450336) (lf 4228112407) (lf 4228112407)) (node (lf 9150449853405433594008) (lf 900819986133090358) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 105785658228184424664121374) (lf 7305703361494888349704) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309873))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 90117) (lf 90117)) (node (lf 53328528793625) (lf 139647037456480) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819259547) (lf 981884780365316150) (lf 12819259547) (lf 12819259547)) (node (lf 139652943790286) (lf 909828288926007304) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 9740205143287027277830) (lf 3539313) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 56628540137507) (lf 1035911484024733720) (lf 56628540137507) (lf 56628540137507)) (node (lf 5033730115) (lf 1144019866924875840) (lf 5033730115) (lf 5033730115)) (node (lf 1630361895557480490) (lf 828744804740546580) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456909) (lf 864785690750451723) (lf 11879456909) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 1080949679992700956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 128649974775884) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147495) (lf 7231844337501482516506) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 981894678989979720) (lf 18143619751945) (lf 18143619751945)) (node (lf 169328347856916) (lf 819754094670823476) (lf 169328347856916) (lf 169328347856916)) (node (lf 131955422724240) (lf 1144050653250650208) (lf 131955422724240) (lf 131955422724240)) (node (lf 3326217) (lf 7674737338654227218470) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 702645110525100056) (lf 106113677861009) (lf 106113677861009)) (node (lf 12685058205) (lf 8634058111277509328950) (lf 12685058205) (lf 12685058205)) (node (lf 15369789603) (lf 5903624713299868942348) (lf 15369789603) (lf 15369789603))) (node (node (lf 1400971) (lf 3359103) (lf 1400971) (lf 1400971)) (node (lf 11879637157) (lf 9371972893730832941080) (lf 11879637157) (lf 11879637157)) (node (lf 11953832472922519257092) (lf 1117002666804346952) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1080994218402152620) (lf 7674638249566820237332) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161191059) (lf 98965375254580) (lf 14161191059) (lf 14161191059)) (node (lf 1450159) (lf 8855464061865049227292) (lf 1450159) (lf 1450159)) (node (lf 1053962173398212746) (lf 1144050653250650188) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 25233924214) (lf 7674593220167616217120) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416393365) (lf 9328918604) (lf 12416393365) (lf 12416393365)) (node (lf 11437512784544503578662) (lf 9150485879449511854132) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641470487) (lf 5903588682303826657288) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277077) (lf 7674728336952530599984) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 9150395792063801491480) (lf 12013838499) (lf 12013838499)) (node (lf 17114325175) (lf 900825483691229248) (lf 17114325175) (lf 17114325175)) (node (lf 129757741858980) (lf 7231799293808627335180) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 774704907278172292) (lf 810731504870522904) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1400875) (lf 9150395794262824747036) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 1080973869248675912) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114652847) (lf 828750302432985110) (lf 17114652847) (lf 17114652847))) (node (node (lf 12147925139) (lf 100064618528822) (lf 12147925139) (lf 12147925139)) (node (lf 11879702701) (lf 864785692898099244) (lf 11879702701) (lf 11879702701)) (node (lf 5302214727) (lf 1144046255204073558) (lf 5302214727) (lf 5302214727)) (node (lf 17249067199) (lf 8191237162221244547104) (lf 17249067199) (lf 17249067199))) (node (node (lf 18143888236565) (lf 125353386082390) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322647) (lf 1116991671688151092) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 828744803935240200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490079) (lf 999910180299456586) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499043) (lf 8412616101106624823320) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744801) (lf 1144019866924712000) (lf 141300197744801) (lf 141300197744801)) (node (lf 7584145509) (lf 7305676342096147333132) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695879) (lf 1143997877296545816) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 8855301932278463594524) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 6443155532) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419117745) (lf 7305703369191469744150) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 47832447000599) (lf 105562445021248) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855301943827497320592) (lf 1026915279752052780) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750395977) (lf 9150666044325327929434) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195139) (lf 7305793448880598712356) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228692) (lf 1117012563415990362) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16711622839) (lf 9371972909123995729972) (lf 16711622839) (lf 16711622839)) (node (lf 630813) (lf 6272631650169745866760) (lf 630813) (lf 630813)) (lf 3195179)))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 53330676293661) (lf 1035953267949748324) (lf 53330676293661) (lf 53330676293661)) (node (lf 104466222563482) (lf 1053942375476985910) (lf 104466222563482) (lf 104466222563482)) (node (lf 6510338081) (lf 7674701293364533772296) (lf 6510338081) (lf 6510338081))) (node (node (lf 10268844169) (lf 3539315) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 981868288093667352) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13356277955) (lf 9150620994035402981440) (lf 13356277955) (lf 13356277955)) (node (lf 130307900137643) (lf 7305604288900155785236) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14026940553) (lf 94563100622859) (lf 14026940553) (lf 14026940553)) (node (lf 8707709974640019669132) (lf 85768350122012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1035953265466703948) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 7453250302382673575962) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954929301) (lf 1026930675263766600) (lf 88520954929301) (lf 88520954929301)) (node (lf 99517816152213) (lf 7379562419573154644020) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151123) (lf 9150639028225121796196) (lf 5839151123) (lf 5839151123)) (node (lf 3260685) (lf 7674638261661448142890) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 105563922071696) (lf 8855139800492854706200) (lf 105563922071696) (lf 105563922071696)) (node (lf 35738356211743) (lf 1035927976699232310) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772442819) (lf 6493920523659648335884) (lf 15772442819) (lf 15772442819))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 9150638986443679940632) (lf 11879637129) (lf 11879637129)) (node (lf 13490495683) (lf 1026930672914841672) (lf 13490495683) (lf 13490495683)) (node (lf 16175161519) (lf 936849887495585812) (lf 16175161519) (lf 16175161519))) (node (node (lf 12013756563) (lf 98962489376779) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 9150620974244193681436) (lf 12819226791) (lf 12819226791)) (node (lf 5436448843) (lf 1080983764853276758) (lf 5436448843) (lf 5436448843)) (node (lf 140754200477880) (lf 8191120068630932701216) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12416393353) (lf 125353654517836) (lf 12416393353) (lf 12416393353)) (node (lf 105015777091763) (lf 98962489573428) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104422856248672278) (lf 7231754255613330292744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277079) (lf 8191291214212866113584) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 8486322012608304431128) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 8412616123096857378880) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7231817308207136849932) (lf 1892455) (lf 1892455))) (node (node (lf 385031) (lf 83571944030232) (lf 385031) (lf 385031)) (node (lf 10994736874783047434250) (lf 819740899189112860) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113812943986883) (lf 8855464086054305038408) (lf 113812943986883) (lf 113812943986883)) (node (lf 1144046262452601006) (lf 8191075027137100775446) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 99516071190661) (lf 100064618610742) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686383) (lf 9371846803936382615596) (lf 16174686383) (lf 16174686383)) (node (lf 14027448519) (lf 1053962166686449754) (lf 14027448519) (lf 14027448519)) (node (lf 140204310257855) (lf 7674755349754201849888) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214830101) (lf 131950455947350) (lf 2214830101) (lf 2214830101)) (node (lf 9076653869361651925142) (lf 8486484157588052852788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 8191029983444245594120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 8191291221909447508030) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 83568655695896) (lf 11611185285) (lf 11611185285)) (node (lf 106115288670369) (lf 1053947873035206720) (lf 106115288670369) (lf 106115288670369)) (node (lf 7584145481) (lf 891813890684928012) (lf 7584145481) (lf 7584145481))) (node (node (lf 1140957193) (lf 85770967285788) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510409228) (lf 8043681221830785957916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436416069) (lf 131948912230476) (lf 5436416069) (lf 5436416069)) (node (lf 811091) (lf 891813891356016662) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 105562176749632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 8634058105779951190060) (lf 3557187603) (lf 3557187603)) (node (lf 53331750363153) (lf 1053967664244621408) (lf 53331750363153) (lf 53331750363153)) (node (lf 3318163) (lf 8191246171619522560036) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 125353386082400) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 9150666023434607001652) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034719) (lf 7231871349203642138632) (lf 53332690034719) (lf 53332690034719)) (lf 3391789)))) (node (node (node (node (lf 286739) (lf 3277119) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 1117019160485757030) (lf 53330676293649) (lf 53330676293649)) (node (lf 1581245) (lf 981884780365398070) (lf 1581245) (lf 1581245)) (node (lf 1859683) (lf 7674728314962298044424) (lf 1859683) (lf 1859683))) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282290339) (lf 1035911484024815640) (lf 12282290339) (lf 12282290339)) (node (lf 13624729795) (lf 9372026958916594040896) (lf 13624729795) (lf 13624729795)) (node (lf 129207851638955) (lf 7231844334202947633172) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7674638256168252833928) (lf 1116987274648551468) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 9150566931048665137180) (lf 3288719399) (lf 3288719399)) (node (lf 99740291233317385855918090) (lf 1144039658134208588) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114800375) (lf 999900282681540634) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954929289) (lf 1144024265575612488) (lf 88520954929289) (lf 88520954929289)) (node (lf 828761849185206420) (lf 8486367063997741006900) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569923) (lf 9150639029324633423974) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 7674737340853250474026) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 774702703892070424) (lf 2885984291) (lf 2885984291)) (node (lf 11732696719620923834398) (lf 1144014369366736950) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6778806309) (lf 7305577262904345001996) (lf 6778806309) (lf 6778806309))) (node (node (lf 81000834017453136196747268) (lf 109960223064075) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416491657) (lf 7379472334386467536924) (lf 12416491657) (lf 12416491657)) (node (lf 13490495621) (lf 981894676372734024) (lf 13490495621) (lf 13490495621)) (node (lf 17114734799) (lf 7674737328758622568468) (lf 17114734799) (lf 17114734799))) (node (node (lf 29138736029715) (lf 1080962875676033076) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622125) (lf 810742496027377708) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167996941) (lf 126450683084886) (lf 5167996941) (lf 5167996941)) (node (lf 17181802684) (lf 855785095008075808) (lf 17181802684) (lf 17181802684))) (node (node (lf 85232590831888008332066826) (lf 131948912148491) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505339063) (lf 1080962874132234292) (lf 135802505339063) (lf 135802505339063)) (node (lf 1646745) (lf 5682263782215928414216) (lf 1646745) (lf 1646745)) (node (lf 3424537) (lf 891820490707484740) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 8412580072309605793816) (lf 1351717) (lf 1351717)) (node (lf 175926222913568) (lf 105558888251456) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007367) (lf 828750301761896460) (lf 15504007367) (lf 15504007367))) (node (node (lf 81605370723245044590002182) (lf 83571944194072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15772000427) (lf 9150404801462079504412) (lf 15772000427) (lf 15772000427)) (node (lf 927851487757353094) (lf 9150620998433449492552) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7583965233) (lf 6494001593950499291158) (lf 7583965233) (lf 7583965233))) (node (node (lf 10537312389) (lf 1080963973643681803) (lf 10537312389) (lf 10537312389)) (node (lf 16174686381) (lf 1026915279751970860) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 8486529214475047567450) (lf 14966972619) (lf 14966972619)) (node (lf 17249067249) (lf 7010528450110397169700) (lf 17249067249) (lf 17249067249))) (node (node (lf 88521223397517) (lf 119853210615819) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288719541) (lf 1035926877187604532) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060489179290) (lf 7674539163777948139528) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309861) (lf 8191291226307494019142) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 1035911484024651800) (lf 15369281669) (lf 15369281669)) (node (lf 7121298999747529801888) (lf 8486484164185122619456) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121000009) (lf 7305793435686459179020) (lf 8121000009) (lf 8121000009))) (node (node (lf 2214731785) (lf 85768349646859) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 9150485866255372320796) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101424440460528091144) (lf 1026940568519524428) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2023635) (lf 8191210135125922136086) (lf 2023635) (lf 2023635))) (node (node (lf 83573018345606) (lf 1035933476472012864) (lf 83573018345606) (lf 83573018345606)) (node (lf 12148170899) (lf 1053936877919010860) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298454544) (lf 1080990361923141728) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3514795) (lf 7305703377987562766374) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 126450683084811) (lf 2080595991) (lf 2080595991)) (node (lf 12953526425) (lf 8412580088802280210486) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451359) (lf 7231889363602151653384) (lf 69825364451359) (lf 69825364451359)) (lf 3211569)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 6346382606463792283672) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953559221) (lf 1144014369366655030) (lf 12953559221) (lf 12953559221)) (node (lf 7181459523) (lf 7674755336560062316552) (lf 7181459523) (lf 7181459523))) (node (node (lf 352267) (lf 3539321) (lf 352267) (lf 352267)) (node (lf 15503646887) (lf 1143997876692320280) (lf 15503646887) (lf 15503646887)) (node (lf 15235375299) (lf 1026930672914759752) (lf 15235375299) (lf 15235375299)) (node (lf 15906726061) (lf 7674584206371291693076) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 900818890580885556) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 1080949679992864796) (lf 4228243495) (lf 4228243495)) (node (lf 129207314800843) (lf 1080992560946430028) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114783927) (lf 7305649331493499338784) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393367) (lf 119852807847947) (lf 12416393367) (lf 12416393367)) (node (lf 34638307680295) (lf 900818887963639860) (lf 34638307680295) (lf 34638307680295)) (node (lf 14161584277) (lf 9150666053121420951658) (lf 14161584277) (lf 14161584277)) (node (lf 3326223) (lf 936849889374634032) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 810731500911099928) (lf 3422871587) (lf 3422871587)) (node (lf 17114341567) (lf 9150620988537844842550) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 5682272791614206427148) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 6346382602072256233604) (lf 136348502523915) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768164659336) (lf 810733700605444124) (lf 96768164659336) (lf 96768164659336)) (node (lf 1630279) (lf 9371927884122838220872) (lf 1630279) (lf 1630279)) (node (lf 15772475567) (lf 6051252714582900473878) (lf 15772475567) (lf 15772475567))) (node (node (lf 10182836931262867980292) (lf 864791188308672523) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11216124826914795126800) (lf 8043600165833586163756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1695823) (lf 139646433230934) (lf 1695823) (lf 1695823)) (node (lf 1720444884563509310) (lf 999900283084193824) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14698127515) (lf 139646433067019) (lf 14698127515) (lf 14698127515)) (node (lf 105015642841239) (lf 98962489655348) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 7674512142180183867400) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 909835988728627270) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 9371810764144247308312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389089) (lf 1035933474257207360) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577781927) (lf 7674566187574735667212) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695889) (lf 1035911486239457304) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 864776896133988380) (lf 1417261) (lf 1417261)) (node (lf 1035941177349128326) (lf 9150666034429723279432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17248952529) (lf 7305658333195195957270) (lf 17248952529) (lf 17248952529))) (node (node (lf 1237015) (lf 900825483422728203) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 1116987273641558060) (lf 12953460881) (lf 12953460881)) (node (lf 1827023) (lf 8634112174264247173210) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 7231916400593078714404) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223348365) (lf 1035947770123173978) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526455) (lf 1144013269855109172) (lf 12953526455) (lf 12953526455)) (node (lf 745549) (lf 7231844327605877866504) (lf 745549) (lf 745549)) (lf 3260711))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 1143997876692156440) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933327044768) (lf 1035933474257371200) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1925227) (lf 8191246158425383026700) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 1080949681536499740) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 85768350040092) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399367) (lf 1117012562409111628) (lf 14027399367) (lf 14027399367)) (node (lf 1728691) (lf 7674737329858134196246) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 109960223096904) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 8486529189186280128556) (lf 1466531) (lf 1466531)) (node (lf 114912791167120) (lf 1117021358502264928) (lf 114912791167120) (lf 114912791167120)) (node (lf 3211529) (lf 909828290939273254) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 131950455947360) (lf 6375596055) (lf 6375596055)) (node (lf 12819341483) (lf 900819987475267638) (lf 12819341483) (lf 12819341483)) (node (lf 105785658223678075989245982) (lf 7674638242969750470664) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3375413))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 53330676293663) (lf 139646433230859) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819194011) (lf 100062001201206) (lf 12819194011) (lf 12819194011)) (node (lf 17047478478) (lf 936849886690279432) (lf 17047478478) (lf 17047478478))) (node (node (lf 9731907717) (lf 3359091) (lf 9731907717) (lf 9731907717)) (node (lf 56628540203047) (lf 1080947480969527320) (lf 56628540203047) (lf 56628540203047)) (node (lf 5033746499) (lf 8486529200181396406336) (lf 5033746499) (lf 5033746499)) (node (lf 15906726091) (lf 7674521155976508391444) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026940557) (lf 900814492534374444) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486564) (lf 1116978477548535836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490495625) (lf 131948912312396) (lf 13490495625) (lf 13490495625)) (node (lf 8121147479) (lf 7305631313796454940698) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261025489527685140) (lf 109960223260744) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1387137825643986964) (lf 8412535051706494795828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728595) (lf 8855473108646722584676) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 8191291208715307974694) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 864779649611399312) (lf 702645111196188696) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12684992669) (lf 8855419040162426601526) (lf 12684992669) (lf 12684992669)) (node (lf 15772475619) (lf 6051198665889813790732) (lf 15772475619) (lf 15772475619))) (node (node (lf 1663115) (lf 3383707) (lf 1663115) (lf 1663115)) (node (lf 12416508069) (lf 8855473066865280729112) (lf 12416508069) (lf 12416508069)) (node (lf 97926681079912863791333380) (lf 1144024264971223112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175161575) (lf 855785094202769428) (lf 16175161575) (lf 16175161575))) (node (node (lf 10403111059) (lf 98965106901044) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 9150611967044938924060) (lf 11745452199) (lf 11745452199)) (node (lf 1053962173196812426) (lf 119853210615894) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17249018103) (lf 8191102054232423186464) (lf 17249018103) (lf 17249018103))) (node (node (lf 101715631349897) (lf 125351037075463) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437512784544503578646) (lf 9371846808334429126708) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 47834326425623) (lf 6051162634893771505672) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 8191237171017337569328) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 819738700165857304) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 900825484362317888) (lf 17114325167) (lf 17114325167)) (node (lf 125909249589412) (lf 7453160222693544607756) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 253969) (lf 819738704125280280) (lf 253969) (lf 253969)) (node (lf 58826892337187) (lf 9371756723147742019612) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217785703672605851654) (lf 1117002666804510792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144046262452797646) (lf 7010483406417541988374) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 86321931657349) (lf 100061329932299) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783085) (lf 9150449846254446313516) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 1144050653250650198) (lf 6375989323) (lf 6375989323)) (node (lf 141304358756543) (lf 7453376406470775062560) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 18143888236557) (lf 125351037157387) (lf 18143888236557) (lf 18143888236557)) (node (lf 135801968320663) (lf 1144013269855027252) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287405265141786) (lf 7010438362724686807048) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178785) (lf 999913478834339920) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 8486403077401597247512) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557171377) (lf 981890277923536960) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121016421) (lf 7453250294686092181516) (lf 8121016421) (lf 8121016421))) (node (node (lf 1695919) (lf 810733703893778460) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458404) (lf 9150449837458353291292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436416071) (lf 125351037157452) (lf 5436416071) (lf 5436416071)) (node (lf 1153054011597390000) (lf 8191147084731138834454) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 47832446984211) (lf 105562176667712) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466419) (lf 981879283209945132) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 9372026973210245202010) (lf 62127843418185) (lf 62127843418185)) (node (lf 3252619) (lf 7674728330355460833316) (lf 3252619) (lf 3252619))) (node (node (lf 846764701413228684) (lf 1117012563684425818) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 136901614297241) (lf 8855473082258443518004) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 6493992579054663139336) (lf 1826911) (lf 1826911)) (lf 3244331)))) (node (node (node (node (lf 155659) (lf 3522871) (lf 155659) (lf 155659)) (node (lf 35736342700049) (lf 1080989263955099748) (lf 35736342700049) (lf 35736342700049)) (node (lf 104466222497946) (lf 1080963973643862070) (lf 104466222497946) (lf 104466222497946)) (node (lf 53332689952801) (lf 8191210127429340741640) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 10847144912193109417990) (lf 9150566928849641881624) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13624713411) (lf 9371981922920320254016) (lf 13624713411) (lf 13624713411)) (node (lf 15772442827) (lf 7674539170375017906196) (lf 15772442827) (lf 15772442827))) (node (node (lf 11879587985) (lf 94567328743468) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488437388) (lf 1080949679992782876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 58829979623499) (lf 1053967664244621388) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800631) (lf 882806692369694746) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 1035937874518523976) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 864790089602433076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794259) (lf 9150666049822886068324) (lf 1794259) (lf 1794259)) (node (lf 3293453) (lf 891813892698193962) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 105563922038928) (lf 9150287705672744402968) (lf 105563922038928) (lf 105563922038928)) (node (lf 69823350956087) (lf 1053942375477149750) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442787) (lf 828743704692031500) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 9150666008041444212760) (lf 12416508041) (lf 12416508041)) (node (lf 125907571876035) (lf 1035937872303800392) (lf 125907571876035) (lf 125907571876035)) (node (lf 17114734823) (lf 999900282278887444) (lf 17114734823) (lf 17114734823))) (node (node (lf 14161240211) (lf 98965375418420) (lf 14161240211) (lf 14161240211)) (node (lf 1433767) (lf 9371981903129110954012) (lf 1433767) (lf 1433767)) (node (lf 44535388921869) (lf 1117012562409111638) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105581) (lf 7305703374689027883040) (lf 2105581) (lf 2105581))) (node (node (lf 6789122479188201341064) (lf 126450682920971) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107957927) (lf 1026919677798481972) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419007622332438) (lf 7305541231908302716936) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293463) (lf 891817192172601406) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 864774696439644184) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 8486403099391829803072) (lf 35738356162593) (lf 35738356162593)) (node (lf 6912794663) (lf 7305604284502109274124) (lf 6912794663) (lf 6912794663))) (node (node (lf 385055) (lf 83567984181259) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 819740899860201500) (lf 11745468587) (lf 11745468587)) (node (lf 127007083520195) (lf 9150611991234194735176) (lf 127007083520195) (lf 127007083520195)) (node (lf 1144046262184165550) (lf 6272631657866327261206) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 10268876933) (lf 100062001020939) (lf 10268876933) (lf 10268876933)) (node (lf 132504104607919) (lf 94563771973676) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966989007) (lf 1080983764853325914) (lf 14966989007) (lf 14966989007)) (node (lf 17114587327) (lf 8191291205416773091360) (lf 17114587327) (lf 17114587327))) (node (node (lf 2214830093) (lf 136348502523990) (lf 2214830093) (lf 2214830093)) (node (lf 9076626847213796245654) (lf 8855419039062914973748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 5903651732698609958920) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326241) (lf 7674737355146901635140) (lf 3326241) (lf 3326241)))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 981868287690899480) (lf 15369347237) (lf 15369347237)) (node (lf 141300197695665) (lf 1116998268757917760) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121016393) (lf 909828289194442764) (lf 8121016393) (lf 8121016393))) (node (node (lf 2214731789) (lf 85767007469579) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 900805693824106524) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 136347495612492) (lf 44535120437257) (lf 44535120437257)) (node (lf 679987) (lf 936849887629803542) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279781031942) (lf 105559559241739) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 8855419034664868462636) (lf 12282405043) (lf 12282405043)) (node (lf 101553310987325458780586000) (lf 1080989262411497568) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326211) (lf 8191291207615796346916) (lf 3326211) (lf 3326211))) (node (node (lf 2214846487) (lf 125351037239307) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 9372026952319524274228) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 7305658325498614562824) (lf 69825498701911) (lf 69825498701911)) (lf 3440941)))) (node (node (node (node (lf 548883) (lf 3309887) (lf 548883) (lf 548883)) (node (lf 87045020344130017658339344) (lf 1144040758250029158) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1548469) (lf 100062001283126) (lf 1548469) (lf 1548469)) (node (lf 6913040483) (lf 8191237149027105013768) (lf 6913040483) (lf 6913040483))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 15503515811) (lf 1053925882802733080) (lf 15503515811) (lf 15503515811)) (node (lf 14161600707) (lf 109956934762568) (lf 14161600707) (lf 14161600707)) (node (lf 1062978719843958954) (lf 7305631310497920057364) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1204243) (lf 819754097288069172) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 1026906483659112476) (lf 4228259887) (lf 4228259887)) (node (lf 99740291233317385788735498) (lf 1080990361923141708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 7674728324857902694426) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715631349911) (lf 9060401228) (lf 101715631349911) (lf 101715631349911)) (node (lf 846776247694688404) (lf 8855301945472603127860) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14698569875) (lf 9150666050922397696102) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 8191246174918057443370) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 3422855203) (lf 8043555118842196099096) (lf 3422855203) (lf 3422855203)) (node (lf 96114251527134608588390430) (lf 9150611981338590085174) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778560549) (lf 7453151215494289850380) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 9060319243) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416589961) (lf 774704902915325980) (lf 12416589961) (lf 12416589961)) (node (lf 125907571875973) (lf 8486484168583169130568) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114734767) (lf 7674755343157132083220) (lf 17114734767) (lf 17114734767))) (node (node (lf 29139004497941) (lf 1116991672695062580) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605713) (lf 8043591158634331406380) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448837) (lf 128649974775894) (lf 5436448837) (lf 5436448837)) (node (lf 2089087) (lf 882806692772347936) (lf 2089087) (lf 2089087))) (node (node (lf 10404368998033136959498) (lf 136348502523980) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101717107859607) (lf 1116991671688069172) (lf 101717107859607) (lf 101717107859607)) (node (lf 2039961) (lf 5903624711100845686792) (lf 2039961) (lf 2039961)) (node (lf 3490073) (lf 909834889216999492) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 8486367048604578218008) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421881) (lf 981890277923455040) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007335) (lf 7231844329804901122060) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187979) (lf 83569326358539) (lf 1187979) (lf 1187979)) (node (lf 15772016811) (lf 9371765730346996776988) (lf 15772016811) (lf 15772016811)) (node (lf 8486430125394151096454) (lf 9371981927318366765128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 202317723467824) (lf 828753600967917590) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12147990677) (lf 1116992772206690358) (lf 12147990677) (lf 12147990677)) (node (lf 106114751766673) (lf 1035922479140929580) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695947) (lf 8855464095949909688410) (lf 1695947) (lf 1695947)) (node (lf 17249067201) (lf 7231889378995314442276) (lf 17249067201) (lf 17249067201))) (node (node (lf 103914654638235) (lf 119856096346202) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416639157) (lf 1053941275965521972) (lf 12416639157) (lf 12416639157)) (node (lf 120410617757850) (lf 6125039683181291503624) (lf 120410617757850) (lf 120410617757850)) (lf 3162407))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (node (lf 99517413499013) (lf 1053925882802569240) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 8855419045659984740416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121098313) (lf 7674728317161321299980) (lf 8121098313) (lf 8121098313))) (node (node (lf 3288473609) (lf 85771235885084) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125925) (lf 9371846795140289593372) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 1035947767908483148) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023603) (lf 7305793441184017317910) (lf 2023603) (lf 2023603))) (node (node (lf 819738705199775878) (lf 1080969472745799744) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1499315) (lf 1080958476085887020) (lf 1499315) (lf 1499315)) (node (lf 132505178595529) (lf 1117019159478976608) (lf 132505178595529) (lf 132505178595529)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 128651921014880) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 9150449851752004452406) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418639) (lf 7305676339897124077576) (lf 69825364418639) (lf 69825364418639)) (lf 3244337)))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1138821) (lf 1138821)) (node (lf 88521223381137) (lf 6715317487938654404632) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953559213) (lf 981884780768084022) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 8191291192222633558024) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 3187075) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 8486529178191163850776) (lf 127005875298467) (lf 127005875298467)) (node (lf 8338874188302428700867) (lf 1035937872303718472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 828753600833699860) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 900818890849321012) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 1116978477548699676) (lf 11879702699) (lf 11879702699)) (node (lf 129207314768067) (lf 1117021358502264908) (lf 129207314768067) (lf 129207314768067)) (node (lf 16577781943) (lf 7674584212968361459744) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954912905) (lf 119856096297036) (lf 88520954912905) (lf 88520954912905)) (node (lf 30239992635415) (lf 8412616116499787612212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1613973) (lf 9372063014101892137072) (lf 1613973) (lf 1613973)) (node (lf 3178773) (lf 999900284157935664) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 6644097059) (lf 810731502253277208) (lf 6644097059) (lf 6644097059)) (node (lf 106115691372719) (lf 9371981917422762115126) (lf 106115691372719) (lf 106115691372719)) (node (lf 125909316706469) (lf 5903633720499123699724) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 702640716170477700) (lf 139647037456395) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101166211170440) (lf 810733701276532764) (lf 101166211170440) (lf 101166211170440)) (node (lf 56630687899719) (lf 1026930672914923592) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114685647) (lf 6125039690877872898070) (lf 17114685647) (lf 17114685647))) (node (node (lf 10268876947) (lf 900819990092513334) (lf 10268876947) (lf 10268876947)) (node (lf 91882494649641645491191824) (lf 819749696624312364) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5436465227) (lf 1035953265466703958) (lf 5436465227) (lf 5436465227)) (node (lf 210015244501054) (lf 8191210140623480274976) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 14698111123) (lf 119855827861590) (lf 14698111123) (lf 14698111123)) (node (lf 100617327796375) (lf 1026919677798563892) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087635) (lf 8191020976244990836744) (lf 6376087635) (lf 6376087635)) (node (lf 3277083) (lf 936857586492899398) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 11611185315) (lf 900803493458673688) (lf 11611185315) (lf 11611185315)) (node (lf 141300197744825) (lf 1053947873035124800) (lf 141300197744825) (lf 141300197744825)) (node (lf 15503777959) (lf 8191075021639542636556) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433739) (lf 1053925884748972056) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 864776896805077020) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 9372026963314640552008) (lf 1646665) (lf 1646665)) (node (lf 17248952497) (lf 7674593214670058078230) (lf 17248952497) (lf 17248952497))) (node (node (lf 47830433718291) (lf 105558217064455) (lf 47830433718291) (lf 47830433718291)) (node (lf 16174817457) (lf 1144008871808434220) (lf 16174817457) (lf 16174817457)) (node (lf 1712209) (lf 8855473103149164445786) (lf 1712209) (lf 1712209)) (node (lf 1157564758855909568) (lf 7305703376888051138596) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 103914654638229) (lf 1053962168632688730) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288719513) (lf 8486529193584326639668) (lf 106115288719513) (lf 106115288719513)) (node (lf 745501) (lf 7305631303900850290696) (lf 745501) (lf 745501)) (lf 3309863))) (node (node (node (lf 79791760533807327459983364) (lf 3408241) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 981868287690981400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602263833815416992) (lf 1053947873035288640) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 199018786078794) (lf 8191264172823892541452) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 5436219409) (lf 1116978478555529244) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577741) (lf 1026906483658948636) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614601) (lf 1144034160575987788) (lf 114912455614601) (lf 114912455614601)) (node (lf 135255098540210) (lf 8191246163922941165590) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619768341) (lf 109956263641099) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466515) (lf 9150611975841031946284) (lf 1466515) (lf 1466515)) (node (lf 1080978823360086160) (lf 1144042956669141088) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3227913) (lf 936849888703545382) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 131948912312331) (lf 6375858207) (lf 6375858207)) (node (lf 12685041819) (lf 8412616117599299239990) (lf 12685041819) (lf 12685041819)) (node (lf 140202699612367) (lf 855785093397463048) (lf 140202699612367) (lf 140202699612367)) (lf 3391797))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 139647305891936) (lf 35736342732825) (lf 35736342732825)) (node (lf 12013887643) (lf 1026920777310109750) (lf 12013887643) (lf 12013887643)) (node (lf 139652943790286) (lf 999900281473581064) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 10268778629) (lf 3391859) (lf 10268778629) (lf 10268778629)) (node (lf 10846928735012479320070) (lf 1116976278525362200) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5570617411) (lf 9150611986836148224064) (lf 5570617411) (lf 5570617411)) (node (lf 15906726059) (lf 8191029990041315360788) (lf 15906726059) (lf 15906726059))) (node (node (lf 10805715081) (lf 94563100622855) (lf 10805715081) (lf 10805715081)) (node (lf 8707655931444491223180) (lf 1144000075715411996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399305) (lf 136347495694412) (lf 14027399305) (lf 14027399305)) (node (lf 8121147447) (lf 7674566195271317061658) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261025489527685128) (lf 109957605818379) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 169328347742228) (lf 8486322028001467220020) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107619411) (lf 9150621013826612281444) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 7231916403891613597738) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 88521156264080) (lf 8412417942723020161048) (lf 88521156264080) (lf 88521156264080)) (node (lf 1564735) (lf 9150566945342316298294) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 6124985642184786214924) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 9150620972045170425880) (lf 11208532105) (lf 11208532105)) (node (lf 11953940559313576148996) (lf 981894675970048072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114734827) (lf 882806691967041556) (lf 17114734827) (lf 17114734827))) (node (node (lf 12013723795) (lf 981883683873701940) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 9371972895929856196636) (lf 12819226795) (lf 12819226795)) (node (lf 8634058124478159274122) (lf 1026940568519524438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130745) (lf 7305676353091263610912) (lf 16712130745) (lf 16712130745))) (node (node (lf 10805780617) (lf 125353386082380) (lf 10805780617) (lf 10805780617)) (node (lf 11437512780695877238806) (lf 98961818484788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 6272523563778688778248) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 7674737344151785357360) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 819738701508034584) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833775) (lf 8043681241621995257920) (lf 140200551833775) (lf 140200551833775)) (node (lf 1062975421309026468) (lf 7674521151578461880332) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 385041) (lf 864774700399067160) (lf 385041) (lf 385041)) (node (lf 10994466657705893576714) (lf 7084369465202851627036) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 98531217821735768226848774) (lf 1144024264971386952) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144046262452797614) (lf 7305631311597431685142) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 99516339658901) (lf 981884783385329718) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 900814488574951468) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 1026940568519573594) (lf 6375989319) (lf 6375989319)) (node (lf 17114783967) (lf 7674737335355692335136) (lf 17114783967) (lf 17114783967))) (node (node (lf 15944730714125) (lf 125353654517846) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010591510958326464662) (lf 981883681256456244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 7305586267904576503816) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 8191237178713918963774) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73735) (lf 3424613) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 8855337958876459368472) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557171361) (lf 105559559422016) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040457) (lf 7305703363693911605260) (lf 6913040457) (lf 6913040457))) (node (node (lf 927837190414745734) (lf 819740903148535836) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1351106279510458380) (lf 9371810766343270563868) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535120453641) (lf 126450683002956) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 855785094336987158) (lf 974947) (lf 974947))) (node (node (lf 47832447049751) (lf 981890277923356683) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421747) (lf 8412697176895033917484) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 9372063002007264231514) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260675) (lf 8191237164420267802660) (lf 3260675) (lf 3260675))) (node (node (lf 846763051944411276) (lf 1144034161180262490) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526453) (lf 9150620987438333214772) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 8191093033839028895752) (lf 53332690034775) (lf 53332690034775)) (lf 3309867)))) (node (node (node (node (lf 286731) (lf 3162431) (lf 286731) (lf 286731)) (node (lf 53328528744465) (lf 1117018060974129252) (lf 53328528744465) (lf 53328528744465)) (node (lf 103366039781530) (lf 1116992771199696950) (lf 103366039781530) (lf 103366039781530)) (node (lf 6510223393) (lf 7305793433487435923464) (lf 6510223393) (lf 6510223393))) (node (node (lf 13490069641) (lf 3375481) (lf 13490069641) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 9371927857734559154200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161584323) (lf 9150639008433912496192) (lf 14161584323) (lf 14161584323)) (node (lf 15772442795) (lf 6125039689778361270292) (lf 15772442795) (lf 15772442795))) (node (node (lf 14027071633) (lf 981879286095626284) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 1144000075715493916) (lf 1433647) (lf 1433647)) (node (lf 99739700883462732043010058) (lf 1080989262411497548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798679) (lf 891813891624452122) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094462613) (lf 1080973870792310856) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163571364) (lf 864790090944610356) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1728707) (lf 9372026978707803340900) (lf 1728707) (lf 1728707)) (node (lf 3326221) (lf 999900283755282474) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 9371648634557661675544) (lf 1335331) (lf 1335331)) (node (lf 69823350956063) (lf 1080963973644025910) (lf 69823350956063) (lf 69823350956063)) (node (lf 8634112179769926238370) (lf 7010429357724455305228) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 9372026936926361485336) (lf 12416589989) (lf 12416589989)) (node (lf 15369543875) (lf 1080973869248593992) (lf 15369543875) (lf 15369543875)) (node (lf 16175128783) (lf 7674701299961603538964) (lf 16175128783) (lf 16175128783))) (node (node (lf 7748434236364146507923) (lf 1026919680147488820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564847) (lf 9150638988642703196188) (lf 1564847) (lf 1564847)) (node (lf 5167996997) (lf 1144034160575987798) (lf 5167996997) (lf 5167996997)) (node (lf 2105533) (lf 7674638256163890004000) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 128649974611979) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 1035926877187440692) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248573974) (lf 7453115184498247565320) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326231) (lf 936853188446388286) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 864774697110732824) (lf 15235113123) (lf 15235113123)) (node (lf 175926223028272) (lf 9150485886046581620800) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 7453178237092054122508) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647199) (lf 83571944112152) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 819740900531290140) (lf 11611234467) (lf 11611234467)) (node (lf 127007486189767) (lf 9371972920119112007752) (lf 127007486189767) (lf 127007486189767)) (node (lf 1144042963649282222) (lf 7674584207470803320854) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 12147957909) (lf 1026920777309929483) (lf 12147957909) (lf 12147957909)) (node (lf 12953460909) (lf 981879282807177260) (lf 12953460909) (lf 12953460909)) (node (lf 1712335) (lf 1117012562409160794) (lf 1712335) (lf 1712335)) (node (lf 1153061708849987774) (lf 6272640672762163413028) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1946329101) (lf 139647037456470) (lf 1946329101) (lf 1946329101)) (node (lf 9076653869361651826838) (lf 9371927873127721943092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 828747002958528520) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195173) (lf 7674755369545411149892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122439) (lf 3342697) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 83569326784536) (lf 12148056197) (lf 12148056197)) (node (lf 141300197695649) (lf 981890278326222912) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121098341) (lf 936849886958714892) (lf 8121098341) (lf 8121098341))) (node (node (lf 3288473613) (lf 85770967367708) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 8486403079600620503068) (lf 97318390292621) (lf 97318390292621)) (node (lf 4899512329) (lf 139646433149004) (lf 4899512329) (lf 4899512329)) (node (lf 1666396739890462770) (lf 999900282413105174) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 100615582834835) (lf 1026926277217255488) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482931) (lf 9150566939844758159404) (lf 1482931) (lf 1482931)) (node (lf 101553901283135817486237712) (lf 1117018059967332448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3449251) (lf 828755801064947750) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 125353654517856) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 9372062981116543303732) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 7674593206973476683784) (lf 69825364451415) (lf 69825364451415)) (lf 3457325)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 87046200935750735069642768) (lf 1117024658043895920) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1548461) (lf 1053942375477067830) (lf 1548461) (lf 1548461)) (node (lf 7181475939) (lf 7674737322161552801800) (lf 7181475939) (lf 7181475939))) (node (node (lf 106507) (lf 3473785) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 1080947480969609240) (lf 12282355879) (lf 12282355879)) (node (lf 15235342531) (lf 981894675969966152) (lf 15235342531) (lf 15235342531)) (node (lf 16175177963) (lf 7674566191972782178324) (lf 16175177963) (lf 16175177963))) (node (node (lf 1543675923) (lf 864790093561856052) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 1035913683048071196) (lf 3154468903) (lf 3154468903)) (node (lf 120410416439491) (lf 1117019159478976588) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712130743) (lf 7674737332057157451802) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805780631) (lf 5771984907) (lf 10805780631) (lf 10805780631)) (node (lf 846777897163456660) (lf 900818886621462580) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728709) (lf 9372026979807314968678) (lf 1728709) (lf 1728709)) (node (lf 3260687) (lf 8191291210914331230250) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 774702705234247704) (lf 6644080675) (lf 6644080675)) (node (lf 12953575607) (lf 9371972910223507357750) (lf 12953575607) (lf 12953575607)) (node (lf 1603336999258325028) (lf 7674512144379207122956) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293082253) (lf 9060401163) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 774704904257503260) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15369543813) (lf 8855419050058031251528) (lf 15369543813) (lf 15369543813)) (node (lf 17114685671) (lf 8191291198819703324692) (lf 17114685671) (lf 17114685671))) (node (node (lf 29138736029701) (lf 1144013270459334708) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446957) (lf 810742497369554988) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388872717) (lf 131948912312406) (lf 44535388872717) (lf 44535388872717)) (node (lf 210015244697694) (lf 891813892027105312) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10537361555) (lf 136347495530507) (lf 10537361555) (lf 10537361555)) (node (lf 135802102669479) (lf 1144013269854945332) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711753881) (lf 828743704423596040) (lf 16711753881) (lf 16711753881)) (node (lf 3162395) (lf 936856486981271620) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3244383) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 8855301930079440338968) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421873) (lf 105559559340096) (lf 106115691421873) (lf 106115691421873)) (node (lf 127008828350631) (lf 7305631306099873546252) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 1026904286984699928) (lf 1187975) (lf 1187975)) (node (lf 15771984035) (lf 7379562406379015110684) (lf 15771984035) (lf 15771984035)) (node (lf 1035937878814244998) (lf 8855491107652069310536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177937) (lf 7010510428015306260502) (lf 16175177937) (lf 16175177937))) (node (node (lf 12147925125) (lf 1144014369970962486) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607917) (lf 1053936877918847020) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972615) (lf 9150612001129799385178) (lf 14966972615) (lf 14966972615)) (node (lf 17249018097) (lf 7305676355290286866468) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 1026940570868416602) (lf 86322065875085) (lf 86322065875085)) (node (lf 101717107974297) (lf 1080962874132398132) (lf 101717107974297) (lf 101717107974297)) (node (lf 999919527894007962) (lf 828750301493461000) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211559))) (node (node (node (lf 1122313) (lf 3457387) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 1080947480969445400) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595545760) (lf 9150566950839874437184) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361843396968520) (lf 8191237151226128269324) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 5435957257) (lf 1026906486007955484) (lf 5435957257) (lf 5435957257)) (node (lf 130303739125901) (lf 85767678951452) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512069) (lf 1053962166686400588) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 7453367393773962166294) (lf 1859795) (lf 1859795))) (node (node (lf 100065759912070) (lf 1116998269764829248) (lf 100065759912070) (lf 100065759912070)) (node (lf 12282388643) (lf 1116987273641721900) (lf 12282388643) (lf 12282388643)) (node (lf 132505178546321) (lf 1144040757645852768) (lf 132505178546321) (lf 132505178546321)) (node (lf 3383707) (lf 882806693175001126) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 128649974775819) (lf 6375596059) (lf 6375596059)) (node (lf 16711622809) (lf 9371810780636921724982) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 7674611221371986198536) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260721)))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1204357) (lf 1204357)) (node (lf 106113677893785) (lf 7379400274593406222360) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953559197) (lf 8412697182392592056374) (lf 12953559197) (lf 12953559197)) (node (lf 15772459235) (lf 5534689831825006821388) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155211) (lf 3219847) (lf 1155211) (lf 1155211)) (node (lf 127005875364007) (lf 8855464059666025971736) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1053952271081635912) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 7674593213570546450452) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 98965106819124) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 1144000075715575836) (lf 11879702695) (lf 11879702695)) (node (lf 981897982089117834) (lf 1117024657037197388) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1144050661371723958) (lf 828753601639006240) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10805780629) (lf 9060483148) (lf 10805780629) (lf 10805780629)) (node (lf 34638307581975) (lf 8486403092794760036404) (lf 34638307581975) (lf 34638307581975)) (node (lf 14094467220) (lf 5460866824533992112136) (lf 14094467220) (lf 14094467220)) (node (lf 3195157) (lf 7305766433879904206896) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 8412526029114077249560) (lf 11208532131) (lf 11208532131)) (node (lf 140200686117047) (lf 9150666024534118629430) (lf 140200686117047) (lf 140200686117047)) (node (lf 130307497435301) (lf 6124994649384040972300) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 774698310208405636) (lf 702645113813434392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101166882275464) (lf 8412526031313100505116) (lf 101166882275464) (lf 101166882275464)) (node (lf 56630687883331) (lf 1035937872303882312) (lf 56630687883331) (lf 56630687883331)) (node (lf 17114685615) (lf 6272613643467817746454) (lf 17114685615) (lf 17114685615))) (node (node (lf 99516339626131) (lf 100064618446902) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678096) (lf 864785691555921964) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465223) (lf 1144039658134208598) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563509310) (lf 7305793446681575456800) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 981870491076804746) (lf 9060483158) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015642742935) (lf 1035926877187522612) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087627) (lf 5903633718300100444168) (lf 6376087627) (lf 6376087627)) (node (lf 3293467) (lf 999907981276201030) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 12148056227) (lf 8043681219631762702360) (lf 12148056227) (lf 12148056227)) (node (lf 106115691323553) (lf 1080969471202000960) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 7305649320498383061004) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695883) (lf 1080947482513244184) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 8412580074508629049372) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453701) (lf 9372062992111659581512) (lf 44535120453701) (lf 44535120453701)) (node (lf 16174948529) (lf 8191102048734865047574) (lf 16174948529) (lf 16174948529))) (node (node (lf 30238650343447) (lf 105562176585792) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686353) (lf 981879282807259180) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412361) (lf 9371981937213971415130) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162371) (lf 7674638258362913259556) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 1080983766396960858) (lf 103914654638221) (lf 103914654638221)) (node (lf 136902151184567) (lf 8855464075059188760628) (lf 136902151184567) (lf 136902151184567)) (node (lf 794701) (lf 7674566185375712411656) (lf 794701) (lf 794701)) (lf 3326247))) (node (node (node (lf 9740205138888510980100) (lf 3457393) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 83569326866456) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 1080969471202164800) (lf 1597507) (lf 1597507)) (node (lf 199018786078762) (lf 5903633724897170210836) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 9731940489) (lf 810742499986800684) (lf 9731940489) (lf 9731940489)) (node (lf 103915460010125) (lf 1035913683047907356) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 125351037239372) (lf 13490512009) (lf 13490512009)) (node (lf 2023543) (lf 7674755344256643710998) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 109960491532360) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 7379517383576880857140) (lf 1482805) (lf 1482805)) (node (lf 131955422773392) (lf 1117024657037197408) (lf 131955422773392) (lf 131955422773392)) (node (lf 3260681) (lf 999900283486847014) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572614550798358) (lf 136348502524000) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12684976283) (lf 8486403093894271664182) (lf 12684976283) (lf 12684976283)) (node (lf 14967062734) (lf 882806691161735176) (lf 14967062734) (lf 14967062734)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p37957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21023dbc89d0f6d0a26446889f0fa21f643f9825b0512198c19d47dd803222b43ee5133822e05f40b450c1a1820b2a7f8c0571fe144c619486cea25f30846128663183d1e5e035828881a71e5c069512d85b644ae02880ff211d44a608891278a96039a892c111224715340735091a12202ba890c34901cd447e1a580e68f4721e43d1511d889a085288dc82d0ef144663dc882ea22f0f841e45095a12a034a833c31720cd4456088910e907b227c41e510f81460c74073479180ce034c3c8889d0ef201fc003906886b30d640735097821a089a418c0d3212e05aa3cac0d30f221e5444e888d0ef220c488784c28a4f0294293511380e60c7c073511189da15b2887c00900fd44362268ad6a2170e7c83c5109807a02ba883c77d0fc9441607a85430ec9440629e8067090a4402881c0672203139c26250ff81ea151c3268764a1fb210c2b7479b8f36034a87dc0d30f2222743bc807ea1f3019c0c0816a9ff718347fd50f78efa211a3b2c4e900ce1d9287ac79101a541a68348288a1e705542cf48879142221c377438d80be0e340d18158a1db019c87650f18efa1fd2877c0f30107019c04150ed808201ea875c18101e60c4c83c50e980ce422a873c067008613bc03e50e5889a0cfa84fc60d0ae541e6033909f10b21f741438013000e41e284fc0670f021eb484f5095a12a0a32409c879102541ee069907b0435438e3d487baa0ff0064069907f0ec51f9e42c87e6a1c30c8c36750df81ca16020b9c07102e543760fa809921b920a64468828906f205c41b50dd886206c440a88590f7d424684880d28f271e4c069508181a642040d84ffb81a615cc7fd8790a1b7433422950d9a17a085286bc06701d602ac03e90d58efa1e22163c09b058d434e2ce8508a1a3212c40b878ea19f1f9c42c878ca16b027c08182fb21694336449881c915b21643b448539142214a449c89511251e663cc80d290a3214443188aca0b341641c050cb8e1617b439d50c9900a208c44d8fdca18f0e04402882311361c8a451c8a511464172862c54f01cd430e2ad86028ed703fc3b550c181a641fc3f147e1913a1f8285fc88d0fb142f63e4877d911a1df285bc06b216d42ee0c08214a17301a4069909702d90676029819ca16f00fc03d4787913e1e1a3f8c7f1067502fe04f80bea16b016c05d50a7813601ac11c90a705921f5c859c89f0fc5425684a87d8817f041405f50b180d6429a291c0a50a4542be0f581c501a602b4848c791113a1e123eac0ef05c60cea3b5c09f00a202ea3b0c7d50fba1d843b58779106a4242856c79501a51d9606987910f2a1d843b2877910624246848807ea157223441850a98fba216441a50a784720a22852c2db017d428e24285a709914286087822ca13f01ec0028168a13b1e1c84dc89f0fe54266052854901cd424e84980d28f5322343d450978f5242564468794a1271e5c80781688ff31dac3fc509180121312847c09f017d1e9644e87a4a11b01a402080f30302422e03d906381a6418c3bc47bd90f21ef2844c4f50971421e04f80bca0eb41d43ea508583e605a2841c89d0fa91ee644f87b8905b227441650818f7241fe44f8792a0fb1f1410b507ba0c61f123d5c7ab10f21f6a83cc16900f641de3d29075913a1de2839c7c720e3227c3cf506f80a2401a804c0a5201141b63b587dca0d7229c439c8a110e541a63ee80d30ed61e62833c239050d419619c87f181a61fc4831c89d0f2121fe1f1872a8ee31dc443f506184e24072406c5570c0d1dd63ba880ca0bf092412586fc8eef1ddc451505d8e021cea82dc7230706416644887fd91421ff23bbc777111e1c8a82bc331089d4156087822aa0a70db41c8505181ca1812827c131070541363ab872aa0971c043915049848600e2823c70d0e750fc620c814707e1411640c904384221142820c451074a40fe40c8807914a201a1f8c36f07e20e423ffc21d0292078a3b7c7ff08a21dbc40e503d914622943fd503b86ce0e0a81cc36f029e0e4281bc1630749222644486eea06b04b43dac12b0df91dce3b987b4a0671dbc40583a4909b22944265031881610341bd82d886c322543ff434d86c20d34073502f806600d4317502d849e0ca416c502b8e22160e0b185aa864b0c9416c45798af2036c2c150298ea21caa813c70d085a0e8a812c40b081e028c120832705b1408e2ab85fea04310ec205501f871604840ac4ff789263fda80ec3e708360e3a80dc11d02b1406680c901b0cc619bc68b501b9a3e199468a50199a22343c3348d0aa02f105c207480f913a203a80ac755083a1cca809c0db044d134e03a84d2833b01bc083819d01254046419900f90f21eaa806c41506de0e3a122c0df01c600e2121c243048a1bf2805c0750aa2134a804c5530a4d401e037810f034e141c04950058dca0c8c801c55b01cd40062a685fe9fff041c03781a70a0a024a42ac89d10a93ff608683629ff722744214ff986461b327fbc0a50aa2147a7fac2710c913fbe052848d1fdd3fce2a5807509ea122c26a4ff180de042c28180929fdf152428f4fed84f6099c01c4feb884a1cca7f4c41f0e65219645088649fcf19747eb4fe58e72223c7f1c8a511453f8638287229fbf04b40df4fdd8e0e1c8a7edc58f0b2200e27ecc7230dd20e027ebc247064a0a82172c33705c93f562b285691a0d) (ReplayFast.packedGroup 6 0x17162f785c4a43716342cf521987d20e5a90bc1bb03cd48561b3842d0749216620d83908fd321643f4521385a6405a908c75b06ba11f2907c8910e4548363ad8732a40f481c1c1520b82a6167a904c6230c4200e2903c6e90e4527ce2c685ce935b26b44f94359887611d21a3c34706b1481620b8732a4071ad407352018e4643368668450a3ff106439951fd82aa0e528fdc58d23f306ec2e851f784e20e3a8fac42708a147ce30f8642a3e30b4c20451ef84820b628f6c09d01361a0a4d6c5df135947ae1a78474a3d31d2c20551e791261c8a341c6170d0547960358835215641b4856800f0f2d478e04f810101cd478624584f709a5477e08291dd80ba421a8edc48509d2476626291d7a23601fa8eac10f2245474e18a844d0861474602180f5239f13bc03f51cd862a11343cc847b0861472e02184e3098a472688d807c8fc704943f151c78b923f7a86cc44d03de43628e2c17307c205e28e1c1f9073e05a28e0c48b22e546fe07880490a6e02ba8bdc69922f546f63bc807ea377017484751b98d9a45de8bb86caa27b18b489e51b78ca6196437e51b58b1a17528d9c239062e0b2c3f290bf073e419a8d8c32106c546be22f822ca35b125c24a86fca103026c18c9080a183026c18c90c08f5741d43cb4471873e045c83387ab02d111a623884690e6546ae2838580a35313ec26951a7846243b48d2d075050d468e378872aa15342a414551a186da0e3a8cfc4ff012546762a0883aa337122c8b6519980b2423a232c4650e65465e01e84ed0a6e01f48cad0d50159063e0c781588ddf1bbc3ba83a4a327187c320457d8dbe15f28c3c4490832461a371c07101cd1b8637186e10e654646072857aa31f16ec0da518d823606c217dc10300b60bec847518b8f3a04e28c4c1f50361461e1ba840ea30b120426151838d52039a8a0c071228146060b9803509a545fe10b80ad0f0e1f1a8afc55b22bd45f61e183bb0df9400e1979002a2f7187c34a50a9a152131a8bcc7a10f1145de3128660a2eb42f410b51738aae134a8afc74d22bd45c62ef8216a2df14dc056516d8a96134a8b5c3810ffa206c227476782d6403c3b351698a9615ea8b3c5d50c0d0bfe18082ff0e65459601b84b8a2c7002426151618b4e05b283ec83b20f943f641d90fca2bf0cbc366515d806609f28adc13f04be00e28acc48b09b541fe240907ea2af192c26d51558e9a181a8a9c24304f945463be807ea29f070409c514d820208b28a5c76d0ff542be32690af216145260d4822ca28f04740ba43078ab2039a181c3070e620c0a8a2c74d065e1122899c101211d44a60198127072209f2842c7a5210944463be8082a2131df403d510580b2030a3cfc03f0f3e01ea881c69b061143fe087822689232084228448f8922123c37e50f983ee20ea87ac05b0602423a875c07b20ee42123a1c32f0e861122872c8070ff5435e087857a879f060484240bd80b202f21e3c3c70dea0f3a420c841067542be85484c4a14f0e6411c90670fae42cc16550a3838208a2848c097212141a60359068a12b01ac84a509f81da42ba846c09d2209229618990fe8ec301b43b048a183da423244fc0f7222122762a0909e912b0c54872488d8a8a428a445c09721ad22260f69132910b01d4894488183da43e243cc1ed21d521de29f910290e3025c884486f862e429a03fc06700fd01ee033807a8103019c040407d80ce01f20d8c09903610a1e0358286815f025c05740b3812e02ca164c09b059106ce04c81b2836b02640da44c580da1312055c0970155144604e8510898701b426144c980da1322263c06d098d0a2e035828a851f01ac147428d80d60a320b6c06902d905ae034816a82d301a40b4450f813a143a289c09d0a2502b604b80ac8163025c05842cb81360b2a28ac09d0a29219e44a8888909f2254427480b912a202a3d9c8950f65218e44a88668fd722843f547a1911a1e8241dc89d21e91d7e44e875e9047227441d482190462082402c823100907fe43181fe90c3218c430486d910221da434c88110d920e6440883890b72204434476d914a1db242cc8a510e1205e40b886e9097205c42d482b902e212a413c81710551f4e42c87d28f9721e43e54763913e1d8a3e7c89f104d1f0e44f87ce8ddf222c377476d910a1bba0ffc7c303fd00663b680188ed31da400c47678ece00623b1c76300311d7e3af8018a1b303cc03390d8a28707d418c8430a0cf01ac8335085823601a4842513f83d644fa81cc415207140b6051902c864b028c192501f80be407a28fc0a50a3d030e04f80c29fcf01cc7f34521814a1482292c0a50a490a8603982a085b3028c16c44d580ea13520bbc07102ed05e60388178812701bc04940bb813e02ea060c09f018105d603881749fbf02847ef41bf814206fa26bc07509ad136603a84d8a017124c8054fff80ae3ffa7ebc0731fad02f60ed80bca2830cbc862479f8ef6227c3cf813882e301c40ca8170a1b3436403d513f813204640e181b0a27b18ac01c513b85d244e640087ef91021fba89bc059210d42de07a90b68fc701c40c98170851301ac3f282890fc544d618a80f9089a0ce2852c1270821426e84d87e2915b014407f9086817b027c08080bc9083027c85244db80ea136a40ac417081911ee42c881488e711ec39784728fb317b45af47d1902e)) (q (ReplayFast.packedGroup 6 0x4d0e38b83df243d4cde3ac933707ea4cf29a0c07500de4cfe27284f11c314cf64b7872b25fa139498b533989ce3efa99bc93d266e4ce299dc6a10e654ce603892b707ea4bf4777533782c6260299ad0ed0ef20a1441d516b86ce45aa8e5c48123954cce8a58380a66343c419d532f884e0f4297ec0e325f94cb63e784a2a5fb1c4c302496f81c625bc30292fca6533a449948db700e201bc995c17d1b854ca60388e9100de375a748ce910302060c7414e919d2205fc76153279b9205f46dd531f8d32148297ed2fd02f6035c993931d25fa16c4993806f263e4c8470e531f82f64ca41fa931ea65301d40c08f4909d226040b183e312794c9e2d893211f894c960c08f3aa647035c116841f044d4c8607180d70af54c7e03a80711dfa3b2c27493049b7b01c40378dcb1b7a378298ec3f5045936f60be8dbca637381c777817f1d594bf62da92fca62f01d47df52fd92de038c46992fd26264c5c90f86f30c0a17642f088d123f222fa98cc5d911a14c5e462896f11c6038c07088c708924c5621686051f614c4e03980710e2e4c461ba83cca5fb25bc471872725f94c3e21690472613113c97fc821115d4bf6039806f07de4adc1f188c3118e23141b3842d0e1a1cec45388af0ffa20841c09307089d25be2da896f11a625d62ef88ca92df4c2497f92f507c61c4c95b930d12de084407180d700ea01c403785b1137e26140b18dc91b8e160425e89738d5a27c24b7c71325ea4adc1f19309261a4bfc4b7897300ea01c403785b112ca25640b192fc92df1c4c95b92ed0d5a25bc4ba85b10ce22562986c94b042224e2984d2ff0b6a035c38992f5256e08b41f180e300ea01cc0378dd51bbe3774326930912a21ab42d88580a6131c4c2da80d7256e08b497f806f1bc201cc6ea8071261236fa985c06f00e637540388dbf118a4c261cf874d1bb14c1e1298331057510a693d842910754c164c288c904222562981c18103063a1297fc5b501ae1c4c97a92b707c6038c2d8857b25fd4c064df821112c94bfe06b822d00e24bfc4c288c912b224f44c0821102c63b2297fc0d7045a01d403884e909de3bec7a38fcd01e606042ce88d3118e23144678eb3041605943cf52fd897a371a97dc43b082611e297cc07300e2110c97bc37507a14bd63899028a5e701d4038806f1dd638040c08f36a5e301cc038836d07994bbe038806f1dda38140c08f38885310a41d152ed80ea01cc975c61d0cc14ba60398071087e0f1a973c77f1066139c261800900f9474e0f791d2a5cb0c4c83452e38ec21e5a820c1f303ea4102970c2d906ea4b7e20b840aa5bb06640b952db8ada4b668a88846a5af014407f8092a5ab14f4294850f09464b4e414883ea5a3091426a52cf81b603643a686cea59b123428f50cf821a117c11547bf85be1efc0d880050026433a3dfc7bf0f7a1f9c3c582c7000e02aa965c5c30369433e18890cea59301a40fd8798a58f126c37e418b831605ca962c5cb1fed0a3e18b828ea58704a40bc52c18dfa4afe2aa868d0936148291bc413246d4af60388173005a039a95dc4130e654ae61eb923ca52b1c6c21f9294a56f0fd490f51998e6207948cc81e2a56b187432052b386e6050c1ca44b58c3219f2256c4ad096a00e2958c42d08a14abe02e80c2a55b37a47bb84e31ef14aae38a921f8eb21caa435d21f10d54aa604f80a30d4209dc18547ab8f5601fa953c09105814a6e06f80dd014a028c37887150e264a6a952c0a50142174a721d2a51c8e14a472152a58a5a14c477c52a3a52e17fa950c7150e554a7e0b18eeea53b1a74399529b8d2a1a5c36650c986ce04d41c14f53813e02840f34f4fa1920e0a766cf531d9a0e7c7a752998e2240da94bc0a5014246d294ac7550e9d476e2a191daa5231c1c9485293a06622a2946d28d07494a461d2928f8e464a363ba889aa51700f403e90d510e14a261c190e507494a1e04f80a103c948ce20e9232a50b0cc436a5283a0ee05a2127c24d049e1bf2940c6fd049e103a93fc09b06221e6205fc0bf084a421a93ec1110afd49ee03582310ebd49e608d8830a4ef02742a2883aa4eb0c6c0fe90aca4e7040c177908ea4e31c2439c526f821a039a936c55909b149ae2288fd9903620743fe88931fb149a602a809299a319cc3378cd0999719a433686651995228e451888ea4cf185c31b5265a4b2039c050840ea3af14b42948e30a19b43347ee51c9a392130a374c10f020238da1d4c53f09ce475c26343a187421ba41d4526385ba0b1a930c03d0a5a02b292fc5c30a1d433e16f80ab219e0b1a92ec65d0541496e3de878b015946360f9918ca487011c9215109a2121e2292cc0a3064e039a92bd08f0d3e15fa92ac7630ef520c60348830a4a7045c0e390e383e606c4871816aa20f441c163525184720b1a927c0630071493608381a70125492e31392498e3a1bf2923c0db01b21d34365509b86220ce484d82c6a48b0c4411982dd0591490e29682e3015e427684e833aa48304940bc523f8aae1362912c551244948f61b68423072148ee33f84270586102217ec2fd0206423a91cc361103948de21b923586ea10222f8c5f10e6d48ce1a7847ca4630fbc1c8522f828e0e42916c269071d48ae3ac8732a4530c9c22452278d2e1cca912c49309a9488e3ab8732a4431a74372521f900a0e0290ec36f081d) (q (ReplayFast.packedGroup 6 0x2740398def02f6045c03280f9062649fc84985a7073e387470581d981c6035c00d85ff0c0a1d142cb85d5211e076499d455f9f3e3b140d4817b12de045c3cf813109ba038c06b807300de00ac00d93210a3e14842af8def1bbe07b49c18dfb26f20c4c07c8db1211e421c21281e30b9638742a385a7116d4e0e00d84dd24a200ac25c80e30a42187c34c90b51d89157e3cf9383133e26542d3855ea707158c2b289bf13f612f435289f0a6f301142dd81171bbe07b40e481390f3a1e943db8e09036638742e58dd2a6d7172c0df527f83da03e44185251908249428e9c7ad08f6474a928cf9f27050b1e16387e724fd462e08b883b2315442e49284bd12613f263a987329d8b3e7c03788411d8a38127cfc4e90f3d1f4e3e9825a9f07118c95d4f178b4e233a704c1fb0b4e05aa3cfce0900ea1e7c26e80e301ae13c42bd8fbc8f3f13744b78e090f3e4c847cf8f1702fe3e0c22d91489f073c5c03a807309e23e0c7d38fc9062603d49b54f1780ea01c478b5107866e114a85bc4ef26f142d615786429f3f11ac8a44f9383be1cca3cfce090f3e01d426e80e301ae13c42bd8f469e2f13c477d479fa70a3c5c4208e0912de01c403a8efb022e060c079879e9e2f2104704896f030603cc06b807500e601c400d81c10392070c9c28f831df639e478b81ed01760b6c7cf90b505de3da47c990ed04620c5c8834f9f80e201d477d80731f063e9c7cf90b722161de47e487e1080a49447c9538589e238227cfc07506260c6c18b8f9f080a3e220ecc0d7003607649c2538d8c1a157a9c4c1c927114e2e04d82390ec54e2607680aca70f1e843dd5385882e02ea8bfc1c922fd45e602280ed22f14dee320931d8dee167a704c84100de01d44b78e01263a0fdc03780751c2e25bc700931d035237749bd860d13fe01cc03a806f1bda01c46e38e0101c219d44fd866d13e20f841f986ad0892252c1cf8e08a6f701d403780e31c321d842af860513fe19d44fd866d12e54c76037807500e2371c26e80d70b721d849908e1726f64c746ee537b82fa1834469496f89ba038c06b857b12de4dec9c1c07500de4e069b08e0f09d6385a9b0c4e526c14dfe1cf8878a6f713bc9bd537d85c602ba9bdc4e912de210403a937989e23f324b7d37909d201bc26e859d12dd11b620a839488cb11b4232537980ea21042ce8eb300ea01bc2788db8a6ef074c8435375885a49c29b9c419037d4dc66db8ea909ce3aaa9b7c0f5062620ec4188779000a01ea9b6c23920d142c618b90b0a6d707e488553699c3614c46d8536783760dd420552f98e364be29b2cf3909ce3cda9b1c8910ffa40ea11ec5cb259908ee11e823b0ed925be990896f1b754d862708e12a6bf1874321509f8132427a9aec31b22154d6e2f088fca6b31d6c95d520da2924c8c90648f98bc223e29a4c7fd070d452606b9148a38706a4991514f807a422a867cee903023cd2465c4e31f6d210626e93208dc30044264456b8dc20afa2afc07500de13942af8e01268e4d242af807509ca01bc70080711dd601cc7bc85630ad615a4098817f007e045c9ac87790ef61e043d2878720e21fe48e18fad26b639ac42088cb035a453c86748cb89ca01bc03a855f1c0201c4775817f1195210603a80731ef2035c00d8f99062621029adc06f00ea380401f80ad10e207040e481c71e6e3c3c20290cf1f1a0b7c7cc535980de01d4700803f00e23bac0bf807a8abf13c42af5179839245e2782d3591e0a071c72b53598392070c72653578f4a05a29aac17f1d294cde38087368abf158c272806f00ea386445a80731bda01c46e3855f0ad6038c032933702f6068c0d48db91bba045c0f6860526ae424c1cf9354a6af01cc03a806f1bda0c6c9aac74d1c114cde26e87610b714c3611892e4a61700ac00d869d09714bf6071802b25f94c16242850ea4f307cc93c4dcd81c211542244db5922624d412b8a0e9b671ff41c04da19b4236d46cf81c51b6536866d08da3038e37326d0c1c903863682980c0d702f608b49945179815a45e409c52fd8d2e148245bc8b7106140a69a38e009d8b01d403784e51c0125be03a806f09ca36e23b0d30b26021d844b781630b6224f41f1931292df4c0497e4761a0524c0499b80d7261605ec116896f260a03dc071807500e601c47658ec71d7a181429f864d0ec247647628796a3b3005c00391d89d8b0c6c3a68ec4a0534c0499b80d7261605ec116807100de40a49828dbea0534c04985902902c64bf62d88980a0534c0499b80d7261605ec11680e300de4c346f092fd0c0a40a41f185b112794c369809337261605ec982c5b126094c0699b80d7261605ec116896f01c64d0497e8605205213c498a930126a6058c1f1930ca6a701d4038806f09ca371a98ac07500de13946ee530ba6a60fdc9aa935312de4c5499b80d711a608b49a083e30c1e13c4985535592de4c549a080e30c094d4e4b793152682038c97a8604a62b4cdc07180e126aa4bd4989844926ae264c9a9931512b14d5e99b80e10892038c2db88c70c0a238c462842d1f614d561fb933d8b62232299bc3f5266e1d642da85b1267a23229a9c8c50b6e24f29a8c69d0c814d3e021807d094a4d363e7877aa69710741ab847c9197158c465532980e201bc99453498b3a3aa29a3c4e709da3eca99bd3430b624cda9a2c6a12029) (ReplayFast.packedGroup 6 0x47ec55ccab928c72eac2f18abc9573177c2f08ab8a71b1c7492586fd0a4218a406d8039271a4f64a30c58d28bf018ca2ec05f0b3d516e1fa835d0571516625a906b24e1515e1ba87170df94f069e082d8a8ab1124204545386ea1042a28c42d22d5513e25a906b27914f0631193c0a89b0d9c443920ea8370a6ca0d544b820202ea9cbc555272d512697e869f0e621cb405293530aaa1ad49c280e6a88f10ec9a9539586ea48dc21b871707be0c941e445cd8e3a0294a0e92370b9a4e54127924b007151162f68736a8870abc372544186be1b92a1fcbe10cce2f9a82bc42720ad50f61ae8474a1c34384372543b86ea50e638e83cca86f095ca1ad0591fb950ce12b90c786ce431aa18c75710fd50be1948408a23f0d7c88f487f8e2e21faa16c86b0c6d50ae9ea94298aaa1482a13c05b0185509657e8acb2847095ca10c36707014e4620c9390a58f1264963541f882648aaa0ec41306ea10dc205541b8e3a24aaa0cc05b210d505e1b39410a82b008c843541386a64ffa9e6c42d279950461298380a81f0b04a06c8ad0619502e2ca81bd0ba1502637a9020a80f1524290540588861c6c3a7540386a61b92925c3752495500624985510a41124624888aea7ff09b418253b5891a4ed29a9d3530e9d4ff60ec8984a0b30d9c82c53fba3ca13129fcc20b040e2a429fbd3490e454fd60a08038a7e7058c94853afa75e2b7a9f8c5ed1a4d4fbe011848d27d54fb638091e6a7d7167c2da93e9823e05629f3c75127554f960ec8990a7c707644ac53e1885a43329efc36707094f761988452a7b7436c39153d986a60c329ebc70d085a1ce29eac49b091a19029e9c42d20764f4681e8738a79f04940df53cd8ede40ea9d6c43b27594f2e2aa86caa7931c2439b53c7834e089a9a4d34911214f162f78d32a7870d5418653ad8eaa4eb2451c8a30e454f061208646a6c74d8c7ee53bf8d024ef643688ab0e714eee13c8646a77319b46b453b7949e12f452a53b584da191a9d9c1d912354ec61368648a75f082452953ad8e9e1c648bf53ab8e261d3a9d4c3290d954b6e07b92da8f7f0c543df515b84de456a840c1f5210143060fa90c0a25304748944db181da36c2973c0f725cd4b5624192d4a4eb01ac93a53a78a9a18121d4c0f707514c5637c93149e2f027c78b479f8d361e7a8d7c10d235d4df6023937ca71701ac9c552cb83ee4b2a92bc10524ad33463328cd0a2df03c48b753a5864249ba871c11b21c517162c385c4a32f03c48cb489d81f6227244ac0f911292236036888c911700f4445450f8a7a143a917c423245d4e260229388a6971d6c9a553a3824a4b7292ec32d24b94c7e2169046817f041405f51f38d3a47ca438c0eb10e140862099020a5730dbc98f52a988424aa20a3c147257140b6347902ca73317642ef899a91e723cc2f189a0a71b421c02e938c8fd34e6404b809b122227b43f489f6a7431a2c17b939ea3db1a7436891ed13514e7e9c29395211d4e7602d827ca737148c290858d091a167a9ccc91104ae27b29cbc5230a4212648fc53958042008c16c80e50a414e4e0dd85d2a72306ec9c7c5d10df6103a9c6c02300b2486c292538581b2036c16c80370a414e0e2ad93798652039a9b0c55723c14d4e37a8408a683095c17451eda682025c04d89b312161a5c12b89af0fd30ba43f491eca6831a7c4d9492b86ea0f22490c9210bbe24aa990c715256d4c7e20a8408a62b102c2088417205947668ec828aa6171c741e692e38df2198293fc61f0d32190a928c0f51f3d48361b784150815462e08280c0a26b0b7489a517f8aaa0ca434886c89f3f47649714f998ab64552147c239051d1c3e38787050e163662669c6710cd619d46c34ccd881e0bb48124ccb8cc619c43378cd2999333346658cc89e2f01bc07f90029d8b141c96b4e0b84620c6c1434dfb8b1a17426fbc6fd091e37be31480389b9b3e648cd8f9a8a1f120c294850e92eb1124209840e864b091c192496f809e13ac31a84a4916f154c2e586028d8f08fc15046c58d8a0394363479f85a60c120ecc07100de07643cf84dd01c6035c27488b70af6372245bd35303b307644b788b702fe37da45bc79f116e1374037932126c122de45b81d91d8a1e7c4b789751bf605fc26e8dcd0b7137662e885269b9b1ca439384dd00e601bc3b085a71bde270c338866713962724985920d07c61ab43998dd5128637341cf8dd89bdf038c06b807300de4bb42bd89c90c9a37ba6fdc1d91bef1e7c6fb8f170ec137de0ec84dd0b7125d66fb896f02fa07644ba4df792de05f40ec88d28eef1ddc39b4db1808a45fa45bc4e50f3d22263eb879688df11bc8a4484181c600ac00d931f0971157e3a686048503072c10b41d98f3e25bc7628f9f24a2157c0ec81a9262a25bc3cf8ec51f3e49442af81d901c64e344df84bd0b4e27c4140856513f64d04356860485031e7c4b78ec51f3e49442af81d9271a267a0ecc4dd0056006c25c81a902f6045c039806f00ca076404b80451082386c6f78ddf0a8612140f681c901da04e48c5879d0f4a1d7c140888883b3137499081d888e316ec2ff41d9835205ec08b807300de386c6f78ddf1b62150c24281ed116e37ec0ec816b0f5e20dc32684c883b306a40378ddf03da01cc6f7817b0036169c70e81d91c1649cc2388df6916f07b40378e1b0a86)))) (q (q (ReplayFast.packedGroup 6 0x167c32281d120490f964ce899926f6054c1f286408be710642f9949ea9a3176411d54bf8476176438087770bda4a162ef8ce0a46b177c67c504f844211e2632c5850dda413a301c5ed18c908ee11d94828be71a74911423b8be608ec6a68603096232cc33a8d4f297e31bc95b87150d89180e2f98d4d0c06106467892351a9e52fc6379395183a3be41b38d2502922a2c0b181310eb23494385838310021fec40187711fc61dcc39c84270b62061465982010aca4a1423c4ef9983a34946788d4d0b3e16c42da85910af232cc54581750aca058c77f852f1df152fe5b283372952532c60e54a996ca0cdc692870b05ce109ca3bd3090e7148d62f992351a99513e44d8fe0a7eb10dc1ba83d112560f740b952358e0227444ea86691a921874322825304e60984a3b43e58dee188c31093f50b3d08eea55823b0be652fc2ed949f19c60f942f7870b0b0e520439b9395114e53141b388870c324c8468043e599c617bc1f245bfa82219121f2cce30e161cdc457882116a20cdc227930f084e0b9c602423b8be608ec25894bf0bb619d464c423b8be608ec38084190bb616fc60283670e461c04448888f07ca1ff47f182c307061ce409884270b3e1bec20445bf8e0248dc161872307cb224444788731fc61a042df9336847708ec1f2499f8bde4cda11dc7010bb6267c68289a30cd2340430e864504a609cc1308fdb0476167c92593f4a2d70df437e45f388321a749ac92230be6352c6378d4f13a245ac25784b1096e32cc3368d4926be535c1298c1d28421fec7f193d6a2d71a749118d4f0e024d64637938d0e463524448888f0c3221cc7f1867f24e24f5c1618427246a30722f9c41929520f9434e922326b245ac2868d07133e1c04a2784af096212dc64c866d1a024d7ca6b85f2a89f1c04286938d1a021c8c4478fe30b7e4f228b5c69d24464d64a6d949f0d3a1c04a2784b129a253649af85f384a608ee2ed94c5290226841b3842d284245ac3fd83351fc6201c2f8931f204e17cc2de823b25c9536e34e9223293e513c25784b1096e4ff4a6b94d9a9a2533aa6bc3750d3a4d7c30e871d204a1bf40508fdb053a535633094d38ab2134aa68c5db0cda3262a27d38d289e533e2ed8d00a89f513c2f794cd8bb6338a301d3970aa6180aa65d3d7085a4c22a24c2c328915326098905aa09f413c2cf4db386ce1ce46d988a6a98f2d941f2c5db16a10b9e38b8375083210242058325036e0f92053c4190fda20742278453084e080420481e90586029c17354c5983a530e2ed8c04a9833534a5fc5db1a0952f61ba8443081552ee1ba8443081152e624d8640a96f1c646fb54b580720dec6fb4a759a3a16d453a54b382c60fd47775447891a14929d6c413275a1d54a2354b1866e095c8b554af864a445a580c1d1037d17362e68b01295652b62ef85d919ed52ae6a594a98bb6340a580d1fb0b9a2c02a52c69f24092c0658094a4a94f177c64f4b018bc2177c58054a59a06178c58c542986960ada2e6c5cd29094fc62f493f0a7df177c2ec8cf28b9b47ec2e6858d0ba24fbca144ac58bc22b121f2c3d112560f940b954a3885a432aa50c5e116914f3609a82072799527ea4f85db0bb2341aa4fcd4f0bbe33eaa4ec1490b71526e5b785d916ed526638e86290df934e62f785e91a71525ea4b8d4f0bba2c72a4bc5d9292b17845895493975652462ed8bc6a91f047c207548d881e102c19382d8a907520c2ec948b8bbe33f2a44c36720b5521e61485d9183d17362e694858aaa148aa41cd090bb63542a40d47f18ae176c637547f8bb2177c62a547d99fe51ee2ed8d46a8ef3f6ca3ac59f28e304c49fb5449884e103256cc5ef1a612b0e37c840890c72b0c2f18bb48b9b173456c438586c2218c1c294710c6d2b668fd8b048b9b2b648fd85cd157150962468af780c212e22e6d47526b2512434e92fd0d3e502c8fd8afd160e1c04a3b85cd284a177c55b825715ed509630b850b156a5094a3cc80110da19f2a3bd4770bbe199458b54778cca2bfaa3ad35928921a7434f91fb0bc2178ca3a8d08a89310eca24547595fa17842f18b5104ae1c0457bcaf7241d2b66a158ad891cb1784472542b8d3a50aaa32c62304c2190a9a4c72304a64d229c6c69d25692b668fd8ad916092c9659285e31a212b669c6940b23f62b64a324af78b1a51d256cd47315ee2b6456e4af78b1a2bf457b94770bbe19cc57654778ce62ba257bcafd0b6605cc57b8ab71616095c7f0889128eb21943fe926728e20e1a57bc5df156a288457b825704223f849358891084e19943fe8aff070250941b2871d05360f42a39cafd0bc617845a8825728e619cc64c54738b6629bc671813526923f82a38c49f28df04c42cf53e186ea1104204538da3f64e34582d3e1160a177c58e53e18bc61784683538da8ca47ec9c6946d0d3e48143a991fb0a162c1c57e861728de4f845678fdd112221cc33e53e18e02178c60293e103964f4aa37c5df0bc22b2ca34c42d1fba4f84447860b1fc6411a57ed4690bbe178457e546d95b251ae62b85e315b92b662ef85e115b14e361ba858d281647ec9c694690cca51b42f1946b162d51b6680946b8e3a4b02a34ccff0bc62c529c6c3750d3e105c2c680a50bbe17844758afd0cca4e3457f4b07960e34242f18b1e960f177c2f08b06a8cf35c42ef8d12a8cb) (q (ReplayFast.packedGroup 6 0x4deaa7cc41906de54a401c94f901c2112495c415182a209ec1ca554387ea4842aa0c5ed279154fe899923b80ba079a914c3f70e5521f6256864090f7103c914840a8e7b110c17346e790fa21ec4398fe30e6e1cf4373923a9df310ec77c553d8aa61482a9dc2950cc154e61208f4eaa6f187432255358d3a4d7aa99c69d0c9154c61088452a267078c89981e6aa5f015c15d52498c3a4922a96c2730c9144ee89d8380aa570d9c38383a2804b02840129500aa2b533c20454f9aa2a53e2a94c0a1005e5232a93c7010e0e1c0c61e552582e60f1aa83c62304c2191a11dc23b096e12c425784192a0e0dbc0aa8f53072a099ca7c952383b225ec2ef8984aa0f08eca83858d23f606ec2ea95218aa652faa8fc5670ad22e5a3ffc1490ffe46ec0f3551d8e2653b4a7350338282167a11dc41904760dbc0aa8271072908ee20c823b2066541aa8dc74d20614fce5d38a3b27e62e02a8ccbbb17b22e0c9f98a3caa2f186433f54afa93a167a11dd4dd04753fb633a866b17cd2f162ef8bb09773177c5d9423b883208eca83836f02aa0e442cf8f53072a0fac2c7859104f63fb406b9149295d16fe2df8bcf0bce2f122dfc5ed0bd22ee211dc23b0b7e0554a88551380de01d406b80e32a25545607082d8aa0f08eca8845bf8b7e16e42cf85910b1e1bdc20c8f532a0e08ec322951104ce09ec7f6824500de01d406b95138afe1422a88d39f2925543e2ed8baaaa0710648a645bfaa0e167c37b85b30b22163c20c8f5304761914a8185beaa1b19d45cf45bf8b7e2f64a85cb9b2a1319d45eb550788321a749c686410c921bdc37c86230c42167c812814102a60284a82c039048a03843675503a73e09ec81c8fed0352035ca57d08f03d14e7e2ef85d9175116fe9fe8fec847708ec2df939f0b1a47ec0dd85fd297e17529cfc5bf096e12bc20c823b29be4e7c3a887130e6618e42cb86fd0b3a0f941be8f53048a52bca7c55018816103405194cea73f4e7c2df84b10b7153fe05080a3081952be07092ed0d914e7e9cf823b0b7e0524a4084190eaa10ec10f81e908f2040c8dd539f8b7e12dc257823b0832112c9cf871325ea165c2ce83e51ea652bc8a494f8a73f16fc258939f0b7153f62ce81e8a50f03541169286a9f31064a67803929cb06dca4654b781b617fa9cfc41902923d4c2df84af096212dc9cf94e5299e53dc0db94b7007153960ec85df12f552de2df859704761064a6f939f02920dec1f286ff293e1c8c44985df0bb233e45a78337014d52be20c8f5303d2078c8dd81b701ae00e29cfc23b0b7e12dc25884af273e52bc20c81491ea64ff4a678597296d533e1bd837d007152dea5594c529ca4ff420c840b081202840db82c3296e19fc30c94cea9cb21d44498fdd293d52be2df84b127fa052425b84af293e53d4a628367084e106439190cd1122223c10087fd100e07a40f194210746027c0db8403080a094c13f80390c4609429cfc41904760dd4221871b295e10222dfc419047616fc819c58d252e47ec0dd859f0baa52f40a494f9228a40c620c9031081a03649cf822d03c93be620680a329f116fea76823b1df21064a6f85bf0b3e04c40a0814902a6539438993e729ce0f94213844520661bf41b2947f07061ff440d8451042253eaa72c23b0b7e538ca728ef8a8135024a7354e58b3e04c4a728383100a226ca4f8fdd29e153ae21d8476a9cb0d9ca7845bf8476538c77c84190de61bdca7385bf29ca109ca3f94f129f6084422894eb103553ee2ef85d914d945360f1914d03cd539637d94e48b7f08eca718ef90b6a16faa7bc1490832079ca4687ff0042423a2dfd49f29e21c1c39188910ffa1bdc2df54f18bbe176460154e388320dd4221871b081253c416c94e3049d53c62218375285d3be620c823b1df24a5c8fd81bb29f252f48a294f6a9830cdc2274f4f863a0b6277cd4ed1e9e106411d8ef90b3e04c4a7894df298153a61398644a98353049f3949ea983109c21d94c506ce0e0c3fe881b2902113ca608337298d40ce310861d048a1b2277cc23b08321beca72858f0a4a106411d86f329ce53a437d84270b32106411d94df1e9e527ca6283670b6a3be4a4085db1a0a2d445378ce3066e058c3889033014d3d3e11d84191e9e16348fd81bb0b3e17f42ea94bd0262148401b948d06ca53d482d54f9887653de8188329081953d63828707182953ce24e80389e9f3d3ca76c55b0bfd538e2c886fb0de610642218409064a0f448e2892a9e9f106411d94ed29e2167c09894e31e9e5312a78c37508861c6ca77c409205a1bf2a76c23b083253a437b94ed2989533ea678d48a9db1c1c391889129d71ff42dfc3670b7d41ce09c9073042d53a637d844329cb102419494e4a9cf1d5421d874ea9cb1bec379874f08121cb49e054e386ce5312a70c5db1a95537e34e8fc8847708eca6ec58d29b747ec0dd94d98baa535e2a986049a47177c69154d18bbe347a68ec5df1a3952fe2468520933340f41c145f38e02416a1f2c37b0c461bf211dd48307ca08eca5f85f30bb2177c4cc516b8ace158c65b4999896e12bc67d8999133a1b142cb861d0e2a45aca5a537b8c3248ec93843e5a9a252fc11d85f3246a4a142f6870b0e6e22ac3b885df293e0f94396937b0daa15a42d88c96a6f7177c5a7841906620cdca3f92b707ea1bcc37a86f108fa) (ReplayFast.packedGroup 6 0x50f254ad0cb27da22a24eec5df13ba2dcc54a87010e46223c7f18ce10bda4cda4eecb7313ba538ca414b79a86e53c24eec9dd152a2dcc4f7c5df169e27bc12b8c2d18ba185c5bc85850dda167c24f886b90d6499a62ec9ef2866308a5bccb79180530b64f7947093bb27745b9939e952b2a540dd82e7293d2a561738a95293d2e361b38b8c982708440b18ec296e706ec54ac419081616348fd94db0e9629324eec41902aa0e441f389dc94eb097c13783d529f127762ec922f13b927be38287071825277653a841902aa0e441ea841902aa0e5481281bb07224664a9482e704be09bc54a870716e627744f74b7388320554391889110ca0e5481281bb04a64664a9492670cca19bc24f859f0b1e3f6ca7c89df0d5a276a54ac94713f129d6173841902aa0e5481281bb293d27e61f689ef84de097c42d8fdb0b3e258e25585b890b7097c13780388e7b1c7414d8627099a1982377d0d10ad90b1e18882c68dcf1c1ca26463796e650dc61643f1837648341b78419149a1d2c8fc42e7847618dc17383f119fe1bbca3d43f185ce18dc11d8cff07e21cf4a6e947a87e30b9c31b823b19fe51ec1738637047630a44f781bb29ba16348fd83f11a6217542da85fd17a21c44818939b15220d9c213813102c64a22173c63705ce1b9c68194e10ddf10640dd8a748dcf18dc17394ab0c6e0b9c5b9897f17aa095c4fc81bb1a6a537439e8c2d06ce508438887fb100e16342ea85b520622a54213903685cf1b9c30b863705ce4e54a8e89630dde216ca6686170e16161c2ed8bab16a2301412b8b7986ce4cca42dcbc716ca307412b83670702200442d92670b6240f24b1c41905ce1d6411d8c5c8ddf35444b18b7885cf1b9c31b86ef12fe33dc17384272902520ca4992d50bb62d4467182570e16161c2f7873b114e22a445787fd109e20842da928114dd4b5637386370dde33dca41948125aa50c46a652d58c6e52a267bc6370dce531c31b86e712fe33da940c451070e05f42d55231866e4c228fac5b11735466620c803329c9258e6198d3b12c62f6a8a5cce30bde342289dc5ef19c533a660e842d1aa11bbe3738923084e1cf431b86ef19d233de2d886172926531412b8367284220043fd885b24ce40f42ed8cf719c540f667884a1196533a630b8b3716ca2d0c59e8b6106ce161c38888670eda221c40e87fb101211442da8383074a05f451b496384ae0d9c2c3871122965082377c6ef0dce248c201896292471d44a7693aa8ddf1cf43a886e70c2e18dc11d84190e660fc4674836506f6248c2da840d2a06109c222813102a609f437783830ffa206c3519481089e1144198820103ca466407f86ad193d33de2c387110ed91bbe5e38b83177628f42c3871102c61bba674d4f708321c4c52685992a050fc61f881552a05327e15082ba8dcf06ec20c86e714eb3be4a6e46e7837610642c691fb29b61c4c39e8a4d1246451420646378dce33a453a86370c0217642ef8ce108324e542da8c9f0bda53c4a5994fa99d318dc53a948290cf0d9c388886698bb0dbc1f595470722074462e92ba993f49040ba803306fa523262ed5430d451b9e11d8a7527de17644bf86e70c6e29d4a3f94830bbe33845a78ba919f217b412b8757174e21fc60149638832258a373c5d90c6e29d4373947f2906177ca56939f19c22d3c30b82570e1617b419b8737114e22ac43287eb10e61dc493382eb0cfa1b543388c5c8dcf29d4a3f83f114ea18dc20c94830bb21b9c441c5df169d1b9e2ef94ad1106338438586e698bb012496a4c0b8922432a373c36f066e1b9c39b86d5115e183c410910691070cdc30486d5110620846054c558bd217b46954c0b866e54c453e4bb18bb235623ecc5e90fb12e9e98f903d28412e3612b913a94fb17a42f68a7c8c0717a43014b81a77a2d5e30b867e94eb18dca6e4a4da50252324d5c5d918e125fe20c836f12c70554918492386f655323d8c7fd0f61200e3a8855b27550c1e03a83068c6f106431b8ef90376547231bc6370e7a08ec2ef93ef1246301c4d581bb0b1a47ec1b38ce50baa17f4388939b0b6a04c4538903117020e0a375c5df193518deaaa85b10e7a1c842ef85d912c652b464f8bb116ae31740dd93970b1a302c12b95630bfa1754375880110064e6c42d877314ea04c431b821109de06224b1c5d90bbe1cf44bf892312c629340dd9397252e16342ea85b52a3529362ec85df29e22d3c1b3825707022004401885b0ee6499c2da84ef14da08446708163030d258e39e8c5512c62fc40dd858d06ce314c2ea87110b6a557c8188a4d17031fec2138163100e0e92491c5d90bbe555439e8ba9171a2e0449181bb272e16345d385fd0baa4e6c2da8131206228ec213821102c611440c287b3103925fe2ec85df2aaa16c439e8c43192e25fcaad858d03761ff42ea881b0b6a2974818821123e9302e67b8c0b2ac647ec3fd8ce90bca21348158a74aac72d5ca118c0aaac306ec8da555f967e508c5f8555d87ee4bd2aadcb4717f2508c5cb55598376540aaabc48f097155561f792f4aaa71b941588508aaa346b426d554f8d461ccaaa6c32905b1551e1b783eb2a8d510e34e93510c861404a21554b81b618129cbc1bb272e174a7f2cfe50e4528d61088a34950b179c542522f87da48baaa4c5db1a0d47de1f791f6aa8f40941c755459fc6))) (q (ReplayFast.packedGroup 6 0x53e67a98149250d51267ed944900714cae31182650c8534e606c822c9a5b34e46968d4e9d2300e40db95009a6b1c3c69a4dd79d22375c9958db6a9ef12bc2c7859ea9eb0284051840ea9cb1cbc0f454ab814a52aa81bc1b9206d538e9cf943ca9c3018c320516f809245baa61c36f072152b60928174a957123401c54a9822e05aaa3fc4990a3d51ee0b983cc8edf1dbc1c049dd8df61be44ee48838632220aa3cc32f0d9d48563869214a4f3169c93c5365a6ca375aa26c59503725134a38d53d0ba951362e785d10a4206e412250e5a842439490a5449828210640db812f03c6065ca81543da72e1b92946c701251a412aa19c71d272a1bf29f9c03f00f94fb61e693bd82521bf29dac4e509e2380209fc6430df218843118395027e00e21b8c37106e600e2999c423095e4cca9cac37727294e7e06c80db0d9d4e5e2a7857aa72b0de401c538f8a9a15ea7b9cf730b4e3b4a7f2c7011fc91dde3808776a6df01ac9b7533382aa4c22997cf7f1c0e3e7477788791e7534b62f68d2c98c7318c2ef8c82a6134acc1ca837100714b5650189e70bce273a53eca7d151617bc53f4a8f951e4a262f38a88a5031c7c37e526799ba158c690520f901622a28ccc7172181048e09081230df910be380842ea2bf036c11650dd8e2a1982860c379079141fe10e80e6a0bb08e4860503d816e079281bc5950ba134d63818d40984710941698c231a6a06ec9c7840d065e1d348c350319766158c5d04def8ad245ac64b4c238c3e1a6c16986950aaa02942128c1918461bd469a81bb271e10349ac900325da457a69ac2d30c3e1a6c34a8555276a147a67bc43901cd308e0528425202e10240dd843901ce00ac28f4c19884a02dc1aa8308982f47e49c985930a412dde38087051a852dce380870718812dae332866f17c92d860dd85d4967b04148dd4a75951a176c53c49ef84a60ada4eec49d299d25ce24584d68cfb185c33e4851857e49a415c48058cce365239dc70b0e75160e2f785828fff0f9c90846838642112231bc85b071d160e2c385828be310ec36c84788a5f1c2c4288736885f1c2c3868c1887e310b424893d686d320f4422423b81b6181a053c0a706d208ec67f85db1a8e0fc437d823b014e0b9c1b48d6f06ea30a4383836506de2f4482d81310b3e10640dd85f10ffe540a1f8c0a704760da45b9947c86d3029c11d836907e225cc9f743f1814e08ec5b993ee86d308ec05393ef06d2029c11d84190b1a06ec5b991f9297a17541b285fd273604c41f88383100a226c2ef8fdd180d0fc62c683f1014e08ec1c2c5df17590da611d80a705ce177c68840a785ce029c1b7837506d20e145ea86371af50e1634183850c2e0da405383750a5e10bc05389738df6536a341c369014e0dbca498369014e0dbc1c2842f06ea2e0c3838bdb0df610640dd91f90baa17942858682885f27744b9838506d2029c1ba842e93bb029c1b78369292625ce1c28369014e0dd41b286fb037647e42ea85fd29ea4e6c098905b014e0dd41b7841903763be417386fb23f217f42ea939b02924a5c1b483652a32109c818438585ce527c1738369014e0dbc5ec838516ed0da61b480a706ea25cc4ee89ef0bb2308ca1b8b6a93df0dd41b286fb037647e42ea8553273604c482d87050e0e305a4eec36905ce34724b9c369014e0dbc5e2488382324372341c7231122223c4398fe30d06512482e47e98bbe300a1b4c369014e0dd437d87e90be225cc2ec888292e7029c1b786fb0fd217c49cf47e98fd20da4053837512e617644f749738fd2029c1b7939e8fd3185c05383650df606eca6d91f90baa17f4285939b02621fa4a3c838290cb109c94847e9814e0dd41b786fb0376536c8fc85fd0baa4e6c0a4929706d20d942ef9031084e4fca2f8c41903763be4a6d436986d20b9c2ef8b5a86d30b9c1b4949f070b029c37d83650c2e095c1c2887503761754285867c86d3029c1b782e70bbe2ed2053c9dd014e0da2217c42f298d029e0538a7512e627745b985f1246e0c948cc93f50e3a1fa42ed86651a011fa60539237064a46649fa871d086e29d45b9841919ed17c630b852f885e2d845b28b3d0b0e1b9a217d4372989029e4ee80a706d32dcca5540a793ba2dcca638a7512e634d45b989dd0a5e37bca66897313ba08ec3f480a6866b163ca6a40a78bde161c12b87010c2e1c8c9fb8891111e224c0988865110e3f8c42680a724ce0da41b585f120ba16a41998335009a10bc036907e9bdf176c62b452f84ae33c438086170e462244432887324ce14bc33e4d3593ba2dcca638a7516e634d4a41897314ea2774a719437298534d64b989dd1aa2538ca1b8c1c9a07189c6f74a7593ba0b9c5b995491a9d27e6314953a92e7277420c897317aa05541ca9025037652aa4b9cb7313ba25cca49473b909a3f8c2c385ef0b561cec0ad932e92e710640aa839107ce340c4b98701241e25cc20c815507220e54129873523322194933849f0b3e163c53a49739a6a16ec68189dd2a1e2774332866f290610640aa839507224664a9482e713f225cc4fd4d3593ba466420c952905ce2dcc5e389d102aa0e444fc83949a0727741738d0317b1214642885aa9a072774173841902aa0e541c889ff233254a44fc49dd8bb22772451c701114533de332866f1aba31761ed8c2c91072de44414c2d8eb6) (q (ReplayFast.packedGroup 6 0xfcc6e0491b93fe1c6c48a892500ea01cc0388a0312363b6c0b188c30b664eca48dc8b913fe280c38d8915124a1bfc391888f100e246c37685a5074d246e4ff87192216246c49286ff117227fc38d89150e46223c426902b0b66230a501c71912622494326871b122a1d1c5014e5380ea058c1cf88c307e63eb2501c07500e23bf498b816307e6230a4ffc20d1172249449b89fb8bda1dda45cc20d117224d449287610e2617b449b49f581e6085485e807c925324a450b47378dfe1cda4f8c20d25aa17b42f489bc93d7076446949bf91c617b446748b9841a076445c87610e26252e2d888d3930217b44c948b9939a01cc037801b005222e41ed83f312aa23840b188d30eb60d7415d8991083e1ccc34f894a9323238410680d700e2009c00d88fd12d705641138209026a39fa4a5c69d04f9234e4e688b907b60fcc470820d11a61c64509875507b625541f988e102c61bcc07180e10d921d1c4a585e713c6173c34292ba929701d403980711dbe193477e49298ace26d2469c9cd12aa058c10686f301c6181450c836b0a5e161c4f185e10ba206ec47e48b983b226444e6820d01c6038403885f5117218141b58eef0b6623840b189550e3a1b3245cc71b12aa285c10680e301ae01cc03889b50afe159c7be8eed073e1d247d745f580e601bc1ae82be87370d3c15b436b943217b44e64235928617b44ab420d937e56244ff807300de08341cd89f106d624a42fa894b02c6234c1f682bd04e227ac11a866f13f508d6039806f073627c41b58929041a17d44a5816311a60fb415f86ad06ba280c11a842d12d517d638e83d525e10dae1cd89f10bea252c38e820d2b1227fc382807500e6543cac288b913ea109c46983db12d61c8c1b5889b20b620840be8450846b562411a89fe9b8301d403989859ef223c62d38f7e87370834478839b129523c6106958913fe1c14039807100de37041f083db07aa0764469896b125226147f0889b104223c433289eb2b0e1be437883d1084e113c228833102fa4d2415d48f1ab1223c44ff4dc1ab1227fc47889f52b1227fc6e0866513d53706ac393fc93eb01cc03889d18df21bc41e648f18cd227ea2fac20d0737058c6e088d2841b56244ff87050e46223c7f189f513e208344a5871d2b0a4bb421389eb0e7219bc50186ad13f50836039807513ea27c4ac48dc111a627fc3828723111e21347f181d9041a038c06b807100de006c1cd88f10e323bac6e182bf140618149eb85831fca4cdc2fa896b13a20c6c7cf834f23f603ac07980bb044e394a4fad58913fe1c14391888f109a07644c2820d0cca19a432689eb13f616b42d795870b0a161c2f292bf1d0123c6ac48dc111a627fc3828723111e21347f188910ffa038c1cd8719140618149eb858312d627441f391fb12524324478439b80e601d4ac489ff0e0a1c8c4488873111e0834976866113d61bdc312866f13ea27ec33e95810736142c2f285871d03173c4e84dc183b216cc4c2439b80e601d47f1958913fe4bb433089eb0c2619bc3b689fb07361ab439c8a02917301d4039807107c24c2a237c04124f646f21b5d58913fe01cc038836507a2109c97c82359fca280a106c07300e23b54106958913fe1c141f083ed12964a3c494420d80e201bc0398dc12b1227fc38280e3003600a446985b909ba3b5410682350262060c76f8ebd0bfe11bc8a491c30b1a0f9c23587330b3e3b4c28084b105763b7413e86d30d3e27ea11ac07100ea01cc76d85472b1227fc46985b909ba01bc6e0870511720194106803f03063af48a4845b08d63b5c7b981fd01ea0c5487d420d80e601c446980751db601bc6e080d71d02167476c84810086083449483e702aa25ac11688f1040e3af2106c8d300e201bc0398dc12b1227fc45c80d700ca4a3c4a583db12d608b475e93f720b6083411a836b24ab495403f528f86ce4a3c1d3558983b216c44c2558789624d42ac2c07500e601c438e950f0df20f428f8c41723e1560e38e92f0a1bb187403a807321b94c76350931d0c8d56063568777140555fe34e8e0b89624ad2127c329049e4b823eec2310fba382a973c17d25cd53ae3aa94ea8fff106c3ff415188460542abec6a127611e7e20b879ea6fb03bc9be53ab8ea24eaa995c6a12655530e20a94c2831704740c5533580d64cd2144c3130511424e0349092a08307ac82051cd83de4732973c1ed29514726276804300f90d560c092e709ce403c4408015000a47221a2c355068a039a9d5c32f275555ee0298092a45b108491655798c8251942565577821e4312abac269201955ce34e8642aae304d482d52038d66480aab7c4752adb0c8c93754eb882653aaa74c37906ee1c74976861d0e7a12b4a749394a78702dc9e1556b81b2036c3655569a2be07a2ab3c72f0dc954761e582a507a154160b783cca30f1bcc37a812e804b106405080a301ba461c01254fb8d3a5194a7d842504da0d4ca09935f0c92190c18680a30c42187c02e951d2a0a009ca2455658c3a558e38e829b29a9557e31084af0c811efe07787beaab71a74aa4c4b72a59551e311826105260ddc128553b8df21bc41e5553185260942a94c1a91ffe0af2a8ec75b29c5546e3dc877aaa33196c37e550f8e3a1982a7dc69d0832029c30f86410c8609cc13084af26b253e4a919449a99e5122999c4b72665) (ReplayFast.packedGroup 6 0x3b2a214c0e30c0a08343b089f1046a10a41f19300885305ec039807107be4ca41e693230df6173c91585b11082167a142c20d050a121c1b54285804e006c0b3817b02b2038c302815d041a1d8450c828512aa01cc038802723f64fd41ba89e312ee0f4439d842720890a160b191fb13c6161c29742138e164a4c86541ff80e207fc94f895483ff24d450c807300e20f1c1e6842706ca2664865416782ce10a410687610b6e27aa0b3c20d11c226fc3b0415d850a059c0ff82130ec218240ae871b27ca16cc25f44c18dea1bcc0dd91f9083247a225fc955041a035c03884c082bb057414281670426038c302876103fe083403a84bf1e92084421488e0897f084c03a80e30c0a057414291491f7d057614281670426038c302876103fe083406b807327ca05742d988e1045a0844792415d82ce084c3b093e50b660a140b382130c12038c3028761143207fc49a88bb041a035c038806f00ca238411682111bc23b2c79d817f0e6e058c0ae83f91d32229c38e83b30b3a1ff45098f3d1e860e1c25f80430fb918260b382130ec22732109c167041a084c4e68713090f07644a54213850a059c0ff820d01ae01c4109836b0e36255424384c191c208b41fc8c12890f084c0b384298b664f92109c20d050a059c0ff871303b2234c2db8717041a17b4389895701ae01c411689bf0422058c3938ec283ff08344bb87610e2625e42f6896482cf0a140ff8965050a07fc10988c7122e059c10687210dfe17b44bc871b12720fe41b394c92601084e142896b03ff08342ec821302ce08340ec81ff130223442f388ce83ff059c10984290dfe08340ff872311362084390828500e601bc0bd821108a60cc41fc9301026227bc9fb44298e3627c2109c20d02ce182c0b385e5041a17842ef8429090e1bcc1094487841a059c2f6893f0e3626e2214c167041a07fc30485e10dfe07642f286f307320d9c82d81310b3e10a48fc88e888531c8414280d70b6608b41fc85011e71084e8fc88ee83ff059c2f2820d0de624942f3892723f223920b3c487041a0a1407181670e3618140ff82058bbe257a0ffc3990dfe1c8c44d882100e601c403781ff08a2113c1008331265e0ecc7c08e0d10f23bca0ffc07300e2109c1f083c682cf076424381670b6624f20b3c9bd02ce1c6437f8723111e3f8c0ec8487263e16cc4c94167841a1bfc3918899137a17844a3888f109a201c44887fd03b2121c0bd89d7276624f44c688b306ce508482d84c102ce10a444d882111322184109861101fa114a0b3c20502ce10ac82081fe8983045c2c585aa8853012c0ec807500e601bc03281390f3a1e8c3bf807d085216a46f6858924f510a626084bf0851275e2d98486937b121c142896b8b664f8a4a3c96b090d23164b2842d1285169677793251c0d121e3bb8721050a121c2d283f9118a4c0446748c5890e169437f8131124a52244a145a58e36273a243c28501ae08b410680e300ea01cc243871d0e3628544bc860511c60844792864d1e91121e2d2828501ae08b4390820d01c60fe424389790c0a238c1088f3a890f1bfc106828501ae08b424388c3118a17841b388bf20b604c4aac44878e321c841fc86f5004e006c99481591172121c3a581bb122b106420548b980e2245c60989148b4b0a1406b822d041a1c8407180710bfe22e438c871b07f2121c48a8eef02c6230a243c07500e601c40378eef1f7e3dfc7038f3b0b4a060446d89ff11890a161068487128e0a1445cc5d913cd0a1614287771171260e3ad9226928f121c10685a111720a14451842701c6121c30286f30b9e1bd401584130812246e348852091d7087c0a481ac890f121c10680e30bfe246c2f085df11d5247e2ef893e92371bd43798b610b964082243c7550e32009ca04841308764d4c48f81bf01c6038495d86870d92529405342859236083445c8285090e251c4b585e7128e17940ec891f130316cc4c1496b83b216cc4c049478e361c642f286ff0de6251c4b589bd13ae006c013815902c6076446d88c90b3e12c44edc66511ad26f64a188cf11de26561b3957092d71bd401381bf2041251e38d85e512d626544a185e7128d26562f2896b132a17644de49958bce058c468496b8de647e2243c20d090e204e2ef8994890f204c1064285841a0a1424388138bda16862ef89b8890f246c14286f3041a076446989f10bca16cc2e889bf0376083406b8071004e006c4b588ee850b246c45c85a10e36250c1b3871913921d5439a844b0dfe1c8c948888f100e0e9c142848713fe276a243c1fd03b2276c2a38487098620cc409843293b707644c086f100ea01c477586650cd2270ca2189ca8b431c642f2820d0bce168448f89da8b4308342f388b90bca246c37f85a10e46223c403884d0b5a277c1b383a713ff193c37349df8e36251c4ebc71b0de647e4473c5e111cd168610685e7117217942d0891f00ea01c43aa86f103b23bac4c186650cd2275ca2189de923f1d5437985cf25764bf49d6491b841a1bcc07180d700ea01c449289ff0eaa246c2f285e7124e280c2d185a10b9e4aec97e8933123e15fc2b38efa9407249448d89ff11724ecc3aa86ff0e46223c5018dc10e3224c4378807300e23b543328669125e510c4994dc1909a1bfc2d687190c9a24c2501c71b122a17942d38a030e92394a501c1631186))))) (q (q (q (ReplayFast.packedGroup 6 0x4d0c90f86f50de219142959271084e11dc7ff84091fae0af2295c8a7115621cc3b884b50a561b5239fc3f508fa198c58a921f05821bc47ff86448c7716f458b84f30c7619a458d463b8d3a199458a45bd89e6168c3988add26422c742de869f06ba1a7455b8b150c7648441608107044e024445c8aec8b7b2b7427985a316364c8458e85bd162a1cfc33a8aec8e7f187425886448b7b19bc58e45a395ba094c2de8b150b462c5c9908b1d0e7e19bc58d473f8b462c5c9908b1d0e621cb434f835d156e18ec30a84748c770f6c1f38acf286e2af230ac4271fc9168e398872d0e6a1c2430a866316360d7431d866508ea2c74213873f28622af456783671616168c1c0463b87ea199458e45bd8e621cb4350869904c209c434e863b16322af44098b170b7a0d9c56783db086e48dc7a784748b7b18643848271157a504440087fb10da3f8c3b684b5279216142de850b0bca173c588481384e22af4129873526422c744099435159d204e1ed829b2a1e15643658323087a11d239fd3210e621ffc6168697243e1bd41c8819f202651e2328c41b102513ce56e88391122225c3fe88690e7e4c8458b870911a22c5430a84f30ca2198c58d4651a6422c5c3ac835d28b61b9413f88c30ca22bb425e8b0a89e720e444887fd11a22c549908b170cc62c6c1ae84f3083a22d2468c3f52686487c56786f50de24184321941715791cfe39f8adc919f159457d48bb883609c440948b18a3a173a39fcb1d0e0220e44478fe311ea083439f8b150cca19bc58b8b1b0eb60d7437286b10e72109c460473f963a1c0439a8839111e3f8c44887fd11762c6c3ad835d1162094c1388abd0e720e04213873e917719a433a8b171c162bb241cc83911762c6c4678b1d0cd219bc58b935f1629233e99083f5243e2c5c3788643118f198c58a48bb8e6a20e44588b1506ba1d6c37288b915da230c58e866511762c5a461c3f50a0e0b0245cc6670ce62c5c9908b1c91630d743ad95350dca190c324854f0c3e1b3c9cf832d05720aec1f980570a06024a41cc8b11176230c58d84f311711cfe209836708ea0f6c56744f386ba1d6c58b8253156e0fd4a18921f0dca2b3c378855d16161cfc58a82710c822af424f8501167a3fcc1b38aed070212f44008dcd1cd620e416f84f31f1a01dc7eb82be8e7f104c45a45a38ff63f8c403876d0e7e168c1d248c391762c5c334941f16392306209957708f122ee99088b8916310741a788b1162a22d445cd04b163922d647a820d26420fd43ac8b1708ea11f43318b1b0dca22ce197957691630d3c20e873504da0c144208b1d0c86187430f8b170cd219b458d8aed0eb61b942ba913090834c841fa93431fae0ae21e9c3d320a5204e1e991a08fbb018ca5547a38d3e4d6239bc70d21c9184e18992508c171c3494990468c130b5416680a68beb019c87d45af807e04640e180f30366546c03e45a18a5225ba25fc10b00de448a243c543090a130a237c11903d606ca214c1fb22c10f76283810b271d0dae34893a8850704142a490870046147a101cf311e5a169c760416787ba4ba20aec07100de23aa014c16706d604dc014815d0b624eca0aec42902c61d440ae87610bca1d3c213820d0e2207641b383a5101620742d894e720862562014c36b073200a446188e11fc222443fe820307f25084129807300de0af2101c02911c23f844488873118616e41b5813708de080c141446fa6320832141c58d026e1d54013801b0b3e056421d841325762d840dd850b0d0a103446e82c30d01080e25888d7286e19bc46088df0d3e4052014c5b906d604dc39a8487040624d401484b1050624ba014c93502c63f84447884d126a07640ae84bf0051019607a807e8053038406b807300e2006c0148283125e4bb432486410c3e24c413682d90cd223fc499835d0bea01948478e3f1da60b7c76842838cde199449986ad12610196458871100ea01c4037806525da192449882af0c9a0a0c2d68dc71dea3b8c2c58589008603d492a4203826e1cd41b584870eaa16e40ae8367040611bc0b18991083e1ccc25fc06f00ea142436b951288df127c2588a0f097e11bca1644bf80ea01cc30986150cc2284a237c07300de094c6da820f869e0aea101c36b06ce04dc39a84870eaa058c2dc871103b205741068fe1252222444478899084e1ff4403884d0ee621843a783a70bca0c6c81585af0b16162463285010406061c30880f70bbe50d445a846e84070764038806f0406083c82d81831b9214fc32693fa890f058c1cc81d9041a035c039807100de08b41fc932911723b0c6e18ed50b3a0d9c1088203041e3ba44bb804325220c6c2199151102110a60ec933c86d704dc10692f9123d0a1620f898283ff12c435092b4826f07fc09b820d13f6059a0ffc5a10419059e409820c826f04dc4e68761090e083209bc20d026e24d449b85ed0ec104de10681d9026e252c3b0413782ce07fc0b1828502f6038c302820d00ea01cc038806f00560dac4c884bf0a5e3bbc6e58edf1dfa3a1c23581371dca47ec28f80f51e0219348ed41ff850a059c071860502ba0834038842906d6255425f81ff0c120f6c777460980de05fc1ed8e0683ff14bc039807103fe116c97b452f80e236f42978e9903023a1a297c17f03063b2a25fc17b041a035c038822d12ee36f41088e9902fe) (ReplayFast.packedGroup 6 0x3b4635084b727753a6616984170f3e0c2c08190869d17108413483049d0f041c9344b6b96d62f743348bde9d03172c2ff428b84620a2a73fc1bb283939ae88d84869cab0b4c91b44f389e62c7a729c23106261e5a71fc1f929513836086830c9c1703dc8e44ded84821f726e6c52d25b5372e0ba803305413726216860a9b830d2c14b82be9b7b15dc3724a8f820607a253eca7d151e2a6a6dac71d07a1304e21d880308261d54ab794ea96bb0f349f6817296b71d5420e843f23d52d56167901696a700848b24b3f8d5a2cfc5488b53152e16c43388a6096a72cfc54886ad152e19bc54c4b4d94de178c5124b3f94de187459c86b70bc6029c5124b3d8e4216e259cc26d16671a843214b19820e089a56ec55b2ad92af615c82bb01220fe255ac0f501f203f46ef48ff81ea1b4c47f4a4f8c1a0862519c06701ea0c440694a198e62079219cc33921d928562f493369407045c0f6907293ff120c28892d3094927c634d82d3081a102437c812b26d61a524f7c05f203e05640de840a93d70f548d049e781460ca4abb49e39f5a19347ba49df86360a324ebc3131187193446149bd81d601fa4dcc6c50d9226662ad874e9323152c26c498187b60a6c15c43a59016213c1d286ed0b5925e697f92b092ef25dc0e381c31ca925de72581c91e0525964b28e3292d73a240e28e9292cb3a540e28e8a92bf010403e4959865e1b2a4a5c03302b1251e01e80aa82d7046c0b5493f8646449211ec553047924e62a992cc926f104c23b49358b7606fa19cd0f1067124ce18a907a926319347cf44f589ea466a0c7c11d031d24be01e807c924f1524a5f4917803e245a492c063007212bc39f491f84660b7484d42e7862e0b9a48bc035097124367178e1f1c4e46cc714490982fa38b2483c09b06220b7483248ff86220cfa47ac8270f1d23be58b8a2904222b82475caef0ce22ca2474c12502e52396029901a91bb041c11648d18aa2124c26d48c3a3ca131445cc0111113005c83446d58bda18ce31982110416288a319ca4f04122b6a2d1c5a31906296c1048ae68b47168c58f82071535168e108820b145d14ae24d85d50ba2548432243d980d201ac1d342e7a716222212ac2e716b609545ac866f0cd22d4c5aa861d07b2191412985a287b30b9c5ad825516b219bc36a8b5284ab0b9c5ad8b4d0e0a0f645998255168e19cc3368b5316aa1a7430e953504a6431c59c955f2ac509565a8852b0b6609542d182e716b62d345198b3f1fc2226c41088990ee6137436882112086114c18a86330b3e04c40c480410ee303d4998807e8c67163431945a385ce2d6c5a683d916661c149fb81310b3e16342d146338bb22d3a12ac52b121224341ae875b04aa2d4c34e93510dca1bdc37c86f10aea15dc2098cf729dd09561ae82e716b616cc5198909121a19945aa825516720f6c14d871d0e7a0afc15c8055272a10dc1e4425585ce2d6c33283d916661dc412c82550c662d340b183d916660d9c1738b5b0e0a242c4838fe12522223c40383a706361e5c3eb86e70b12162c3b1477187b22ccc173943516b514ae1738b5b0a562d5433284b116a514ae1738b5b07b22ccc2958b3911721c645ae904b1122223c3fe8fe30ee22cfc3ad88c3156a107c463c7330d2e029a461d03b026a16cc51948b98b46242448684ab09662d442f084f7156a27e401c86a5289922d62f787768a5712ac2598909121a1c7414d93950a562d3c45a8b4d05ce2d6c39d888f1fc114ae25584b3121a24249ca871d05ce2d6c2c6852b0df9225e1299434907314f42b745a38b462d3a39fc06304f90b9e5a68b510b621cfc41c8b5505ce0f8c59c42e78b6a28cc39f83d916660d9c0b183f5167e225c5ae86b705ce178455a4897885a084a41cc5b514661cfc3948b470c9619ac33384bd16b22d4c1f183f50d3a557c59c8b3f09ae058c10881771d8e08b485094408e7f0f6459992f516ba1cfc39587170e2a2ce45aa8b4d06ce16c42da8b4714662d44335866702c62d645a982130d3a10b49ac8b3e8e7f4bd45ae872d0eae1d645ac8b51167e16c45a386710cd62d4c5aa92b5169a2d645a3867116a619ac5aa861d0c86094c1ec8b330bda2e9c59c84af2ac50f661ec8b5b0c762d4c41c875716b219c439f483987b22d6c31d8b5307de1cac38a8b550cce1cfe2d88b468c770fbc138863b071e1cc439791a30c8518ee37a86f90e561cb432143d98c760f6459c873f16a619bc5ac8839167e225c45ac6ad16b9225ea348b5090d310b47f2483988360f9c61686ad0c2a2d72409c36f20391dc638c8b4d16ba528c5a8473f84e21874322953516b21b5633a84b1168d0f6639f8b5b07b21c5c395872f2342414c02f86d516b20db4484890d23ee2d4c3388663168e2d5439e829b10b644a41e6473f8e7e18ee31d8b548e7f0f541b68909121a1c7414d83cd0e7e2d4c3398b470e7a4034137885b082a44a239fc2710c3a0e3c39886428dab0f64826463b8cca19b43348b53168e2d6413885bd8d3a12c432445a38bb22d42295c6f70a564afc2e7452b8c3a2d4c3378b590d5a18745a9866f16b21abc302449b8dee17442ea849b2a7913ce56e84f30e62168c2de863b163a1b542958b1a8dab0fd41ae95430582041c9e3452b95f62c5c2958b190d32231a295c72d0e622c5c39f834f06621b441fa867b0d46)) (q (ReplayFast.packedGroup 6 0x38e2992c0c723b6010497c5113862a38ac088854f22254766274864d23b14c8e2b385e3042d4c6608686e2a62f14f42418510a5cb0cb42ac86c8a15f42bc926c2ad1c5942be857924d1c654a3e3698838a15f389c3268fff1c62138424090af1c72151c262883520da42c47148e2d05660ad4712928f1c55493627f924d0046534a947c3290146041c03789e71c6e4a3c0735291813608e49725075a602086a77dce1f077e38ba1d4c09b0cba38cc03680e901b6036406a83a91b3e042c08392e31c6e388c715853f0da60c4416e92910fe10ea611982530cba38cc32580e901b60104274807f23b61de43bd8e350fc20ea43e18e2b05ba491412d867b297e3bea1d4c1111c6e0ea429f88a18cba38ca1d4c10d1c46044471b80e901b60104325809b20ea38cc1d488a1063238bc32a865b262e387c2d3855f1c714c5e1df8179234f049c9de48a180ce228441d8e1f03d607bc7108e2f077e490283ac1111c6e0104278921d0c961de484183c112bf197471343c184660c5c3cb43b9a0ea01fa1aac1111c6e4c5c07481091b3e044471b810d1c46469c713809b01b603641aa8e3326320a8445083191c5e0ee41e0955086ab043471181091b3e06040f68067022238dc07480db09ce0d542d3895f1c721df496a855f1c5d4c6601b80db09b54c5e29e853f1c6a234471951a7813606040f68317234e22849ae83990a8238b47178e39261711648a2530182f60604931c1751c3d372e18892628fc707ec0fb81f11c3e388471187e31b96367a97fc82d23363f9c7eb8e330c9613a42634ffb8a823fea97ec4fb1c6d459e3a6869122cd4be671682a51c494bde88c8e24a5c701bc08480e6a5b307bc18a883aa5ab026c18c90aca5a70324067853f0a7a15047198e351c7202944688add0d0a38aa88ac313062e38ac88a8e28a547153c2af529f8192033c374810d0a7e14f42a08e2b1c6638d471c868511a14a4e0cb8172a49f123c92743b59c5a0ed470f50af80de041c0d38fff1c62237494983dd1c6638dc240853f09be26742ad80e7061e0ca41968e29215e389a949c4ff247e4c842dc529183da07ac70f93a31c414a3e11883130a7e03f42ad85551c7238d404e928f1c4607c432692e4a51f027429f806d23864a3c41a90ab20da42b414381fb03ee0e6470f87e31c414a3e242909b8c9a13126e5d1c300da38ac07e804100fe1de48418dcb1c4e0c4c11882870732156c2aa8e391c6a49dc0fd81f71c3e49047104dcba38638ac07e804100fe1de4416853b251e192c2ad85551c7238d404e84870b4e387c0cb8dcb11d20efc7108e2f03ea426a947d1010aaa38d2945c1070dd2367c8e18041243912fe2a384bf1c7149562358e2ca4a3007c926521d81ee01fa8fbc3151c5d47ae71582b51c5915ce07e86d30ae547a63268796a387139c26f8d9f1ffe38c28bfc3290aaa1a44367917f0a421d4c01b94a505b146f63a994a4a3670ed471651a383323fc28d0d5511c65466e1d78e2c802f01ac3cd90690fa2005c28a516588020fec35e8ccca2c3026c9b65151835638b28a4c9271c6121be16e886e897f150c29f8e351c6e029425f51238136026488dce29080a388288cc2b31c59442e71b864b06261eac4ce807706621e4429f85411c6638e403a86851c46044c8018e2f26fe387c885900a8f57000c00787aa8d0b192c2ab80750cba389c189899d223247540738e37020e367c27889df1c6a1a1480549df813a14f43c846859c6e041c6cf84f10cba389c325911b1c5e442c70f8685073e38c44ef907523a1442e266899d0ca6192c03a910b0732277c8418779010601fc0bd803b02e604a4a19511b8aae157a88cc6c3101924368058e34901b155c30246858916197432986592a7a19ec3488685121a0cbc3a68f8308920dd437e85c71019442e0bc92c3024e46da87dc41903d143c61528e2c833705dc0cac19b1c5905c68788e2302e206540928e2103ea38bc22d9503045143c60f58e21033652b2872c425016e07a2867c35f0dca042c1604e8b8d3e0d4c74550c78d8e0b0285dc0f3217542f68678dfea16f12542cf4eb5a16e3ad42988e36a16f14dc2948e34a1370c542fa507b81ee4b6441c507381d64a2a41cc52910714196868856e802b005426150458df21a3c4ba4467821e06a4233822ca083042cabd502b840e0fc280dd01b0e65407666385df1949406e80d8c990bc61064576501b8bc2177c20c8ae8a02b29742ef8a6095932fe42f18ac89fe71aa43024fad8d523e3635386049f0338742748fd2993f54d464f4f7385360afa4d1c0a50146028420886fb0ba9267694b8f73134617644ce4f738bb6177c4ea4f43884605547a9497992f24c7a79ec72f250d3cce20994f48cf300f433c89bd102e1e0a798cf3303023b9a752c17f1d493c9627490b69e0b037c9514de586ea53d26d4c6f90c89259678289649b4f1a749ac4da59b4e37946d282dd1b51379616f82e11bc93c0e2cb86fc9e031bd49714ef5803a035477a4efb9c4a18d47184ef58b62024a779c0a30142110ca294ee9838a085a772c031003a12e2771c41d23d53b7e14d86610df20f2240ac0a30142205276ec0a3014237c6209840c9bc7028c05084152439223644691192595369e6d38de305c637c276dc72f0e62500a76cc69f24453b5e01c81bd2a013b4e05180a522f5) (q (ReplayFast.packedGroup 6 0x38d432588d0802f005c71783471c4e04940948127049e01ac2e0867b02e21bf43479045214e38a20b8c06b02e2066c36686d1024a049c09480171c5e170432b8e35005a009c07380e91c42093c08a83c30a261124225834d1c560cfc3f987b925961f020cdc125024e04a400b8e2f0b82195c71a864b236e066c71946578d1a1a4428986fc8b8301ac0b880171c5e04a4093803528f2192c8db8e330336148471a419b805a009c0b880e701d20d1c71381251c42093c2a1819b03d6388c85786e923863e7c6cf419b813242541cc819a80d700b4013817101ce03a400b8e2f068e389c03581251c4202640948127049e045401a87490e9a1bf471c81f70b8238d42a280d30f7a4b2a2e0c68d1bb1144e3a483c312e905c644480171c5e144c71683b102e1144e29d83471c4e01ac0928e210132093c06987bd022a144a00bc1251c4204543ed87bd002e144e2ad85550a25005e3ed87bd1112049471081f5084e0d1c71380990252049c12780330b82192c8db8e33201238a432b8f8d0cf61a4471c8e350a8e170c00b500983ea093c08a80350472458485881b50a861f5c2dd8e3521660b2e293867b05953e3632b868f0d221bf42ea91268b831f6c3de8889024a38840fa83471c4e04a40938115006a3e3488a85c11c6a41748c790088b83049471081f50fb61ef408a85c10369449e3a38606a22b22240928e21068e389c01a812702523e343ed87bd022a38e41e28e211bb24176035867b0d2241747144f8d9f1a38e42a383a91c653e361d48e331f1a150c71a4f8da3661fde7c6953c8fb722240928e2103ea0d1c713806b013204a4093824f01a61f6c29f853d1c6638d48db88d08fb700d40938129024a38840fa8099049e0d1c713806b1112034c01680270a76039c8938e390fee1f6c21380331c6e1ba48928e231c56113419f86d1222a38cc2a18e352366192c8588e290d22195a8d9c6c90d9a1a343a386fca24f15042a38e33222b46dc97e84d69113009c01680e927fa039c2a78e368cbf22242644657a5be0b621a3d1b3068d131e32b865f0df90d1e094812700662234150424f80660c3c1a391270542093c70f812702522232127c02d061e009c1278033068e449c15086b901ce1a9435b864b222a38cc068811523ae47dc9238d9f09d2459c0b18181098e38b47118837054a1e0c9458e24a2cf38248b35247a15e0ab4155810b011e022c7118e2b1c6e242436984e514cd47de2149166a3af00b41878027049e00cc1a3912705421ae407386b70c96445471980d1018e1ebc80788370efe455427293bb22cf181471c51559c6e1ba40858e231b3e06042748082a24f0d1c9a48e2b062a4fd288ac347213700d49985011804e00b408591268a2738e41e2d2cb1c6905b61e2816c849f0d1c18781150066144c2a785590ab6155471b8e331c7238d484d82a1073213941278e1f0b4e10a41e2d011090d093e0198347061e426c150812502520f141df8e2f049e55b284dc5130ab238cc2aa8e35090a156c71c854f1c6e0d1c0688115006a007c013802d0c961394262882f0f72533c965888d025a3882289c02d061e009c0738347006a007c01994cf0a26223415086c90d9e0d7c22191f71c55223632a95188a2700d40168027003e533c1a3830f022a00cc0948595025a387c2938e211c6a144c325865d1c661f4444691551c711f4696f83250821144e15086cf08864b84a294347818e0c3c08a8035003e009c01680331c4e0c6c18983171c5e38ac714909b274a039c9718e231b3e533c20283fb1c42144c16c8ccd068e389492386cb0d92010471c87490fa204a42ca8e1f0a4e060471a90ed2a364b2a3e8c64b018e1bf48db8e3323b64afc71a45139c4e0c5c714831b1c5e101484d85130f8338e428ac74d22ce165430345139c4e0c5c71486911c6a19ec18d8e2f080a388484d8027222638dc06881150b864b2c3e087d10a2a144c24293fb23ad426e71385551c6a156471984850ab638e401391131c6e0c5c714831b1c5e034408a84051c424b2c3dd90ab09ca426a889c54f22293fee0fe8171076238ba408c1f11ff510d639a8e2303da0e6407480d51c5601dc0c081131c5a0ebc7179113089a10d4408877d054a4db2ab6c3191c51544e0fc806927fa1de4006883b06360c549c58e26aa07192c32e88771c655326020890d85463892412c313215e388c07c855903da01ac27f85a10c961354912923f08fe122c71a8e391c6249dc8eb882512dd168618980f904621e5c3eb906d0f9e168471c85412592027448645a18ab2402c9b084d31c6a38c423f85a0a9130c8c862545b832e42828a8ce2901360b743f84eb5a2e6124c2458e3107ba38dc75a84eb22a22972a21c4ff201550b60118092a7fb03dc07d93fca82f137c8c254118cba502627d8990a80703e407a93fd9c4642bc6cf53fba3c238ca9fad19b1c5d4f8e27880f70a8217d29e3d1e1216e134a9dec4fb20154eee2d384c6a7174d2471543399b3e38bc226831501e643c4712804106720b6c16e8e29048e3f9c7eb82d91c66192c34891db1c694db68768e24a6930aa4716533d81ee17d2998c65d0753156426d4355862238ac1d48354a64b13a406880c7061e01cc4ce8485264a192c7eb82a10d8e38a40198e2506220104715807f0ef220b426181791c3e169c1aa932fa006) (ReplayFast.packedGroup 6 0xc8c44480171c3e07ec0b88e330b4e093c08a88310302242415a8d9e8643500c00b8e1f03f605c471985a7049e0a3e326828e8597026c04e8e291c6a155434881bd0a4d0a3e8f288b90991066e0b88e33002e387c034824f013207cc0cd8e2708aa38ac16594030c960a3c71c85a70a8e1e6c41b865e851f1154165819b002e06bc8c381711c660a3c2a18e35257e1982147c3211c5e1d3401684551c560a3c0139403078a039c00b8e1f03e60264034824f022a1e4c3dc81b50b7608ea190c4551c56066c71380171c3e0e7c19044558336389c00b8e1f03e602640b88e33049e0454013802d064622241e280e725c604340888d9f1c4638dc0c0853f1c5a49e48498e3907320e7c9858e2e878b005c70f81f3013205c47198069049e14ec2aa855b0a9e1e6c71a8e391c6e20dc1e242cb802e387c0f9809902e238cc034824f1c56500c329879b106e0b2c2aa855b0a9e38d471c8e37078b12142d384e509850b2e7159403002e387c0f9824f013201a4329879b10961e4c859819b1c4e12fc716839f1c5e0e6414781af006a007c013802d08aa38e41e28e290b42066c713823902e238cc00b8e1f0b4e07cc12780350e6a17ec2dd85c3059638d21e2c1711c66005c70f81af1c560a3c25f83990336389c1cf8e2f1c5a115471c85a7005a009c073940303e6093c04c80690ca61e6c42587930f72045401a83c50e6a17ec2dd85c31c6a1a4429343c5a73e1a441e24455805a009c0738035003e4b3c8a28455299e14542074653802e387c0cd8e27097e0e7c71783991c560a3c0d781711c6600d400f8027005a14ec2a3854301ce38e471a874d259e1a442d0d4cf12e912fe715828f0336389c0b88e33002e387c013802d0b4214ec29f84bf01ce1ba46cf88791c45168671583211c5e500c00b8e1f03e602640b88e33049e045485c84318b4e38e41e1c55b0abd0c8614794030336389c19081711c66005c70f8027005a14ec29f80e71c6e042c3748d9f26fe388a147d4030336389c00b8e1f03e605c4719824f022a00d4072832f065238bc714839f07860a3c0da85470a8616ec71c8e350a4e1afc861419b804e00b40cd83cf81d24ff4a018e37291238aa0cdc099002e387c0f9824f00d206bc0cd83cf01a6403c0b88e33022a00cc19682a107320de4214812f1c721654a7643cf82e238cc00b8e1f004e00b4019853b0a8e14fc71c8e37065a55dc89282a101ce0de4085812f1b3e165421a823a864f1d3411d419b864e38dc0cd832b1112005c70f81f3013205c47198069049e0454013802d0a9e55dc0738e2322aa042c3bc8d9f0f4a20ec0c0854722ce1d3471c432785364d24715819b0656222432580171c3e07cc04c81711c6601a4127853f0f321e6c3fc883709ca1b4c9dd833f1c72112c8a24321802e387c04c81f3022a093c849817b00d21e6423d87930f72473421881b11c46112c851428f802e387c04c81f3022a093c849817b00d21e6423d87930f7246248a181c1239a112c1148e22833705c471980171c3e009c016832d1112066c29d853f01ce38dc37491550222042c71187791c56367c3d283cf03020e6419c419b865a222432580171c3e07cc04c81711c66093c71682ad0eca367a0b8c68f12be194c6cf868f0c960a3c00b8e1f006a0e7c0b88e2f018a07ec0f9815f1c7238842ab84051c5242c48418779033505c601a802d002e387c147839f1c5e093c347864b0b42194c6cf8321073238b40b88e2b08b2221471b93fd0892458471484051c420264834879104621374712916509a505c63478559049e500c2d0864b0ca6367c8b08e29002e387c147839f1c5e00d42028e2109a602640b8432186420c9c7158e2928064582329c28f002e387c6ec87f30d1e168400b8e1f215e388c0f68749202238dc9fe864b1c5a0ad41598e2b1c4a4c3404c8e210cb2194c81a47498c960c8414c83271c56389c7149403252116863a48d9f051e005c70f85a10f823766717839f0fe7493471347c18e92367c29d8027005a1f043edc32f01cd1f06047810b1d6a38dc2a08e388b431d246cf90af1c461a3c32580171c3e007c0bd84ff1212024c15a82ad0566042c7158e271c4a168471b47498a760a3c1cc80171c3e009c01680330e920604711925d1c4e0e7c717832f253e039a3a4c749019214ec01a819a8e9301dc29d828f0732005c70f80270ef2420c3e08e370a824b4c71c909b1c4e0e7c3a48e2f1c5a4c2c08947c1806a14ec8d447498d1e192c14780171c3e009c1cf90b11c5e4964714468f806a0ea232bc4051c510c761278fd71c52026c2fa428f8ab200d4269828f2136389a147c4ff1b3e0c74807877f0f5a41b426e824f0d1a195c71580c9051d195e26e824f0cae01fa346c0650caf001c143431d802e387c01a831d03e63884095812d236e136a18ec4dd002e387c1278115006a009c0b484db0c9613fc6cf818109f6388c71b92d327fa257c3d59094851f005c70f8069049e00d432b831f06420c747138e2f1c5207e404d828f215a4ff48d48e368caf005c70f824f022a009c01680e7110a4b8c074810d1c6e367c711818103da05a4849900f00061dfc278807c8b834d247134513821a388c0c09078851f42fc8ab828e87871eec85f8239068f0e7c1434017802e0ca419781252149066e04184dd09a505c626e879080d7)))) (q (q (ReplayFast.packedGroup 6 0x134c01585591c65119e1e18e37068200ac719830702da389c18984351b3e500c033809b22c242b4325877d079e38c424584d707f710d46cf83c31c6e1df41e78e31005613dc71943cf808613b490e43c3878600ac8b48e32878700ac27d8e32868314ec0158e3300ea0d0471c85410a8a38dc71a84fb2132489435885808683065470f80cf005638cc1839403086a4d8471883411c6e13ec00b868524d90d0621a8d9f019e00ac719830702da389c29e84ed1c6a0f0c468419580120652015c0090682033c0158195832a05ca0afc399001205ec0af9262868310d46cf8307280605b471383130c9a149a165c17b001205841a0402b879e38dc183816d1c4e0c4c21a8d9f2806387c716802b0c96149c84685471c6a38e400b83cf1c6e145423381a903ce089a015ce1f079e38dc183816d1c4e0c4c21a8d9f0a9e193427489ad0c2642344528e351c72005c0158e292162420c3bc91d1059500ae4f38691005654f21e7c30702da389c18984351b3e500c273853f12610ed6033883b215a17d43ca8779217e001c0418163050d0d060b98e1e82db0cb40b68e3700e6267486242c787f638b20b6c073060e10d46cf899d09e2039c1a085591c660b1c2ad8555054238e471a8399079e0ed42d3816d090e001441b878306410d06450864b086a367c27883070da6500c2ad85550d7238e471a9101106a42ac41b87f9108e1e0c44e80831c4605ec116844b11fe0d0471482db06490fee7fd81fb1c3d0ee602184ed20f50c1e1838e2a8643139c90e431da602388a183c5c1063a26743268e3306460c1a18ec4351b3e0fec038807300ea387c18e8e271c6613a419083b912a20e7c7178e2d055e3894118804100fe1de441690830f2e034498593bb1c710ee61fd84351b3e01d471984e900e6389c18e8399077238941578e2c864310d46cf83fb00ea38cc27480731c4e01c418e8f0106420e6438e83cd055e38941dcc28b00820ee2190ce2d07f6168403a80731e0210d46cf8e3309d201c470f80e12616116471c84490a8e4eec356832106c605ec1578417072a00a22d0c4351b3e01cc71380751c6601c418e8e1f001238bcac2831b03f2149c9ae853f02f64c047168e371c4611ac850452789d23e7a1fdc99d086a367c09683231c6e039c9fe84f10a7615642aa855b1c6638d471c9101013a20d4855883720da1e0c8ed80411c4a0a8c71392752162149c7178e290d7a0fec20284011999149e21a8d9f001249d48ec80831c5e0e64980844908be388a25fc48b092638c471a84eb107110d68f5899d00de10d471b810b097e152c0739403215e388c194832f1c5238bc2269119123e389225fc4351c6e042c4ce90af1c4601bc71984bf0a9e039c1968329065e389c7148e2f216242fc3fa913525ed12fe085899d00de1934713832d218910d63f98009086a4b7470f44358626500c8578e2303da10d4719853f09ca230a21ace2d0566209471242c78662156c71c822f00da4ff429d823f048e389471482dd058e03943f183cf83f607f477d43c5a6c213c471888d1008638d49a48e2b0da641ea1e1c55d0626500c32589df221638d219cc61f0c8d0c760798e23063a06a4716432189d220cc41b900f0f0638240028080863b4ff471b80f31c464284a018e2b01e6495471142cb9c62093e280857a84771a6c186419b83e249da096c1112911005e7118d9f0302032406780d1002e01cc0968e271c5638b40cd8e2f26160e6483c419b8192033c0398171a6ba389a00bc99d127e005a096c0730336389a00bce231b3e38ac00b853b01ce066c7138171047610d4096423b9b3e005c0c0833883374dfc71781718e9a04b629d8604802f0cb41978e2726fe38ba004c03502e238cc0cd8e21001214ec2a385431c720f3c71a4009863a38e4004940306420c8c7154009802e387c18e8e3907860024713812d1c5e05c4719864d0012389c0cd8e21049e458432b412d82e238cc00b8e1f0012389c1cf82cb0c9a093c00490951c4d0026196831d1c72066c710812d0256005c70f824f022a009c01680330642002444682cb0ab60a840738399217207e4717874d037a08ea004c0171c3e00240b08163078a157418e8e390642066c710812d025605c47198069049e0454013802d00662234165855b054220ec06980e70ef2403c8fb874d0e3654741e58e2505520ab4945811280130c7471c832103363884096812b002e387c1278115006600246cf90af1c4607b444682cb05420e64849400982e238cc00b8e1f078a0c7471c8321049e045401984bf00120f0e0fc83c31c5d14562a98e80897f0c7471c819b1c4200d404e8e3508ab154c1e7c5cb0a3d002603490930f3643a41cc883700120a843258876878b0c7471c8321033638840b88e33002e387c034824f004e00b471b91d50a9a388c07381ed0bfe172c71a809d10761de48aa4321804e00b407493fd01ce153471b431d804e00b41e781711c66045400b8e1f063a07ec2d3824f059642e218ec3211c4e005c70f81fb02e238cc2d3824f07324d247158e2d28060ab415283c51b3e3894020807f0f060c742fa88370c961b821e2c2ad09d2367a190c3211c56005c70f81fb02e238cc2d3819b1c42093c08a832311120b2c41890b9078a05ec1cf8e231c5e117c08681b704490b2e0cd8e21006a0b2a1e2c3211c56) (q (ReplayFast.packedGroup 6 0x387c01580e9086a367c1cc80111c4e144c00283990022389c00b855d0056035c21a92d30225005e0ca8e1f005610d46cf8e370dd2044471188791c5500460068e33001e504471b400f801a38cc21a8d9f0a8238e432e83c4801b065470f802b086a14fc2a38e370dd2001e00b8e38800b001c713800d032a387c01580e9086a367c0338005030238b471182a50dd204347128e2b001e004471c803b1c664a2c2d386d30ef24bfc8a8406586de11b201dc00d000e389c002800f0056065470f84351b3e0604711810d1c5638b41d782a51c4a1ba407480671fce1b4c8a84011801a001c7138005032a387c21a8d9f0302388c71683af08b64512007c4351b3e065470f8e2d075e0604711845b03f6451471c4005800a01e43bc87e1032a387c0f98e21001a001c7139123001e38ac2028e2925f200261198dca800b00340038e272246003c71581951c3e00ac07484351b3e019c845803b000a010c02090931c6238941cc8168800f10d46cf80071c4a08c401580e9001a00243bc9083050e01943f080111c56372c7148797032a387c8918405266a07cc7104065800e389411880090ef2420c143800d005603a421a8d9f00ce057c891883a8013001c71284351b3e01040ca8e1f005603a403d807f0302388c27886e8800f065470f802b01ae10d46cf800900ca060471186e902da1de41e78e31000e1f7c85f906d106e01ac04d809d1c5237b471a406b886a367c01581951c3e060471186e9079e38c40748067215a4b241658e3926c238cc27391630641001e01581951c3e10d46cf80650302388c374816d0ef20f3c7188063000e210c0868e2b01d21e5c143864b02be058c0358e330da612fc27b84d6800f10d46cf83cf1c6200ac06b80d5001208bc00380390642122c719416d801a10d46cf81951c3e019401580e900ce420c891883b02be07cc833911a80cb00340ca8e1f005603a421a8d9f02da112c032877f02e21f2c71181ed2176178410d4065805603a421a8d9f00f601e4001806482e3116c716416d801a065470f912300ca07cc0fd8e211c7201e43bc9083228a0e64833865680f300ac0ca8e1f03da388c37481fb1c7203a421a8d9f2392020c71891c326c238ca032c0111c56065470f802b01d2036c21a8d9f00ce20ec856908b26de1de485f800701061e5c26e84bd0c9613647194011801a448c007c1951c3e00ac0868e2303da044471b80e901b610d46cf80671076422c3bc8043010638c427393fa801b065470f802b01d210d46cf8e2f03f20034715810d1c4606040b8938b001b00ac07484351b3e019c0ca8e1f1c5e07e400690ad217e20ec3bc806501b6003c71880111c4e0e7c9ae90950d1a0a3c325807906424564719401180ca065470f8e2f03f210d46cf8067005603a4006883b0ef2003c7188011007601047128169847e00ac06c80d701aa10d46cf80090542192c01c94ab091638d48468e32802301940ca8e1f1c5e07e421a8d9f00ce00ac074800d10761de4004908b2602388c18386e8801f10d46cf8043002100360328e2f032a387c01580d70012026c04e8003001e38a471a800d1c4a09043ee8e3100221de4841834721e2389a008c02b01d210d46cf8009079e01ec374831c801b0cc421a8253057600ac7178065001a388c37484351b3e026c7148011000603a47eb84f100fe1de44169502801b10d46cf80991c42027471a800d0006065470f81f9005603a40048181089a436487681c10ef21dfc9b5880f0f4a1f2c71c888120ea17b42194065832a387c71781f9005603a406b84351b3e00241cc80651c4e05b404d809d001a38a471a8247058e38c43ee8e2506761ba4711818102d10cee04e8e3500560264710800d00060e640ca8e1f01b60c1c3bc87a523c238cc21485151c710c1e21a8d9f005603a4278807e82d305a483b90ec858f05b400680030732065470f81f9005603a421a8d9f058e38ac088810d1c6e388c2768181250601f2163c16d013a38d404d8e29001a0e640ca8e1f03f200ac21a8d9f058e1ba4711818123a605a2163c3310732065470f802b01d2036c21a855d02260b1c3d2816902f638b41d683b7060e1e043fc86d3067e0cec22582db04524e14aac869328fe1bf2183c435079e367a163c4351b3e1de41e7416d8732065470f81f9005603a421a8d9f00ce20ec3bc828f02da0f3c718428f805603a421a8d9f00ce38dc37481111c464734715416d832a387c0fc84351b3e00ac07480d701aa002471683ad076e05b4712804109e217d20b6c23f249d01960ca8e1f1c5e07e401580e9086a367c9ae8399032a387c71781f9005603a406d84351b3e060471186e9021a38ac0b68e3123c238cc27383b50006003c8d2806482db010c1e784ed0bea1de40079083050d01ae01580e9051d00ae0158e3300d605b42ab82c71c7105b60158e3300d605b470f81f91c5e07cc71080a100ea07ec997416d805638cc03a816d1c4e00240bc8173073205ec18387792106419c71480a326f10c1e1e18e37005638cc21a8d9f060e500c1e780831c6213741a0c48b09a501ae1e18e37068200ac719830702da389c18984351b3e500c1fd8e31008613b42fa87ab013a01aa1fdc4671c52028c1a0802b1c6601d4183816d1c4e0c4c21a8d9f2806019c24583fb215a027471a855126f10fee0158e3307f6) (ReplayFast.packedGroup 6 0xca434891ee9bdb13ec8b44dd981de42740554dcba0523ef26dec6f10df21d226d4c1530282340a6cfc48b2111352e34f8fea9a531bec37994e70b92408267cc3db1095334e20f835b044211f2668c69d1b79277e4ef85c099971c4c95b4cc98e2a4d7c15292ea97ab109476c4bc5978a2f5264dc29705361b22616c4450819305e2ad86ca982b0cc49ed465784c2195a5f8c6a1083a0d3c9ff42cb883a1d6c1654b0185ce3f5c2044ab39e6237f252fc09700ce03ac8a7457d8a9e15f24f3c4170619277e2a7841d185a484408787da92bf1a5419486cc92a30434116493f84fe0cc415c491f82c61d92128c2d704a124365a485df168d242678f8ed5030237a2173c32b054108e611c82e691ff528455941ada25606b247ad03f0745221621d884b9096539a111c22311090ce634c833886b31d542098358918714fc2b748b98092128c47a80ac916b142c4f948a1869a1d6c03c47f389d61fca444c6710cde337a442c35b08f922060a9859d29e521de43b81bb1f3121e60f6821690ef10640f245af830616ba429c6f906f20ddc256935090971d5423b8add08e920d6709852d1c2120967218ef6901f46b4269480581b208923f9c5370c6a326a214c42905c60b7c78c8ecd089a2fc23f1c63501024d3425347c18a92147a3d8c54524bd1eae0f2805903c51e7602f805b03cd1e6e06a822a8f3344c4a3c84088f2b3d2c2988e5a8f23047c0df4765826a1d7e0c287b120751d268d684d68dd30f9ca6146e19bde45ac67c46938d2a1a3e2aa92cc8d1b34b46c140118022334c34686730cda3612346ccd31b1a18c466988048d0b012407681c524b606ca32fc1a12081195e904864486171a6c16984170615194e34f826b27b117ee2c795628b8b55e4a329209095a54b22e0c75b0d3e0d5c37245a98d56460a2d0c4212611149e6d490608a27191432486f90e620e521ebc41b2431052e1b683d702960e4a25fc3510575122621281e288f3108413489ea88db159467844679622178c678445ba6e6102221ac03500460562218c0a50aa6039a214c42905be0b847ad85371ebd10a621482e31f0e14dc7c544299eaa14dc7ac43fb9dda3aac0bf8e0487a717a469b43c58bce350a1e1cd290bda35221dbcd4d18aa35921daca990bbe29e21d9c5df15250eb652f85d914c10cee8098604862f1bcc37d83ca85970d5c23a428f862e4582123d139070108de3508646835f091c82586f3051e0eb40d788b505b61c64a6d82370676351a11bc2db08321bd4a7a820d0de650dca4981550756167c0318673226632cc0db84ab10b506be379871929b60ecca63828f06ce0eb437a8419048e070437f904b1122223c3fe8853100e21341ec82cb0b0e17bc2c186e70b56228c2d48165084e12241c08383081608dc0258139035e1e742e2809d0ebd0b2e12386f30dea1c64a6d904b111e3f8c448887308320b2c6a586f30dea1c64a6d841929ea083437f86f10e72109c20482c3059e2d5c6a386a11da2557c74843b387661bcc38c94db29250ece1d686f30dea1c64a6d8247075622d41348b64875b1bcc38c94db299a34921d5c42323f90d5693f852a867f10940db840f05e6078219dc8910ffa029c93f825304e250845e343218d320b5c2569192863b058c94642cb85a61854204428f8e3a1c6437f86f10de60b2c614828f0962167c322813102aa094c9fb8b82860f14042cf42cb848e1c7460a866f185e1a9435787770bca17bc60b8c1c858f107c3ad88c6851f2feca7d8675185d0a2e34c82878d42029a123c7190de6536c38c9482847f1a6c1698694832b055ca30806482e309d40ab839482db4d6c1064169823e2c020afc6a104da4d7a067c54103fa20ea03cc41f08f101ae029919e80770c8c36f8362805703ec8ce401788360f4a008ccc919a2332c66d400f80ba52aa006c6c50d9a155434a40078b4e3ada002c005001e389c0038e2f062a4e2a003c00f1c4e4d240088399001e389c0ca8e1f086a367c0068e2303020014068802b01d238ac0898311000e38a47198fd7264a192c71a91cb0d224522008c1951c3e10d46cf800d1c460604002802b01d200447158311062a001c7148e2f1c6613a404184050ef242147104011801e389c00281951c3e00ac0088e2906aa2432008c0111c5e003c71381951c3e10d46cf800d1c46060401580e9080a3884a6490ea802300ac0888e37001e389c0ca8e1f086a367c0068e230302001406880cd01d2532403d87792a264d5a007ce2d000a0c6c717802b01ae444c71b83131c56065470f84351b3e0034711818101a20334074800f1c4a0104876877f0f061f2c41584f100224c2c71c860d113a4c8c96d4011800a065470f84351b3e00347118181005603a40078e2521da1de4841831b1c5e034406d839907660eac14591d90c964682007c00506260abc715400d800a00ac0868e2b062a38bc1888e290626389c06881951c3e10d46cf80071c6600343bc843125fd0036015810d1c56001c71980050626389c94592f8800f001418a8e2f062238a41898e2723363f9a002c02b01ae001400392d30dd1001e0028435001e00ac08980071c6a00349de8e32800f065470f84350a8a001a007c011000a033c0ca8e1f005603a421a8d9f0222043471b8e230a82003c0c08e391c4e38b4985935d1c5d004600280cf032a))) (q (ReplayFast.packedGroup 6 0x16ac11a820507aa264c4a140d182360342261c53f098514be2ff85a70a5d0a3606486ed0e96081406b807300de083411682111baa05fc747813b82aa00a2068c5bb03650326039807101921d2c06b8957045a3af2064c20511c6184c06480d111f2231437681c103b2269c44888990ffa1dcc0c2803f00fe1de43bd908320e20a343cb80130462508409d49a781c216ac7f089c88c2723e446285ab0e9608d40ec80d700ea01c44ab822d1d8e184c76082af1d7608c44d38fe11fba42a24d3d0db0409255e471820491f30814471874b01ae01c4037822d1b7d231610288c511c7084410648c58e96035c03a80710c9a08b476345abaa4603843a58235040a035c03a807300e223142d588e10052083411689cd07aa08444aa81631d7a193476345abaa4616ac11a48c58b56284a45fc27113b51bb6070820d11f2548c2d8816d0e061d2c014820d0dda09c433290ba8ddb08343a588bf040a0834039806f04221bb245ec3ab114b1bec2cf45b78d423faa2d5c3ef0b6d038610680e10e9608d401485df07de26d2215c2690755038621580e10d5a273c7f284272b0a2312070c20501c21c6497685ab13850386039807501c603848dc871d128621a44e745ab8cde272a215c42b0e324bb435685ab04191bb660a82ba8b57177c4d8866f134d10ae7f0888f1fc616ac2139585141208147f088990ee61c143a580e301ae01d4039807111c622f44ab81630856083411686050422061c75e8ec71d9622949ed45ab80ea08147f0889b1042223c42688070e0a192c3a581d901c201c40378fe511c62acc224895702c64a646e283a11de21bb42d585470c26113a559c74b046a0f540144a098e1608324f1c669141126fe062807c846b1d2c014823511cf0554a614235846a1d2c10688bf8bc222fa3a5c5b32a4508d611a817b005108d60bd80d7045a08d410280e300e601c4037932925e6055410682111d86239c4e681630b4e25542d283c725e21d2c30248e780e208341088ec300de01cc484899311ce0f1c97884270dfe48024c9c39f219926360aa84231317167c37d83908b6f16dc0144235a626081407080d700e601c403792f50892262c1068761046a16dc4df822d04222424559839f1d85262e07092f5089208140ec89e325ea01d4039893d1326262c21690dd1319278e97a807500e643a40ec893d1326263c21687570e561c544c6c9e3131943a697a86d121d20764331898ca1d3038c070807500e61c548bb50d989623b42102c205041940f6110903ca1a30b5c20750c780c248ea862c69b05a6484c20683750e861cca861c58d1fbd241620386fc910b104c21d94ff11090e6e85883f300de01cc2d985b5026e4ba40ec93b327ca24f44c59435286e094c1cd8904a177178447b50b99ebe19bc57e50b187e640e2857c5fd1bf5088e1f98222835b49040d6459b8246166c7134027806a009c808915b13d5429e2968870a14b2c4458585ef163d428e244912aa0cf028407345bf8b7e419c5e3509b81fa426a727c097013a393a84ec5c70aa651fa84dc0fb1e59306e3828c1aa12b14f4296856d21a202ba849cfdb0b3d423637e8e438b2a164c01c48259c86209472285371dfd422e2aa823e89e7177c2f184f29d4b3a946fe5089882e4216169910288b7116c2084a5f82fe297a7afcf5f16061784682491b8aaa246a83dc1bd20f31654097507781fa13ac947507581464e0a836c09921f141a611891e8a0cf2f6c2f78bba95b32b646b850618bd2179c658505d8876413e2098408a09317344f946898dee1a242ea4d999b3236743318d90a08b533c43d503f81be146c80185d2a06b2b743a75029807e03cc0c1807aa043026c18890ac8b0304442c040798eaa10ec03c4f998d423e6499584aca0230f5491e50098df6163c2c8885b0755124624892708c5b2c4c2ec8b1c85a30b44316953091eb23d422849e786a61094397873104da279a7fdc5e11ff52e562ee8b949ff717642ef8af89fcf177c57f4b958bb62bea52bcae3172a04d452b4f9f84da0d4c4f3d5332442477c4f34f998c82482413c86489f1b097413580389f17137403f4f8788a2206c40e87fd1126481a573cae70bc2320a7afc5df0bc62c6a43ec6f906f221f27adc31b06323dba7acc26d24fd28ae54b8a57041628aa7aacad704222bb26b3c12702f1306e3838701183511b66968d66829b15a4236413d827a053401c4e2583d63892293c2710a4d16be0f585ae868f0c6c1a3470b8e1651124f8c41713e13cc620f904e9467026c519408381ea020a740c0331d013c6620f93c28f7f07d43df4efb8a864c12717c4fb1c5d3be629493168afb04442be4ef78a7e505a472c65d25c901ae0d0806a82e310840b8403b822200ea0c6c18d11c92d6e1ed8b5a925f03ac49749bd807a26f20c9c19311b90dae2aa836a88df070c23740258062009269ac7211a693ba6283865e9da31a648c9413f884604fa748c4191d213b361bc93ec8be31cb42f84eb581de490a740c01f2899160e38585829c73007c8944025803a009269ac7011a6938de2098ef89c6b1a84a094e3386ee5262718c48b216d38be2a590d6994f329c65d85ed196538b686382be9c5704048ee4e2982024dda713c05f209138960768ee882d707cc0b54e23862647a24a3c2df128d388608e81729c3f017424684b89bdf) (q (ReplayFast.packedGroup 6 0x1c644424ae995d6176c574427584ea178c2f08c989b8b19bc7af427595da177c57442358842167c11a85910b1e09d413180389b7f0d0c1a880e69943178c6504a0f922e24f24c9cca30bc62bca297c5e31885089606d822480f314bc21d8edd132601e2489c2210bfe27740dd8df080f314bc20f87550e6636fc3518079141e52740f4407988763b74507807902061af44894dbf8a5e36fc1a780789b7f14bc507c21f0b7125fe4bf8a0f0a5a14a47344a0f9f6a14dc736406f80de4da429485371b5d25fe7378fc10a623eda3dac3111edd1d7e81787b48a5f33e46098dbf0ea247fc20c875f0d4614bc375897f0b6a2d8450785df14ba2d1c5fc8211284648e48834a0f8cc61adc65f497f92fe36fa3afcdbf0e26283c37584190b6a2d846e28c9914ba325410885d9192e06ec6d494bd02622fe40b1875e9b8b1d448ff869b0e26176c1eb81bb0b1a55846d4849b0a1604c437e85df06ca33041c1880110da19f2507c36f02aa283c0324dbf98262e5c33786ea9b5306ecab090af073a4e6a694c36f0855340e5fd85df17f133e662185df189133de45e83cc996738c47804c158cde304e65085df1985053e0a78cbe972f328c2ef8cc496c32e6c2ef8b9695bb32fc2ec8cb48dd71bac65e4ac3857a2acc15c4ab5857a0ae402b8ab38212024a50bc8e92299284ea56914c9423055480845fb8dee17ea507cf4302aa09d4131955713bd264e1fa8992941b34a49d685ce94130f9c1ac94eb06b6089a4f1cedd0b370d6c48940c18206030200dc01b0b35277e00d909293bb006c83a49db8036419a4ebc01b2119273e00d8e42910b006c44249cd8036389a4e5c01b2011272600d90349387006c7c6413d803604f24dac01b1f3126c600d903e934f006c822487d803621f24c9c01b1825263e00d8da89167006c459484b8036212a4bdc01b13bd255e00d911e9103006c440432180360c82429c01b10a5168600d85a08863006c21849558036340a450c01b114116a600d85a89287006c84c400f8036003a49ec01b249d1f7600d87dc825b006c09647db80361f6a498c01b286524a600d8ed6924b006c90449138036448247ec01b124923ee00d9514868b006c1a248f9803655da47bc01b2405238e00d8adc8b8b006c2e248c180362302470c01b1d21237e00d907e91b7006c4ee413f803604fa46bc01b2891234e00d94aa9193006c67b437180360dc2462c01b266522fe00d9308917b006c9ca485b8036216a45dc01b299d22c600d9500914b006ca5a4861803637da256c01b095920d600d92588ec3006c887474b803649ba376c01b24c91a2e00d93a48caf006c8f1463780364752309c01b20050d3600d834c8be3006c80240e78036039a01cc01b0071160600d8fda8a5f1a1ca5d452791d20f2a235c753244d1196211922687630ec40bb445f8e36006c21f8cf887af177c659439f8bc6177464b439d882e43121cdc2d3158608fa1c7c6fb16c1083600d8e43116200e20ecd39323fe1a2c9c8416d8832485a0aec0e30df9053e2ef8c9c826f0df41b7815881c7006c89e40e1803618da06bc01b04be216c315908c819302dc84440bb8d361cca03ac01b0cad01ce00d939123f20b3c7214071a34e05ca037c8351b5500a63ac841b071e1bd4395401b8192006c1fa80c901c21d2c00d80d70b6208343b094c302aa089c0ec94eb11a5006e00d80c900520f9c1eb402980360f5c29780c90052107c1ae80e300ea01cc038806f02aa0e5c42c8f01041a49f405d83fb1252053c29740bb826e0574470401b80524f94064841f0a5e006c05d83e708d60f6c23281d9276624f4383836720b604c417e81e881774f9429780c906ba04dc05d88df0cea232205dc1d90a5e038c064835d0b0208344c7816d08be02ec977416da7ca00a4039807100de0f1c49e870702da3b9c7ba8dfd1d4a0e740bf815520b64eca0b6c07100e614bc064835d131e038c2c0820d00ea01bc0b68eeb1daa370c776831b01ee1584498416d841a01c403983c7127a14bc064835d131e038c2c0839f1efa02ee2b3897a805304dc01480c907ce02ec0b3c36f10b102ee06483e70a5e02ec45d86512b06053c29780c906ba285c50786631425057609b852f01920d7446f83e700e601bc33782bd04e2235a05dc137003603241f380d70a5e0d3c05d807102ba238448988fd139a25540b18e41015226d20aec0c9041a167429385e10a5e03241ae88fb0cde23da09bc0c907e6057409b816c829f09c4064835d029e059c4f1814f8cca19bc5084137826e053c1cd416781920d741388a0c826f16cc2f880c900e601bc09b81d92766059c49e8897057917c61f980c88a5f14bc07045ab8eb64882297c0c900e601bc1f382be87af16cc014439b81920f5c138839a87d3053c2dc428d87d2530c0cf94ea846b22941ca420582aa22f20b0c4130be24d62064c6ed01c2055406440e18e9600a2064c6ed083203843a580c911b616ac1b788bf072904ee20c936681930584102820d04221d2c06b822d01921bb4a9180e3005204ec1838235051a16342974161840a0834108874b01ae08b406485ab0dda00a409d82351fc22264430828d0b4e0584308428d80ea01bc9aa8ddc82c316ac106820504221d2c01482351fc2226c41080c902c2035c116828d03b201bc29f8453156a275a11ac28d0192) (ReplayFast.packedGroup 6 0x1cf40488017155e09f2013c721004e16e401380870296056c0c289fb030f2e6c3398bd0830b2e643398bbc82b72e943398be2804f021c0c2802703122eea013c08702b6061401381891571009e39e871d05362674013904b1926223c39d8fe514222f1a0c2c08702b606140c38c4b0312178455d418793f6056a0c2c73d010e01e438e829b133a0f8448a8889012237047b982bd06a60d7c42d86ed1571056e043815b03122f6a0adc08702b60624562415b8e7a1c744ce8027192617645e7858d1fb6263c37e4087810e056c661818513f631a43398c44830b31e43398c4882b7021c03c86a502b606146348c6718d6412c44888730eee19f42f288b50c0506160ad808700f21a944fd8c7918fa412c448888f10e651ac39e829b0e3a2674649873b0eee19f463785e51169056e6318087810e1c842dc8087030e185482588990ee61c0414d81b90b0a056c5858a7f026a55c4103818506ca26aa0add04b1136208444c877306fe1c7414d863308a6176419888930bc22c241ba90050b1a36d476b815b1d960aea449c5e114451616825888f109a1c0403c871d05361a942c283751c7106e614d871d0371061e0438187084e28bc2d18f8708a220744498fe1151204d45874a2f884e01e43528a2f15ce34ec6be8fe111221abc439867d0c0a142c4f9948295cf26745738a8904223e1c09885d91fb634ba573cfe11136208482185df14f528be6b88ee71545061e39e80870536267476f8077011222f46da815b15ce168c8048fe111321dcc0c38a9b0bc228ba76fc08700f21a9457385a31dbe402669d85e1161d3b7e14d871d0e0a3f849ed8891111e0cc43fe884d05761614129838106ca38e66da86fd11d24c52573c73d053626746498ae71a76177c6774ae78e3a26743828fe1111e21342c286fd131e3f6ca4144bf8a0a277a043c08715ce12fc3398cf8897f12fc63c4cc398a219cc6444ae780f2222421383e1012237047b9835306be1bb45738cc328d535962c68ed699872a542f08ada889f178456f408780f2222421383e10e3a0a6c4ce844f0342066404383cd1e0238c445e4aaf80660ddca3d488987c21c744ce8edf0ab21ac4073895701163dca0a5c3e105361c7448a899d0295113e14d8f73057a0cc4129844e8ddb0dd420c80a70d721bb23b8c38517a111e6255803883130f5423c414b86da052c4aa8eba80f301e4332866f031238e46b942598ab64a520ecc55b0646039a0c4c0790cde19cc0c48cc30e4232bc4fd8888831301e433785b3155e359469b8ec10e0a19bc54b867318fe3f84103889911364f6c3b9882108a2109c18a81d907aa2f5c09a93f70312096412b87709acb17845574c938df622f4586c4b324152abe55780790cde16cc6258b1b13f62c32625c29b18952abe2d980791b8a3b0403c866f05361c748048aae97732ee45eb4bb18bbe33aa557c73d0e3a26746c08d43155e324c7f0889b104217648218d65084e16347ed8bb10282273281fc5ef1fc64cda81ac143007140461ed835b08e524de21b8936a00b0dd41e888e925bd161638e85850dee1beca8783d10976056c2d6491586f254120dcc375200a245203cc0791a622bf46b686691ad21c7414d8cbd037235c42d9900986ea1064a5e8443200b23a41e85003888604ea0dcc6691ad23f84447871d05363f94213837502761cec6a34147837241e2013c71d028e108c1b6899d004e0f5414d947a9fb71634719859f096612ac01c89310c4a3a0203cc0791fb3177c6874a11884e04ea361c6c30d82039a03ccafd142201e27ccc15d014d3e36282859e9de3050401c4ed7a8c2454a71cc72118b3177c80c4bb19fc222643b987050e7a0a6c4ce821127b60cc415d80770112061c45e89ab82b636d23d9c5df14e1113e7ec844e897f177c62c41d985360f1c38e90c102e501e657e8079086e04ec3348ec10f6501e657e86691c722bf420c8675133a0a6c0ec80790d6e1b04a5d94bd0e7a12fa0eccafd0cea07641f089ab15fa3b5c5518ee7084e04ec5d84ee78422114440e88931fc234fa76bc29b15fa312e1ba8fe5084e24544748db493570a6c20c899d18961cf44d586b70d8252eca5e84bf814e18240db89c301ce023c25f49ab9d8e109c09d89aa83b32bf433481d91c7338e421384431fca362271cc13b0f6717646a941d983b21c741ba829b079a056ca0d8443084e3b1c14d8e3904223f945f1904324d6207412987b3057a3b2e03b81869c732a8c54a8a8083b3506c21386750e4238e4a0d842708860a6c38e8375079a05bc390875d08822bf44ce873d01223dcc15e89c306c6029c06d860503b22ec454a85d91a4d3b1e6448a9518d13b0621b83db283538e64448a95195519468258c8888f340341378479082a0dd44ce871d05360f3471c80e112aa46b4a87401786da005c3288ebd823a0f3275dd50f235a558a0a5c26f029532f665e8ea58cea35b2328c85b0ca1305660a86ea9983529c6604e9186de0f9c91646e982aa1ba2501c17d14053a3e0dd841906de21ea736cca70bd217bc6544e699e86272a721c1630425333e0b185ef0c1522264638ccf11123372713c6b90d76039a3b2c2070ec92ba648b89de918f01e43a991bd118e09d21cfc39f15d137f63a98df79a96231e20c88c680f301e413a491f8412247a650cca115e137561f98ee295d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114c8138c63a7e230a205ac99d29a602d42c088bb111a039c04582ba816b017405a80510af63176792938098234ed470284e91f79301e1fc92d705812b563d18aba959b35642f38d3e95772aeca9a827115761ab4a9a825329f62f1c55d86ad29f6005c56a86ad29f6005c5bb8acf13f62b325bbc5e116ed2f1ea1a8ab896ef178c6024ad59822178c56a4abb814e19cc57e4aaf8bca4122376cc290bbe301a295cad10bc6301a1e6c1bb0a55068e2168b808277067c0d18476802f267400b813b0e360f3430f86991da2557c25b88bd0dfa51942c043cd8276110c4ce801702761bb41e6826104e61604258871b155e1be4492951d023a167a557c017027626741e6826104e6160438d863986ea1bf21e6c0170dda12c409d8639155e191437b859f088654dc71083cc955f12c44ce869d0d5a1d4c35a95332abe0ea430195528ddb2cf431cc5b3002e04ec390899d155e18e413982610b022aec25794af0dd92aee139871b130222f462e463982761c6c00b899d178e12dc25788bd157618e437e85810526110c88b4abb802e04ec1f08643157605bc221953a955f1c6c4ce869d2ab62ddcaaf9465117a2abc62ec16f0886547262dc63d1e05312e06d83629777503415d4ba193ce38d25bbc69d0d661ad43a983e1133a433c0734ac5a2f61af428f499f91be07a2429c61d25d6122ca6a45f385820ebc15d43cd8c8a192437c872d07990f461af8cd0879b1c6c1e8829713710e4e2ed8b648277005c1e6813b072612c476884b510a617cc334873997a617ee2ef8bae8be7005c1c984b1096a0f3409d8bb8872704ec1e680170726144c2fd924b2ac90e4e13883928a27144c334950c8a272e843368be4896b09c4289413b879a005c25a8669027612c4768957d10a6029c498458599ce177c699444f8bbe178c58b429d95fe1784680413b896a19d43348017053a12bcab28cad1a6a335464e904b111e3f8c2c28cd50e72267c213813a853b12d433a8669089e0a746568cd51fca1ddc21385ef027704ec65a429d802e12d433a85fb053a49242cf825306ca04c42f993f70e0a32c2227c017096a19d433483cd089e3b444ce871d0c3a0a6c2fd9563053a4bacab58e33006a008c26880e713be0c8c1c6806b1ee516162f18aee896b0f3400b84b51da212c42c289eb8cda304a2c2c3cd002e12d44ce8ed10d32557ca328585158912d61e684b5002e12c45dd8f5f16ee27ac69085df1b0127ae39189eb188b346c2ef8d7893d722443fe8c65111e3f8c4398619110e0d944f544b5879a2eec3368cd7195e33748258777112217942f78873196e27cc28584b497770f345dd8ac4979f177c6b94bc7933a191437b86210c4604f42cf4bbb879a005c30e88530bf62ddcab1829d095e094ca3a48538e3a0a6c975855912b22674a74911710a52e664e785ce93d710649bd439387261cc44f54ac59ae6177c68a498184e6098401c48538c3a1c7497584cf10a5144e4ce86450a26188431181b890a71c744ac80711b690a7630e871d133a54dc25b84af05391bb613a86751ebd161630e84b70dd90f3600b869d133a2604a3285c5003e12c42c090331302005c34e84b11fea26742e2801f28ca16041e6816f158a167a1e6c981002e561c37884b12a661a744ce85c52afe00d4429858517760f341598b9897770a9c5ccc3a90a1116164c08017133a214c25895870de254cca8e85750aee1612587c99d095a24943204b098d524b32573d39f23b90e4ea32899d07aa0db41388643072618840dc4add91de081c1058a929303005ca7d82751302005ca7d8ad98cda24c649889aa958b04740ac805f15752b06a9e85cc861350641844abb933a192432184b712492abe4ce8925127a4d42511c5e71aed22ce9a5899d0b8222cc16545ab86ba16aa4c0c0170d3a4e34a9a80630c3a1c744ce955f053b535414e86ec922b2b042f18bae916b178c62d47039642178c685444f95de178c64e40798ce64ee200bc01700f237f422746518bbe342a00bcafd0cca005c4c089aa889f24542278d710ca234c47f0888f207e53746a3444f922a519c5118915155e113c32887030e46226c41088b52086109c09d93f10eed22d64fd8a808ca3245457e444f922a22d422788b518d23b1c3288427111e04ec81f8c70955f288c336891513f616cc6554a2f8bc22afa511c915002e36246b48d3d152a17642138d53027617845904915802e199448a8a111aed24563328017122a288a4d5c9ab162d288e4d58b171a02176ca6e8d48922b2454332801714461784517904b0bb2226c4109043084e177c57f813b19e928be2ef8a72944722d400b86650bbe316a508c5df1a3126ae2f18d009303005c4bdc665126317847f349158b66005c332867319aa005c3328673197e32b454a85e1084e2bbc09d8adc916b01e444cc413086e3172449cad91a8d22260c583c6879701740f4429f8e3a0f241e5829f25791dce2c686fc8e7b1cc4ab3473b976e177c5ed46ed8b0224c230ac1352149180e2ba857701cd161622080e688a731e450a8c70887b23a490641b982ae40d20c4ceed030238120a5c3751256149c3e8402780c654ba00bc0790d5a009c14d871d133a0f6c1ae897b13023dcc02a801702962abc74387ff04f9052e1ed835d1ee62674444808b087a021e35780e6802f01541ed829b0e3a) (ReplayFast.packedGroup 6 0x177c62f82b904224f722bac16326c604c43838723111e201c2ba8087014e31fc68292150bb636046d48d4c835f021c32d8bb9041e31140d785ad952e08162ef8a76835f1c1c391888f100e0d9c0b183a704fe50d412993630262213444887fd040a021c0d78c650b3e1b9c2d686f30dee193c30b84bb0cc23612107cbb11a6d06be1b38707040a021c03c8163074e09fc0d785df1a1e50dc12a8505041d06be38382050aea021c03c899d1ada1c0ca1b81af16ea0d3c1b38d790c2e127c25984ab10d6094c27b850513f20aec01c827f1d020e9c6a688090b0e221a32dc99d00f215d40aa842313962b3c2cf84b3095622fc13dc25f11ad08160438017040a061e0c38c2e840b26742ba8079096208140438bb904cf4d8ca1a813104a6167c37b8644840b0554102859f04f6099a25ac079096212d22bbc9550ee5129e80c85e30aee129a0b8cab90aea19a403c865b02e11c0e6b686651ae5196e49884b1002e54dc44b80b4894f2ca43328b228033006441384a68cab176457d45778cd219bc3814575810e3d7a281c5e115a11086258957c860b2a8c524842d14a505c685c808780f226740438305084205c40aa8235096612ac13488be82e3005c043817112f60c1603c808702e2267439080170d3e0d4c18285c11db61b94281875315e209ac12e85750b660fe4a93825311ae2b2c25586010e46173450a85bf1f863f147dc87770a522eda2bac5810aee40bc1be9280860b1b6ca52808682e3021c2ba86af00f21704356801702e2194c32a8d29060919564ce825d1666235c2c08955099a12ac24e94db0a450c1600b8079010e15d42e081710d5a306c32983530d3e1c8476d899d060a2af4167865d0caa196c46b85810dfa12ac1b2859f11b604c42e685e50eee416c39d417180f2021c2ba8edb06a61a7c4ce87ff04d23a2c1b7817125660c341678039115a133425585088fff021c1a985750d5e1a7c03c8edb0b821ab400b8721133a2ddc135825d0b0216cc1fc857706fa223415f808f0ffe109c7f28b068aef16cc0ac80390956277a2bac0790aea15dc4d54b77a81e16cc1fc4b33806a007c21289a7836e269a281c3530d3e057c13693b11c6a2bc47eb85c10a060aea565c42500e606ec2ad91452262103255dcb910cca2e4a50ac88f1fc6416400b8acb157628546108665183d2bc655e8fd7060926ae4ce86b101cd194e21280b90ca525ee1a9869f08423a2c7eb826917751ffe20b8035003e23ec16680e687a3267447b4087814e1ffc3a98079133a021c1e888f6810f021c4d5897b15f926ae57e866513552b663328a8087870f0c2f493c48fff029c3ff4acf87ce112255dc01715752b2e00b8c370cca30f23ffc7ff160d2aee615866518511ffe03c80170ffe12c425a9533131b094c48acbc701691ffe04387ff002e2bf4a3680b50cca51a44d547ff810e112c57e84f30cca0a72363c37d20f5144e1ae82c1057e114e19686c688930554211898d07220f3625984ab06e1021e05386ad160e021ca36801710d202d65bb80b485332554330422388920dbc20a900d23de1022043c3cd00f2267420d87ff07ce0d74806825f04de021c2c08227011e114a043c35d0eb626740488223057e0a640434453857e0dbc44643cd80f255fc55c9473002e02d457e943704aa177c55b40b59596177c5674079816a01e41e687210022114c0d6c271133a06b2229c07908a602d403c83cd0e420044138899d035a2b6203cc079016a0f3428980a680f301e413a466d837654fa289c01708421a7c745826906a63f5c18682bb05720fb496b43cd816a144c1e6814f0cd2304a229c0b508a632842f186691939144e1e680b50a262e7c3328b9d0cda2bc44f34513879a02d4289866d084a0fa43d18abb002e2ff43328bfe8cdb029c289c275079b02d4339866d079a144c5ee891515cf10641f449158cda24521e6c07915b219d433680b50ce6361468a80171872176ca1a8d5d04a616341e64079816a2b64573866d0ce610941f4807895cf029c56c46518bb6177c6a440798ca201e24f3c69f06a6279c9d8826d15aa0c343a98ae695b302d456c4af1884a2e7c33283e917392b5634f8f9e86130c24182445395de19a457843e9a9be53ea19fc6b5054102d61f480b506de10ac22940b5816a005c19f845307d22d846818abb912e005c68187070e422aec60a83530d3e231c212899d060a0c3416780b911ae1604a57848d0e465584447948129063f8c2168e6d208d2aee4ce86a126565524aaf88d6867f114c1f480b5133a1e8c60a861d0d424cacaa48b332abe1904470803911763e0c2ce833e84cf099c2c04aaf895e00e20c2c3f303092316a7d827488a702d413a43e9816a056e0538274816b056c0af80b4835b231425a40b5816a19d40538f5e830f177c6064185883e052410f81e9035a078a0adc0b50cea19cc7ec8cbc816b2aec0af8abb016a09a405a872107d2019205acad50ce61ab400b8c1b0e46224444787fd1fc602d4129815b030e4cdc5578184830f508461b41859fca4cdc229842d18c5056e00b8b851722056c0c394a3030902d63398abb0d5a005c56a8c1b0e46223c4038fe3082e0d4c34f8721133a0c1418682cd059e301c35780b50046163c6348c6b816e039a634c8ad210e0aecaa5827f111a41241b28c691a26178c5934c69a66e)) (q (ReplayFast.packedGroup 6 0x27cc53e46e9a09a1bcc2cf46a380ae024a313c0571fe251040494157882a055a30dcb310bc6347a0abc8e702ad15d60728959285d12760dd85930a3a175224bc6870e6511966ba85df1a2d11268af8604867309c419c441b81b2036c36643e78c4e186a1e2c32306c50e4699f8f8082af40e40ab431f85820c7c15e42239faa29920d7c1af1b3106e610482071901055e0ab81b9201a09bc134825f01ae16c46f1836f298616040a183910446553419784088723038c3529280871710b405a41b986de0e442ce85990286035c0ab85b10eba4034138826904be378c39981b90d46125c315849d0a3a0a3219dca99041629620abcde32aea0cec1e280d706de088c80680d902ae0d2c12f838b16020afa1e2c33b01ae0dbc80694c30446097c13881430372039414683c5258e1a8c39987250eb90f1630289f287170e2c1e243c380f22c121c5c7150b710dc60728c4a8677403412f826f06e2035c1b794c3006a18ac2c0833b0a3a083430285570b3a127219dc035051b06fc43d40d780520f9c224828d01ad06be0d786690cde36220b3c3c3076d035e85883e702ce055406b42a3911211ca06bc0d7086e378c0a1881304de09a412f83e70c760a8c19d40d7902609a406b875b08ca106c1f380d724220d744098de3071609bc12f80290b02089c5678575011e38b2346c505057d035e37480d681c353642e840d7805216c4582868d005216c438f81431bc6204c070838b04d209bc44980d700f1224e0ae8a608d1b0f9c9558b05102609c485c433b88e64ae4346833b159e083416c468d949e11ca266cd170bc62caa1e1c4cd0786198c9f88acc87870f0c6af85e71a8113362668663112513361e18d76892f133424b928088db34b4346846d0bce3512568c54f24f9299e2f38cee88cb119405343eb92ca36842718977000a0fac0e28e888c531a5c37243eb9d26138c74a4029805218a41f588e694cb336c6518567198900a61f3802894c3106c3c88a4c949f05a4906498b8f225232327ca6714ba159c5304029a162106c014815706b6041c57185b88053106c5278983005218a231dd41d086e146647483c68053293c858841b0052487c955863b26864bd4568826f04be1bcc378929b0c9e262c578837102860d241ad8519093a136491f9013041a2ca456585a514c92ca62bc839694cb299c532866314c529de53b8a970aca29ba568c41b243e1bd42ce8390887b10f46f44abd82fe3baa527d0b10b72293c9558ad0949f42c455e85b886e30dc45274a778ac615a453b4b11876e05342b4913a95f34cf42fa80eb1cdd146628c80e695e31d649a1932108e910f67bc84e71ef90ec61d8843c95c7106c1f5875908f900a61f5802895a34d0c2894acf81b2089a176c2ed2a712b2e7368ca720c2331a52fc03f007a001223ac2bf05ce11d2510c0f30435272e15294d491970c5452f4397939613c42758dfe82af49a40498157072d19566e58a2111963812314d0b10b710f166f1836f298618a432a43b7878a0eda55ece910c76106c351922a8c531be43138629149f06e41c84a3d8cd62a72513c5631a3d0ede69b8d810bde0eda1e2cc55078a0eda510d34709be37fa50ed3391f89272e70284ef1f6d19562cc86fc8ca3194467a85d91a0117764e586550bc217746784a158b1a28264d2848d0ba927a64638ba493cf1d4c56a49a7934e00e24e5c5e30bb6177c58849ab82be279a2d0c0a71571098e13185a0934b1634a388dfa932b08245a1497b840e225a0bac1751bad251e0a98141124924c6a7894c4827f4aa435086430df204fa402c8050cad0c7e18f82a082a31a7409fc151027d24a651e85df147523ee73490f291df28942ef8a2091831a841368237263a541c31081531de122fe3a98d4a87670ecc53948b5aabe135a0e5c1cb220d195632a8af8912f2b8c1088b1a911b23bc56e88b48dcf1b9c9fc93af18f10a361468a0880e74a940394881883a40f2432c0eb128d1ce607d873888933d0c224439b882e0e6a42cc0351d01213604c8e4e90130eec6b34429884e10a23ffc59911011f8e76e88c08e2301043f143a58e220e92144c23105110c8605183208f671c1c4ca479781f24b62015c1f100551dde4d189288edb1a6c74c473983e2293a381d4ff11f51b9e56f8a2704222c5232dc41728a9193e8a3817506e6216230dc49d0de619822d6d2d7061915d61138107111a0afa25ac5e314d510ae3ae954e81c30f9c20d86fb0b22163c070431b943a1784523420f84da0d3c1604133887626e2043c149091101e609980870cd2005c03c81719856177c6044079841e05c403c420f810e04cc33780170dd904ce03c85b3026507fe9f7947c826707fc04386690cde0c6c09987b3152104ce3838723111e083c2ef8ce51a1a2eb44d489a50265083e3838723111e2f444f489ed1ad634c4099c367286a4d8c0258133041d0e9e62c8d68863701e44ce831b02aa272c2cf84b309560dc421580a68637021c33781ff15f9099e0b18864841f201c0b19299074e08c418d87970fae1d8c30d85890ed907fe03c820f02e307fc25a80a702e1083e03c80870cd212d425882670e71021e03c85b3010d06be6c786651b2d021e0438017030e06bc043865b1772083c2d680170e0e196c39083f9286a094c1b38723113620844478807010e058c1d3827f0aea) (q (ReplayFast.packedGroup 6 0x1ecc142866f177219bc4089437030d20464088254909718d49ef4345868a4222409cc19119120462ef8b748d270d3c20f869305a642248f8839b04d60974206837d0fba075c4ef47b380ca1eca3ffc035037d1ece4c680b48bc7167c1c5c05f22ba05621bccb530e7d02d605a83ab15f90c764638ca4853b47c482b879e816b005c6e2806506f20c7455c80b528da1994339827507162c1c356829c871751a457d93cd0b6629ba18ec37900ca2ae42ef85e3016a0d9c3328673089e09d43568b0b160e0e2c18e85b314490f566df879e86f30eac57e837900f219bc3538f5e86f30eac57e86650cde01e41ea87ff1ebe005c03c83790d4a29cc57f87b318111ffe0328bb30d4a2eba214c06515710de61f9835d254e1d6c03c83790d2e50f21bcc08b06b60b0203ac02100e909de2ec8b94827f09dc09f4331866210a214fc379053d116622c89e28f3b156c489479582821ffa3b6cf53133d1c9603291528e2303ec40846ff88962b7203ac02f00e91b1e06d89b08d7f0ddc43e46bb89de1c42342c1eb0d091a5680194da8d271a6c3cf830b1e32027c05c83451192422c37c80e3036e484a32dc23f2116147a327c40514310d161cd8555068918b634d82d31c4e0032313c75b1bed186e085943c8aef1064a5d457591a62e6228cd4b713b913ce0789094899b06f450a44a78c3e1a645848694892f1bdc4a3859e86870dd42098437246e0c941a14491a1825492211c43f0e36212a20ac7551fd10fbe16b88d687db1a648ff43e7836e54fa1eac44b09e50dbe2b48cc70aca342213dc7550d324aea134c2d30d25098e62e8509118d097e49289d6846b3b4c0a84195822623da0aac79d2265054635f86bd01cd050e7a18155046a12cc25582630071035e088857a81533b4403c406581ae10541b7806507aa1c7414d943920a604741f6406582a25554032815501ae054438c806501520dbc6f180d7032a050c2bb40a984f6525a032c0d702a21c641b784151bc6530c032825f04d21adc1529025015206dc42d893d235a4b1c1f340a982a2035c35b806504d2530ca1380a887db0644a3d41578c4e0aea06bc0d711ce055a138d3ab0d9109be06a8092841b34442ef8d6e82af035c106842302ae09ec1379431160909be21186c4841b108c06b900d04de378c12f83ef2986050c10680d7201a097c13794c307da09ec138861b164a198c2664423aaaa12421f7c0d72986403412f826f06de48b420a898b09220fb61b78de30286160407186fd28ae1c4c0a843958f2a3d021c4c569119d0dce562848d22f50a364bb896b0009035e24b8155092e129c1f680d708460f5450983730712051c1464373892e108c1ca8373051b0fb41f7828d0b710ec6981932683730cb415040a9882a0dbc032902505660fb41d883ef04f606e40548a7483730fb41d88de307de486c4b1857481530fb41f783d504f6035c0df80350a4a146411481b92936196c32780a90c59196e68385d919f5193e0028da302fe38f22bac0650d8e216a28ccb4515ca2fd46478c6118da31dc05481630a1a3912253c3ef04f6527a24bc3ef092309ec582442b8966486a1e6c76d00b20c2a1e1ca770c9d09ee13d8271075749fc03c43438a32102a106cff3041909ee00b827a84a3084412843398ab6257a13dc0790e4209ea146cf4311f6055421184ab079a216c1ca427b882a054423590b904f60194137825f06de48bc6f180d711f6258c46b427b82aa42e2128c207156d06e61088207163906be2ef8c52835b33a463741a3837206bc1088b1c82a30dbc6f181a304a206b41388150835b09440d680d702ae10541b78de307de3a3c1d588fb04be09bc4d3848f09561bfca4f8723111e3f8c13d86650ce6335462693d717fd09ee391888f1fc6519ca4093d7290d0946128815707de2c12128c0d7035a549c391888f1fc651b458393d7016906be52c81b915c906b606b815707de06b403c81af1d1e527a0d7c15707de0f0c0d6c6a50347068c0d681a304e20dbc20a81af01ae4acc14641af81ae068c19c827100ca105430f836f04a201847698143155d068e21580d704f601e40ab83ef07da129c1a182c3035e366c6ca8d8d192230fc6ce8709034506be0ab83ef085606bc06b815707de0fb4215827b094e0d0c16180790aea196c35d8d29092210b456985e1186112463848b811026125c24846bb9876364c38681a28cb7362c6c38c350c324f5c835867e868709a4032836f082a035c32d840f01b20d0c18181d7226d15d603c8c8b0cc6321a253c079094e2ab46488c3f1b3a0fc41088d7e894f15d40d78079094e029c3318aa7187640ac59544a780f2129c0538ae4894f178c630427b8e4a035c6f1836f094e23ec1d584ab096609ea253c15708561c941f786bb094e525a35dc0d702ae0fb420a836f0d76378c444806524361b1c255885a911316340ca836f1bc6055c1f7814301c64a02128c25105ae0a44a2a44a782ae0fbc21584a68d7752b443d4497840e2cba215c42b04d20dbc1d5815707de125c1e1457580f222246c68b7d186a3644643923127ad10ae06b8497082a055c1f7842a851b15d49e58c1713e60a3224bc0d702ae0fbc20a836f0eba1aec24b9454912703941504889990e30d42168d9090272aac5c08aa086770cec516472582ae0fbc1f685b8871751b41c58b068e3f) (ReplayFast.packedGroup 6 0x2fc08292571f9215fa25fc0ef2041123e2a4857a88f314f4294889e878b137c46140fd81fa44b43f843bf9046143a00ac7a5105a169c2a380151c110bfe021807d1c1603cc791415585fe05521dec41b04590eb654d8a47085a29421cbd1ad07510dbe3198a7e862f3cfc2748dda856f457c86b42a7a96e4e3a149c0d9232109ae74b8ddf02fe3b22103cf550412081c624420f89b2135c06d942c831b18b426b416794d22aa425e8a88823b1d4443f400d823a0034408414b886a056445e8ebc823b00342dc87172862052c49e8a1302ce047437c8f0129aa13444ac41678e2e201c4b1859f156a289c48b885a829700342dc87170112052c0b3820f25ae16e438b82cb0e55059e0a585b90e2e00340b3818d00a610d467b41678b72258c38b859f06ea245ca3d414b811200342dc87170296059c107c14106ea51ea0b3c963041e109450b8166841f50c451382b7133e25448d8810321f5052e00685b912c6083c0a587171c424c42107c94702cf2744a2b414b811200342dc8963029636f4a2b414ba862059a006c00d286216e2006c00d029616e438b872b0e5a1cbc149829b0b721c5c2bc82db011209ac0e082a70b3a16640a98141072e1a542bc8601041e1b14565815d1c0e3ee47e283bd008603dc03f85a50ef602f43c380ab1ce10a9e2dc87170e561cbc153426b8af20224135859d099509ae2bc826b0b8a12fa135c57904d629940b342a7942e0a5c2c68694852f15e4300820f07f64c6c56583b713ae0dba0b3c2290af2180410781671596381c75681831e750a4e15582a70b5909ae114860104d62b2c7038ead03060eb20b3c60104524d949b885a302ce16fc53e86d50c29059e50e8e06801b0a6c2dc8717011211e4395800d25ae059c16581530282166438b83751f31059e96b82a70b7215e4149859d0b32014c9f5809311a6552c0b38316852708a496b82a70b721c5c2bc82932436167c300826b0df61b9c3a4829715960c5e7b08e711f721fcc7e2429793c6199c33886ff14ad0a4e2dc871700ae12e41ba848e801b0a6c2dc8293077e003444483c50581003638b872b0e5e1cb414d8297052621f450b8a2502aa0c5c37b840500190efe2bc83bf086a2bdc265c39704e90efe114829b0b721c5c395872f0996486c1078dd7077e149a265c57912e612fe608827488f34bd42dc42cb91ba5392135c1671e7509662c685dc841f18042bc83c314fa3f120c5c54f0d99022604483db0c7504be38d843f09210226044829b025e0a9c531927f07b616f412c86c4825f022453183db041e12c47688342811304bc1ed8089055618ea044c3db14c604bc044843707b611cc44183db163211ca044c089097e0a4c0a38f8c825f04bc9a1801707b62984582412f94c60f6c097871d05363dcc403834f057a24ac13e412f87b618ec0c5812f0526298c1ed84370826149c378826b07b60d3c1a1941d212e24dc396835d0b361e4428d89b084d7054c2ce814100720d241ad83db0b363884265953b0f2a250c284418b8526298c1ed941d086e104c29386f3031606dc2cf8b0d08f1062e20984370b3e12cc25587770bb9051e379895e825f10dc1ed82bf14c60f6c239812f1106404c21a90ff09b6434a097ca7707b611cc14b818b062e0b0413582cb0b3e12ac4e188bd025e38a45478221028e039c300853b02ce381c7d88eef1f3a3ab473881f911952a3e80986cc94ef0f6c0c5831705262894160488383a250720c5c3db11d211cc0b9812901c2180400f818b0526112c1cc82c104fa107416585dd0382079c17981671f1e3ec478988831d5929d6019801f04f929ce7bc85471efd29964b9839694c74d0c2dc49e39d563a9c26f8ea893af0edc2b28b108d7f12c424b864087132bb41c48b1a8b8b48fc46884d7092a173a211c76b0182509c16042598e36108c21f82590e6217144f186bf28ca007c86089d70c3e326a530c41f0845221638d888494b30b847c44a3d947a298a527c7170e561cb495a935f0c3a0a6c9758ecd09162602516c2071615149e1ba85270815289e38b880712c6289613e873f28b9047638e811c85a3231c628414b85a2052a316c4351c6111061a99089016e16a2064c37523e20b4490984410c5618b41a880c8942b388450b4a138536267a315c62b036e038c4e180b9061527ee396873108f9278e12c85ff252926c619c89f284bb0ddc12e49a782a6431c2cf499fa33254924c5c8e901c125de68e8d7a8857054c215496ba9a235fa4b1c71712bf1bdc37d8b5c928f23a4469493d8e2e0a6c312837516b924ae14d871d003e0224259947b057a1beca2e491397d6198c5f348fb9696095c5d248e784ae2dc2408c71b10210f1620d83c48447088c6bf8a2719b50b461ba844323e1097612e82d091a7163407048cf9a46360a444c05f04f9052e38d844302950476a1c811d28f521f615e82c1052e0d8c7fe8a8e90b7270c659893c9023110c495480780660ddc149947a8d2743544de441580ca061e3d98187082a11763ad8d4a882b061c03c866f133a1ecc20a845d17ae2fb45e08a95084e1a4a22ec7b30cde2dcc391888f100e22443fe86730c62305403c899d1022177c617869300f21a6c7f5834f133a109c22e952b04fe0afc15c805504a609749ef85810a0a51ba408cd051a4227ec675441580f21a6c20a418780f2)))) (q (q (ReplayFast.packedGroup 6 0x225e0bd88971211258e49e88bd1efa03a42b6852d1cc2040c2b98f70800722f47be8f7f0a8224f40058e6101fe040c0808f710ae637a40338f1f117a3df42a0893d01d2210c001906d02f624244afc8e91e11000e033884710861df4015800300f901fe49e88bd0ae63df2005c8bd1efa3dfc2a0893d01d2036c04b800b1daa01a40fd883b12bd002e45e8f7d1efe150449e80e901b6036406a800b1e3e041c98c8de91ee200f403f8783105615ca279cde9007a22f47be8541127a3732005c097117a3df47bf8541127a03644b188230056019c000800b1bd204247b8897b1ef614b4279851105b60b8c16f867b1ea247bc7b7497b80ce37a4047900a92c724f445e8f7d01d2036c4afc843127f15b429b893e92b301a476a494b9d3a230c7bd493d917a3df406d893d09d624fe8f08f76927b22f47be84e51ef124de78493a31da924ae0cc8ed49227246c7b748cb89d23de2461c1c1038a3c2408f936a917b044408582be916f101478448b1a2e24e22451c1f103de3dfc9518f74914324bc44fc17b1212060c44bce211d3922262ce8e9c910b4e2474e48679e3e37a44848183228e3a7213cc2972869097e0dd839c846f10940dd83751846103c42c849b059e097c13c90c7046d218e19b94508413082451542358d9a08d436447e3835208a2253c4a71da10d5e3968425016e3834872410588760d5c20e85c10a9e2324a3c810521091aae35587e28613107434d82d3073627c49d6855508363fe418446bf8d7e0fa22c3c58710cd0fce079907c874315340734187830e4882173cbd70cc62f4203ac06505ce1cec2d88074830f1404a99407580ea0b9c032818717463fb4a1f8beb29f60194431418780ea061c15482a500ca0fdc1f183a1111222141f94889854a0aa40c3807507ee0f8c1d0927f0d890e8613f80650eae0e84ab992210c460a4c15043a1911227a45c58b9f16fe28e4196842d02c60e843ba88af24e12226444866717c62e4451f8b85177a10b425e8163074a22a49384889970e2fa45c98a41177e10b40b183a10eea22bc8658bd2910b22145cf866317392216338866b17b90fce5ef8889182501d61f9888507c61c4c0dc905f0066165c03a488580ca0b9c39d4771814e08a21f9c73505ce01943b88885112e2f745ef866b07e5225e1f988898ce2199c5f2488592262f823b8c0651bfa2ae239dcbb50bbe2f621f9c5b113d10b9e152806505ce01e41d586a716d50b9e032873b00ca061c15283ab002e2aec1738b8728d22f4a173c06507562aec00b8fd70cca2e145e8842d016a17644518bc90bca4e42124c0652a21061e15283db030e10541d58770830f0f6c0c38248849700844a542499fae06e4124904e830f0f6c1738249084e0fd40328b891fae09fc0c383a10eea22bc5f3927120ba2fba0c3c3db05ce00cc12583f500ca2f9c152818700ea55cc5f5866b09622e8a0c3c06507ea0fcc52183db0ee201940c38b8902c62f0a3b8c3f500ca2f841ed8065082a1dc21b5c36b09d213946ef436b9e8e13c46ee4239822e012c11c43399e2e21da16ac7b72319038e2dd86008113029c008d41d110a06dc73f841306ea3ccc22f934311320dac1ed8ec1246e0b5416b8e55086e022423b901108e61cb40c5806501c63b44008901912fe49cc9ce805100460af4998850881c7005c8dd81e900c2038c19c846d1f8a3f0c73882230a5a2c3c80c408986ea01947998885043e0222442d343002e2c121b5c41306ea3ccc22f889906d648da441ced1099521f602d957290b7094c49f43a38e1a0e8c90790469023187438a89ca87bf0f7c53047f18ea216da343c3db1109147e13683aa88b70fd445943afaa86069c289432d992a177c654429784a60eaa143c5b50de6457c143851f0b1e16442c686fb0dee165c2d894d5101e0cb41d7829721ae116c36592230e5e1cac154873c88b7231c46e8c5c852f4a4c11486b70d4a1064399872905960a5a1d7c32d0de6457c37d880f045216442c6872d0e621cac0f389db1bee23e446e8c5d118e55ac343845b075e5152143c5b50b2e08a495a8ed1050d147e06a85b5045909be00e826e85f31a749ea82f90aaa147a17cc81105f21cf434e93d5257e190c9a8891b00c61c0a132c27904ca00e21aaca5f00f90be61aa82f90fe222dc34e93d5014a502c4c04355a57e55ca17cc69d10fa190c34e93d5014a0d5439782f910b521f634e93d50dee187ca9e85d086ab1a749ea80a506aa154c42dc5d10b2a26021aac5211da2018c45842f98b9642741aa929d257e0be46f780a526a2123403188bb0821204634e881124fe098434e88111da249fc2a492cd1f5a37ec0de87dc9023501c49394b88fe7187cac347f18d4e50aa3bbc77726a2188430f94070a111ddea00861f26a11db60c08e0a8dff01b404e854321591aa631486ce8413225c104897b18fd185635280788b8b263c2cf45bf9c06381c2e18dce80b716fc265805f00b6015403185a50146029c30485c51bee167c2d994e50de61bec8af86a52aa2180c28445c5814617140f084050d5222822e2c2210b5116fe2d280a30b5b1a7435f45a588320fa412080a700ca4e7444484db0c121064354876d0b71149e34e91fe862f0c5c27084ef1bb9136e3ab8df689970904032827c868b10ec1a2423fa4261be411f436988f20da428740bf80b6) (q (ReplayFast.packedGroup 6 0x1c44ac9090801f018478f893d117a3df4074800f1bd2042407f8f711cc24d842828f7900da14fc0bc824d0b3a3a740f080450f0202ac3c283c910ee3dd2126c0611e3e003c6f480ff1cc205e42828109000624f411e88091daa15cc0458a1e847b3dc478f8f7508e644320bcc1c9111104860f781ed1eea202476a407f83920ee2007c0611e3e01fc76a81ed00ee018c0338003117a3df407493611ef214fc11e81031ee21a4c3be90211ede0934090809d01323dec784812b001d0486001807700c23c7c9b08f79047a040c7b8806700fe3b540f688bd1efa14fc07480630d261df48108f6f024210047ba412180ee018478f93611ef208f40818f71117a3df429f806300ce1e5c3bc871080ff01dc031806700c23c7c001893d117a3df40748809024e05e47ba837700fe3a7401f936100fa3de43bc853f047a040c0078f711ef602743cb407f8006049c0c8817280c7018400186f90dea05ec038890880c3000c37c86f5020e37a403f8f7700c205ec03886591da9018603f8f7701aa036c06c874b1ee2195c73081071bd2000c37a86fb127a22f47be892f0ef21f843d8852d1ef6123422a953d1e1219ec031888b038e3a740908061007227341268f51248a3dba031c00301aa0b8c7a8806311751ec649e892f0ef61e1c00186f50df60354839937d05b63d440318725095e22ea03fc0d501b603643a58f710cae39840838de900061bd437d893d117a3df407485370f623c2403f919720e6071c16d82e31d3a3d44090805f139a1c9423f8631269d01fe06c80db0cae39840838de901aa1d2c7b880030df21bd437d817b00e23b540bf8e9d296e048403f82db05c63d444e6901f093a029a03fc8bd1efa14dc03f47b181b2036c32b8e61117a3df429b80d50e963dc40838de90f0221c43c28823296e14543c8c5bb0f211e0600186f90dea1bec16f87808f23143c7bd4781920a3dba388cde90d2724f4877468d88023dba2b9c685020e15cc78f46859bd219660bf88888b8f37a401e8097127a03a42fa457382fa222227cc8bd0a723df21dcc8c31d3905963c88f088007000c45e8f7d01d205947bc806d0a7e13e473083b90212041c7b88f1f0ae63ddc29b80490cb23dd436983c5108a20f43c385c70b760c9a32cc1071e3e04247b88097127a22f47be80e9062a07bc36990fc8ae70ee40838f1f02123dc427c8e61012e22f47be81651ef214fc036800301d215cc2968f7b091a24e422a85bb1e1216740f58e9d08de1ef406989130f6915ce1dc81091ee213e473088bd1efa05947bc853f127a03a42b98f5126fa1e3c41586d30add15ce1dc850502123dc4001893d117a3df4aa588c70c7e1b4c60987530dc90ee627c8e6102ca3de46f483b9117a3df429f893d01d226f401e877b0f061e1c41580ad0abf17842b643b989f237a4730893d12c6000c27c8e61117a3df42968f7b0a6e3ddca9080d501b603640b28f79047a3c7c3a58f71127a211c1dc85670c0a1a9c3468c12877322f47be81651ef214fc49e8572847b39846f488bd1efa14fc49e80e90402124c1dc87c9108e157c7bb86590ada38942968f09047a3dea32cc8bd0c1e3df22e3c0e9271202b477d894a8abf07348cb44f9927a03fc0808de91e3e0ee4877800302023c7c0818f7101b61e043fc84f9112a157c7ba44f982063dc445e86d31ef90f26213844d0f2e11cc4ad43b99e3e227c6f4416582ca020e0418e6082cb036c00193611eee24f445e8f7d01d214dc1dc8f71021a042478f8de909f2059446895511ef61d1c41c86d11ff105967bb88bd1efa14dc00191b70cb2552ca5b92f50d6e1d342dd85c900f20f247848ced2586303c34281651da913e678f8847108a1df43c384f911090ee600193611eee22f47be80db0da61a4c27f8de90bfe0ee47bd88d10b8e46da349d23f0cb2203a001c003097f22f47be8f7f0c1a3c7c083810d057d01fe49e869310e1000e7bf80031ef2020c730807f1e3e041c16484f31ef50b260838de9007a22f47be8541127a4b6c0868f71020e37a404b806d117a3df42a0893d01d2036c29b89131eee3dbc24683110a4219ec16487e521661f9c3be8793259224bc0fb8ed502f6257a164c2df062201b41649245045e3d443ee8963097e07dc0fd8f09024a3b5203fc09700da22f47be8541127a03a40f8807f0e2242b42498de902121b4c7b8407f917a3df42a088a11bd204247b8831506223dd47b7807f108a20f43c388971ef6121429687b1116d225e45e8f7d01d20364348891326fa3d448f782db080a225c05849138a6e246c2468f76914322f47be8541127a03a424988470a7215b2249c077040224f43be88a08107040c07f82be80073dfc00180831ef6124c49f8e610206244a49fcf7f0006020c7bd8493127e37a408489139ee20c44489493f819a22f47be8541127a03a44bd8f71021a3c7c49f8e9d030607248ba892e92f724f403f884712c71df44de493f917a3df42a0893d01d2036c27c8783105624fa44bc1c51e1113e603b893d09f224ba041c8bd1efa150449e8963108e21143be883d0f0e020c7b88103021a04247308f1f1bd214b49c48897125d13e60bd8e211211020e49e88bd1efa0c541888f751ede020c730897b1eee26f427c8de892f7143c2e188b689f3036c24584f909a5020e49e80ff020237a478f80832052) (ReplayFast.packedGroup 6 0xb647bd867b262d003e730800f00aa3d4431a8537009202bc41484a8815f002c78f817b0f1245bc0e08b1880ff4a4c76a400f80163c7c4ce817b0002024c007804f1cc20ac47a8853700fe20a44b78481067901fe29b80f10f12211c2af916e809f15044718f7e801f398429b80f100163c7c0bd80011ee20ae4369800f1e12013c2b788450f0e45bc038c1c1044d013e29f853d0a823de47bd92c51efd003e369899d0a6e03c40058f1f02f6000400790770ade3dec29d85410fb63dfc7ba8431159e0ca40e087bf1edd003e29b804901e2211c42288290f0e02bc16d82df1ede132c31884a8801705ec000800b1bd2003c76a817d1d3a01ac01580531dd23de47bb8f7d0902137c03280fb00fe3c240278e61038a01c2027c00f1daa05ec0be8e9d001637a4029800100563ddc7748f7d00d63de424084df00ca03ec03f8f090236026429f81ed00d20066000908f00323dc415c86d301fa0bcc3da4019856249cc7a88f6f009e18d4119801880ff047c0ac81c103ae3984038c5371171003e0bd88e9001637a40bd80011e12003c74e81c3023205cc016801f0126141c27f8f7d01f60184031cf7900da14fc000861313ba3dd48408f6e80c300040b9801f012613fc7bc85071efa14fc07d84dd00563ddc7848e9d038608047bf860d00fe398485188ac8057141402b8ac305622142007c17b1c41002e03b8201113d000e3c189bc8003035400186f500c63c7c0008e6101fe37a400581c1001e05ec0c188671d3a0db402c814a801f000473080ff1bd2040c7b8800f1efe018c78f88bd1efa24f4074806100563dba030c06703e21504810877d21dd00ae0008e6101fe37a403381031ee2003c7bf80631e3e07c445e8f7d0c1a150400186f90dea1bec074890508023c247ba8099089a24ca005c00100c23982000c00f1efe018c78f88bd1efa18342a0893d01d2025c27c856d108a210c42487870f96002c39c80ad0002011c01e802b1ea237a41588f71066602c2005c0711d3a018c78f800b038207140b24071917a3df40078f7f00c63c7c3068541127a03a402281c900fe3ddc03886ef015901c600588bd1efa036c29680cc80c7003c7bf80db01b2195c0868e611ee2018c74e80710f76033c3c08f0903ee071c08c81b0819f01c43c480d901b6195c73081071bd2002c45e8f7d237e429c7bb80cda59a3dea038c0631d3a036406d86571cc2041c6f48003127a1df4497817f01063b52031c00b001e3dfc0b48f0903ee000c06c80db0cae398404b81071bd200f40868f71117a3df40078f7f0a8224f457c831506221a347ba400b801e000c37d85bb0ba222f47be800f1efe150400184031eea101c1ba81fd1ede002c73080ff020604046f48f711e3e28cc306844d0f9628840bd88668017000c2018f75080e3dbc0078f7f03fa22f47be854101d2002c7b8810d02123c7c6f4806709264b52005c003001607042038f6f0136100c7ba8f5b001e3dfc0fe88bd1efa03a40388de9020e3c7c3068063089a072410d8e9d02f6014c09b4071917a3df40078f7f0a8224f401e933c801701c40054083824e4a4a038c00f097d002e0388f1f020e0184730800f1efe020c066800b09e63de41648f7a810703a445e8f7d127a003c7bf854100c239840388f1f020e37a40868f71019e01fc7bb80030bee020c76a88091eea0c542e340cf92c6215a038c0611cc222f47be800f1efe1504001893d01d218340f880711eea202476a807f1eee020c2fb88570f524b9c4444083801e3dfc06d85a723c23de203fc5370dde45ba038c00f1efe07c445e8f7d0c1a08040308e61000603a403182170e7205ec2268f7102122424093817280c7003c7bf81f1117a3df430680970a8224f407487c50f9a215441585f9113a15b439a86d10a5a55ac7bd86911eb6002c41d806d1ef1018645e8f7d001e3dfc00180e901fe040c0808de91ee23c7c033860d00c220247ba8473089a0c5439c87c512da033a030c8bd1efa003c7bf81011e3e183407f80e91daa242443c87c90efa1c42007c003127a22f47be80611e3e04840078f7700e237a403182ff00861de43bd87b70f0e0344784807f22de27d410c8e6080ff01fc04140d1801e3ddc49e88bd00c201c40318de905fe1de4411817900063df409581bf26d61e4203fc00f1eee24f445e806100e2018c6f482ff0ef2208c0bc8f1f00063df40e2807f1e123dec09581bf011b16ec287407182f2018478f800301fe398403881c91d3a014c0d0813680e3003c7bb88bd1efa03fc730800300c23c7c090916f0f0a1edc038880908060c9c76a80d11e1101c645e8f7d01fe39840078f7722de1e2c3e581091ee205e400180611e3e048437c86f5127a03a47ba8473047a11340468adb042a01c42488ed502c62b1a0bcc00f1eee018478f893d117a3df40bc8f09049a042407f8f711cc2012429b83391eea11cc226831512ba310c84f853f067b13fc7bc424d82f23c240e0800f1eee000c0308f1f024224f445e8f7d1bd2018c17f8043232e1de44fa8e610f6e08660818f71089a52dc7ba85bb101206cc08d8ed482f307040078f77117a3df40bc8de900c6465c04141798382003c7bb800300c23c7c09086f90dea22f47be80e9021203fc7b88e61009214dc8b787810f161e343e587f906723dd422683150432085419e817b0ac2))) (q (ReplayFast.packedGroup 6 0x14147ff802b1e3e066476a81931ef214fc0d08f7b007a0114501403d814a00f47be860d1efe154c28a8f090366158c2b38c12836701a40058e9d008a000484f81b1861e039a0d0c1ed0a5a183c6d84193819e3ffc78f80010056066476a81ed1efa002c74e800326c23dfc0cf860d1ef614b46d840cf9efa002c74e804500063ddc8cb916f1bd21e243d0813900163a7408b8119126d00f60c986d11efa03c40058e9d008a00f47bc84ff20163dec296853d015a1e143c78823105615c40678fff26c23c7c3068f7e819f13fc8058f7b1efa000c7bb850f0b76408c7bf860d0bce3c7c0d38a6a807b1b447be800b1d3a011429f80cf1eee14dc26f803c819f3df40c9800b1d3a000c0008fff00563c7c0cc8ed5022e033c7bd852d22f1033e0c980010056066476a8fff1e3e3df4272848d1efa000c0678f7f0aa61fda0c9cf7d00163a7402280031bd2064c075c53901d5067e27b900a83273df42788de881fb002c74e8f09038e37a408c800300023ddc8cb8f7d1bda4ab449787790ef61edc3c381b100163a740e3800103ee07d47bf8f750aa620d434580fc83231d5c950417f9daa13d47bc83dd11e105560009169271e26120a5c00b1d3a4b9c3d387870a664e2203bc549000201dc0aa8de880ef052c7bc854900163a74001800100ee05943bc877f0f9605fc0e081c91cc2421c14191df2316008c2e592ad0a423dfc00a8ed52482250c169841727c105fe00088a301f2250a0bcc5490002093a0b2c00b20523a720a5c00b1d3a000c7848119038607ac0b28de9007e03cc0bc87c90f8e1df43dc807d0366052c956417982ca37a4079800b1d3a3c240f581c30a92000c00082170af613742ec85ae82cb152400081558a0e15ea07cc00306460cbc7b880f91ee9052e2dd8fee81f303e488e412b8b4e04844748ed4824f3b5408b8e088243169c495410986460afa081c1c11159040670590f708f103f67b788651ee103ae49780eb232902066f48003010102362ab85151ef602342ff40f58c263dd2068cde900064442067c0fb0c1a00543e28878819b0684abd400b819a033c2ce8f7700163df400185b30a6a29aa067c00b1efa000c06685b30b62033c53c87050e4622443fe80030b6216cc53c859d1eee04c40328079002e28ec7688a45109629c2067c59d0a6a3dda066c59d1eee002c7be8003000203347bc806b201637a47bd84ed0086382c2948483019d03362ce8f7700163df400084df090203340a48191033e068489b8ed51e3e37a473080430eda14dc067d32d0ef50336001800114ba16e41e185371cc2016489b8bd5211d002e00093970b3a3ddc0058f7b0906000c77485b30b6237a435d8f51019a034476880ce81a33dec001807914f22aac298850d1cc22a344f985fd017d033e7bd86a70d6e406415f853105f63982066c0bd274e27ca005c59d000600042a4857b0afe3ba42d984fb0b621ddc7bc80cd0f82501c352800b0d4e251c76a85a70c0a3dfa066c003000215242bd857f0b6216cc06680790769033628e86a7017b000c3008a7d1efd02c603c8464801f39ac497400b95062b64543400380163c7c0bd8001044e002c78f80031efa02c400781dd0ad62b4415f400f80163c7c0018f7d016237a474e817f1daa516c20f80b11bd23a740bf8ed5001e05ec0f3863b295902c60018f7d02f63fc42838ee9010716e43748578801f000c7be8001272e020c00782fb0579003e0018f7d00163c7c00781db1d3a020c6f48e2f09ba05ec0bf8ed528b602f453981d31e12033401f8099013e3dc407a85f5061e23e2041c0031efa05ec76240038006003e0058f1f02f600041134003801e3de429f806d000615740058f1f02f600040ed81d31d3a3c240418de9087a05fc01f8ed5045a03340588177028e167a05ed29302ee04a409780bc819b002c78f817b000208b40fb81f51efe3dd49498177087e04a405ec98b0c0102c62258de901ee02640588f8308d23dd47b88315267902c602e800121ea3d448dd82fd05ee3dc44838f6e810705ec0078f7900da0004001800b1e3e076c74e80b101063b540158f77090201440e98f0903e6026496b84dd0a7e046400c40b1800601440058f1f001e02bc17e8468815f3c7c7bc853f00da3dc40e98f090132077c0ed86d3015e118c7ba81f5062a03f2057c1550571020e00581931e3d003e001817b001e13fc96b400f8006002c78f800f017a3a7202acf5b27c5003e6f4800b1e3e05fc76a9293006a0ea40bd800b1e3e37a40bf8ed502ee003c7bb8083252600d402a8003013e0004267829f00e31a2c15f405591d23c240bb814709da402c8c084d7065a3dec2ab92491efe175c46385c3197617b41b4400f891613dca694003800205ec0018f77001e3b540158684801f01540018f7700163c7c0bd80711bd2003c2dc80af02ed01c60058fff1e3d003e26e800b1e3e39840bd805502e600b4000800f00e23dea057d1af133d003e296800e80e30c8c2aa86e280ab000c7bb800b1e3e3ffc15f403d81e24194056400f807a48743bd878701e201c4056400389d6398429b8049001e015400180af014a3dec24184a2815f37a429b804900163c7c02783cf25b61dec3c385e122dd000e0078de91cc2209c0014055801e37a47b88e6112c614dc3c4883f10e24df416d82df1ea23dbc1208def0652) (q (ReplayFast.packedGroup 6 0xc03b8f090232070c2e18067027101de2bc804f00e2002c861859e80e31b6c6fb4067a70e11ba00ac0151bd2019c283800100c23de48b68023012606640aa8ed480c300642f2800b0256169c0908060802b031c0058e9d009e3ddc0268019000601dc26e807d0ef213ec7bc80151daa01c47b8899d025901de0278f7709de013c0058f77003201dc7bc90b722d901de001800b1d3a0134063807d0ef20c3c0098f7b0a8a00048e580150c963b540388f710a9e1b7c0c58235118d019e063804f1eee019c6f4807709de0cb203bc00b1d3a013c7bb804d00263dec00c85450006137403e8779105a461427d8f7880cf141c0338ed500e215f47b8407180020c541888f751ede028c8a040678196004c7bd804f1eee120c0058e9d009a00640f8809d0006045c973876700ce37a40a58e6100ee02047b8831100e23dbc15c82f30b4a1daa040c05105623d44119808080ef002c74e811700263dec2a2800309ba13f40758f7880e300042a791aa80cf403c3bf8164809f013c26e8001272d013e0388f090142013c03391a31bd1019e0098f7b0032002c74e80030002019c01f80f300fa1de40cd830f0a9e039a027c01900163a740018ed500ee37a401f80f300fa1de400a804e80ef14040bf832c80e300640098f7b00163a7400181190b8616bc2378de90f763fc43d481991daa3824027c4f51ef100667bf80191ef2013c03884e51ef901c603b8f7e809f3dfc0278001271e3dfc03f8e61013e00647bc800300163a740388de9007e03cc03e8779000202340f780f4811b027c0098f7b0a8601b404e800110760c3c2ad80e6810349cc7b7407180e2000403b807f1cc2033c03b807f1cc23df404080191ef2156c04f80fb00263dec2a1806d013a0004073830f01a61f2c07c407f80163a740e4803c80ef000403b4071800201c403bc54d009e15ea038c0131ef600647bc8543090a013c7bb8071108a1dec03b84c500da080404e80031efa0bfc07d8529107237a403f8793010307ac0f6893680ff1b44325800b1d3a01340098f7b061e156c36486cd0cf6231c31889fe80ef013c0098f7b00323de4242882f00e3002c74e804d00263dec0008071271e3df2038c7cf107a14a428784a50b7618c44638600809f013c26e80131ef600647bc854300da000428085051efa03ec4ce80d10c263dd40f792d513ba3dba027c0131ef600647bc854300da027400180011eee013c2a685071bd203cc873899d0ef2228c0d8883a809f00647bb80131ef63df429480fb1ef2013c1e28845107a143c031c5bb29d9013e4ce80010da607647b8401980163a7400193611eee00647be804f09fe37a470587790f6e208c046913f1e11013e2ab84d3092a002c9b0859e8033155c27d93c68027002c74e80191e3e004c73081c9009e00f2009c5550026013c7be80191e3e002c74e806300e23de47fb900b258a16ec27f8f090b5e37a2038c0711bd244ac45680130032002c28a848880e3013c7be80191e3e183c001804f1efa14fc036801300323c7c052800b1d3a0004073830f00e23c242e5860702a2148a038c09903d6070c1f9401380323c7c0278f7d01f6002c74e80031efe07c4306828100263ddc00187c90efa382c6f4807128863de2038c7c500c6000c0098f770f921df47058de921563dfc00c8f1f00163bdc0958121002a01860308ed480c7004c7bb84dd09be402c7bc404f80323c7c009800b00ee486c7fb40198002020473080190a9215fc2a480a50db61b5c2d48f93282a148200cc001000602947be801900c63de42a8807f1daa004c7bb8de91c161df47be8de901ee019c00080711eea07e415f804f0ec24b547b7407f82121b8a031c00300263ddc00c8de91c161df407b80670002018c76a8197005605dc784809900fe07dc0fa8f7f1eea154c21884470c0901fe29f80a5000242b4187855501cd018e29f80630006004c7bb80191bd2382c3bc87a50efa03dc03380011c123dfc28a84311e120c3c04c81f32159018e0058e9d022a045c03f4019834e00040408e6100a2024c27f8f790a7e004c7bb848100da1374052800b1d3a421c71481c11e12026408c8019018a07dc0318f7e8103002c0098e9d01023c240e3803d0106029407e4083834e141c041408180263ddc0058e9d000600ac76a81170a2a3dfc04093bd1ef229cc70485a70f5e20dc2709184810300ac76a85151efe07ec0058e9d022e01a404b80131eee013400180011efa03c409285411ef2154480589db09ba13fc18790630101049626f853f01d738242d387af106e4612009c00b1d3a000c0098e61033e3de40bc8f7d007a03c40e481c71e3e3c247ff8de9087a0d543bc802b1daa005428a8f7e80570494949401380163a74001800100ba421c0e0802b1bd200fc00984dd0a023df407b807d0ef641c42d98139022e04644af8ed480270004009848f1ef9004e00091bb00ba421c2468e1f0c62002c74e802b1bd200fc0e0819f1ef20b6c052800309ce03dc03e877b20e21f0c09c81150026099412d8f50805701740009087237610940cf80a50a0a3ffc0158e1f1e3e16d435086bf04da01dc1d582231ef9033e0e091dc807b3df4078800b1d3a0114001803d1bd2033c7bd910924c1033e01e8de9019e3df40058e9d008a000c0cf843d01d500f60678f7d01e2002c74e80030002) (ReplayFast.packedGroup 6 0x21b44559374822b04245ec864b01f224b47ac932b167255f45e286f9022a2f5c335951717360b0c2569017036e2ae208ac26d1eb21a841a98757030e538a084c0f90cd201e43328bd705a62e845e841039eb203e207dc8bf13cd03e607d80ef17ae03e45e9866b173503be0778bd90b421a5c080c75723fe518a07cc0f90d6e168207cc0f917a216843528bd701f603f63388b9a81f703bc2d88bd881f3168407c86a517ad03e60778bd901f22e3c5ed8b37125a0cdc07e8a4f01f503f61f180fba9962e0a07cc0ef26422f62015c6990d7200aa07bc71510a61912078c3e3149d0306a1380c1057503be55c80f101de2f4c05386a701ed03c60778bd301e203de3348bd681e303c455c40f581c21052078c0ef00f22f4c078866517a103c63f994fa81df03bc5e8866f0c2a2f5a077c5a101de4364a8540ef8d5a4e34a3184b1173653eca8440e18e420382075c7551e621b0a070c01717b1034e33891f481a3110c1ba94ef238e52f2067c0cf04ae0cdc17580d1039e0e1a068c7fd1036073488340cf84ae1fb43f78361103e072c1c340cb869e1e7c760889916b61b12063c4d512e618849a840c587c216e205fd2a110224d7a003ceb3000e3a1205ecdab09c236b2059c0b311d62c82059c6670cd62c8a057c981075502a60e98804811b19a44f540838eaa0d3c97d407f8b62527a03ec5b30b620ed42d9808300fa081403f408380ee005c03f85b30102189c6fb875318361c8c4478fe30106199430a8a831552292ca518a5481072a045248a5329462a8a040c0170f6501fe03e85b3152e01e43f98a910cca1854549407d80f216cc03e90d90cde2a4203ec5df0b6619bc5388077896202a2036c75525f5019e008841480c721fc22940619bba01660be8dc680ab397472b85a71c790146a708642809f06ec5ab867d0586142c1c7840e809b2b3c58c8e2c807f104c1668439081900f602c811f03ae0562015c61d0c82478466440158dee18f42cf4013806e008c13e400f89ee3322005c42d28ed000e1218642800300ac26e800b1d3a00546f4803f001e004c7bd809d0006000427d84f71efa3ddc07b8e0b020214a44ce8483269e1de43c18635104620ac7a88ef90a1e41dc33d85bb1ee20bb481185590fb63dfc7ba85eb00a900ae007803d09a61254015800b0b3d00f60158f77002a37a400780131ef6000c2a585571efa3dfc2768e0b02020cb43bc85e7077d00ae00780198916534a00ac0191efa003c00a8f1f0026000c27f81a71ffe4b5c7bb897f09d6297200cc0151e3e002c7ff8082801f005478f800f2526065c015812902ee005478f8001045a04bc07080bc801f3de400a8f1f00023b5400c800f0b4e3dfc0d38227045a070401e809f00a2401c7be88e3015d00f600a8f1f1ffe002c73080830079003e00c800f00163a7476a811700263dec7bc84850a8601b400a8f1f013a013c243804d0f4e20f43c38efb0a2216ec33d80611efe170c78480630382074c7308045015a03bc05987631ee20b6c11782c51e9e3dba031c0151e3e137492881be80c33de40098f7b090a150c76a800f009e132402687a7107a144433d8efb0b761eb423d87870c96006400089dd1ede018c03080671eea01dc78481bf003e00d4209870280ef0c64225864b002a3c7c0058e9d000607cc92984331cc21cd4028944b11661b12033c55b0e9a51e2031c1c100ce018c78440678382005478f800b1d3a02840e988e31cc23dc402280ef0159018e00190e280c3005478f8001045501367bc8ed500163a7408b800300020132027c00b1d3a045c00180011066403c026ce0902d638fc7bf8f091eea028430940199daa3de40098f7b00163a740018de9007e0064026804f090d01364658de8803337a40078ed51ef2169c7bf84e900163a7401f80131ef63de400180191efa03dc03e87791046018c77d4019800215349d383d10afd003e0058e9d1daa045c0098f7b1ef2150c00a8f1f0006000400c8f7d001e3ddc2988e61013e013495680eb1efe153431b857f274e02fca14404f906620dc8078783137e52a2026c01520de3c7a007ced500323df47bc80151e3e013c730804d00263dec001850102aa13a4007404f9daa00647be80151e3e477c0ef8fff0a0215ac2bc401980263dec00a8f1f0a5a14a47308f7700ba38ac71481c11e12006407b804d9ffe37a200cc55d00163a7400a8f1f00063ffc6f4843d007e01f416a8778802b002c74e8003000200640f880151efa01fc07d860d1cc2013c7bb91dd0382085c3e487a9009a3de40308126809b005403f8e61009e3ddc000805d211e013424584b902be25ca030c04d002a01fc7308f7900c210f40cc92d680c3004c7bd84850efa42ac00a8f7d01f6002c74e8003098601849f98de8809f005403f8e6100323df430680131ef615140f880030a5204046f484eb01f615b442487cb0206085a026c019002a3df430680131ef6000c0278f79009a3ddc08084ff1bd1013e26e804f009a3dda027c0131ef6121400c80151efa183407d8545000614a4080856d1bd2211c03090ab0985013626e801500fe398400c8f7d0c1a03ec0f880030002141406887c9019e085a00ac01903e2004c7bd800b1d3a000c0278f77009a005403384dd0a0e13ec6f48f7901e601f43be86fe80cf002c74e804f1eee013400c80131ef6))))) (q (q (q (ReplayFast.packedGroup 6 0x2164a008e4d03ea457c85094bf1ca2392c46984df0b621fc446341f591be051428b824480e702540fb81f50ea207e405b80b9084a47fc03982f70bfa103422280e683f3025421280b702a21d4404c809d0136521478582f70e6507d60ed81f703f202e40fa41fd80ca24620fac09504be216424d81a30b26515c0fa85df12c107d60fa809d0136177c4d789410e1a10b49df41f983ee02e404e809b12da28148da825f00e6126c4fb909d0d02515c436894d11564f5a0fbc1bb03b74e640ed41f58bbe26ea0f9c59f2436163c29241ef8d360b4c409413983de04e49cc41ef8272076e4e985db134104e609c81df03de076c2da88d483b7507c03285b5128e076a0f7c17b2686104c3ac81ef129a251c39989c102c623cc04c8097013606ecab08eb9274238ea0f7c17b00ca104c3ac89470e66076e9a189210bbe16c48f681da83d717842ef88ec83bf077c50041398272332c0efc5df136d076e04e8097013625044d988cd132e25f42bc856902c63bfc72393a11dc104e650088f30e2601940708755012a107c1ef8733129a16d42d889c102ee23544c38163027224440538699130627b46b289fd0af2268412b85651d9d04e62d889870b6e2f544f6867113f9020631881390e42105403c808103b61eca040c0810272077c3398b4883bf177c3d9808100f2077c09c8b51083218c439085d9169e163424e81bb295e269c25c41df8f6604e403c84150c621c840edc127035e52bc48b8b53039e387c3ee830a839f1d0c1cd41af8dee16342c7865a8273105409c80790f66073ca404143835e319a09cc0790f6610540e78931082a1ecc03c81cf010204e4a6381db0f6606dc09c814300ea1ecc20a841929f201e431594352116094c1ea41db827210543d98079039e077c0f581db0bb634920f5c0810725076e16981db0eea513a0efc1390f66106403c808116a2338c2d982d3242629bc206836504cd04e62ef84150f6601e40e781390bb2338209cc7b30bbe105403c81cf0c621c847f085d9111e3f8ca518cfd0d6e1a9c09c41db88321034207842706ca4a6403e41cf883253e40f540818102073c33281db03be28420f5c42b014712740dd80a31176103a0efc081039e18540ef8fe10c2a19bc6a141df80ca02040e788910ffa005c3378bed284631020edc6650102073c6bb86150cde3602040c2db03b61054044808083b7076c04041dd824a0b020edc065039e537400b86650cde076c12b8b7903ba185432841dd876e30bc5d38c7e83b719bc3328075177218542fd41d9934e22ea08ac1152435075e1ed8108839f073c0e68079002e1a9c33785df286e30320e7c06500f219bc3538bb8839b019403a81c7002e19bca1b8c2e838f1a9c03c410f86ba1d6c0bd889908260d64908810f0b5622cc31480a7044e2c64211939f057e0b0499082950cba1cfc00986550a122b044bf81c6821f104c908810f0c4e089a0e5d0411fe2167a0e3c7b3194503fe0ce809301fe07920e2c079293d070e7ec8d6c83670ec413541b18e061ffc20641a3807222ec5aa41a1a9f21e6a0cfc74b03c9066e01c928702b106660d1833a832f1c4c1cb419381b2437a0c5c3011f25061e186864f060505fe0b1901482f3135c26c80371125059631684d282af1a2c4e44155833a167a0a5c41729761464a0241398272052c62c8d6e82971194331896a827304e40a58669074d052e09c8c591ad904e63378665179e4062099c133143628c41058a36826709444ca8ab0825f015410182df1e4e3cac2d38ebe825b177c03a412b887604cc03680d90f3a089a054c0a903a60892093c4250175049603283f882430d8414b942082330f8c03285b1001903de30e80f6817f1c5439388b51821003e34e8757271a4a8400780be822b10642c6956123f206ec246953d073a54fa084c0110685028e05183ee82074a942ba41018d3609a205fc69d0eae4e3425780be81f3340c37580f90202040c1ba8109083253d408a8ca3014e176c65c81bb14121bcc11b411586ea042420c94f506fe0eac28f8261204a06dc47e410993260eac1398261073e133425792970071040e3758d03020203e41ba81030c8a1904129827304c21cc4a7a832d02121c3c4ef8131070e4fdc40087fb19be3364232886d2a89042638e829b1d75040e462861d0d8a040600880f90d3223143ae901a81f30dd438b80f901fb49fc62d8ed081f30f8c1ba887f0e5e53d452794310d8903d63ad841d267501d60708bd900ea03e428f80f517a1038603a80d317ae116c07c40d381a62f6407e810281a7038406940fd81f2057c5e980d300ea4d0c3348bd881a703e40698bd101fa2f640af866917a503f607c80d317a201d41a78bf104da2102069c075082a034c5ec404f914e21cc027407580ea2f4c07c815f01fa04045eb810381a62f4207ec0fd00f22f6207ecab901f201d45e9810302022f5c07e85b101f21a6c7f5810100ea2f4c35b875c8207057c5e8410182022f6403a861517a5040655c8bd501f101d603a801717b203e4496943117ae0b9c3358103173626d455c8bab10b2524203ac10100ea2f6433480790d4e2f5a03ac10125ea1d4432580f92aba01d4084957d022a2f5c33584b117350456abe826d0d420d4c0c3815682132f4433391f482032e0c5c780f902122f6408a82e70d3e040208acbdb022a) (ReplayFast.packedGroup 6 0x43c1c883e90d4206ac136940e831709b42de413d882e1be430e80fb0f3104be1d085f0821f313c6628af319be0cb41058c0a81330f8c006401b87ea043a00ac2ad01ed000e4ce812f00061d4c66888f6800704bc00a81c50d4e1d4c34e955f287a035404c858d0b72006c90d84b7099a24940018038813304bc34e87530dca50f408586b5038a0a9c3a780992ae6188c2f98c9e813304bc34e8753287a03540e2955f2ab651942c088bb0dfa18f424b85dc8037557c09e86230c82006c321405983660dac27884e500b236e200ac7530a4e1d4c0e285b125ea1a9c35a80150b2e0f9405e8099025f0d7c1e84099aae612dc3a9869d287a1b9406a810b124a133404c8c9e817b12dc34e955f18b60abc45d80d5287900560328da70d6a1d4c2da82290d3a557c35685b124da4bd435387210da21cd431886410c924f0437b801528be441403182b3055e063c9f5943d0dca269480080e903ee02f4196818b202a179c103812f169102f61148317026607c405e854709d213846f58df30c9a0a3a05ec1f903fa0b7c05e84ef1ce507f67d084ef1bf107e66fa84ef1f2107de1148055062e04cc0fb8f951cf60b7c7d441f789d2138470a405584520cb480a82071bc219e402a41c58d4e07dc38981c483ef1bc434e955f0c8619043539297099a26020fac41308761c0a039c0730f2d07ce039927a83db01cc3b441ebaa3e40c20efd2a10e5a4d7a0e6cb41146a2d92046c735003e199c0ef806517961cd404681cd03be50c461041df8e6a1ab404641cd8e6a02341b386ad0e6a023435381df003e356c5b48257039a21aa0efc735011a1d44a5241db8d6615ea0e6c4a119e9071e54585df14d904a6032800c811b0234338801f8272007c094818b1ac616c4609418b8272007c094818b00fe231a0c5c18b038e16b42ee41c78b6227920a5cd47039a2d92094c1290296062e1eb8c96829701dc0328017038e2f345b68d55025b50dc61241298a3e04a404080790d4e3552094c14b0ea6023691a8d4c803f007c046851f011a19bc0b640978876025c35b8308811b062c03f8cb8803f04e40c5801f011a32e409490d90259076612382e4825b353c05394948253062c63b812d1aae2dbc33184650d6e033c0538b12811b04e400f812d03b20234094866f00f21adc3348d5282530eac129812900f23b4435b83730586076a094c71b06ea110ca8e81290aee4f3c2084129a05a0ca437e91ef02520c820edc1db0cd230820edc1210fda19a41728c72811b1b4403c808d0d6e32d20ecc13900f219a435b8b68803f04e4096818b003e231c3aa84130e661a64053839e803f04e400f807f03a709ec03c41b19da2029a00fc13902da1a1c20a8c2716de2794a1186631002119443687190d6e358421d841315d6539c71b855b08b22d5c07582c3003d04b6032812d1751069e8f3881c831716c464b85b107ad05b66a385df19e505a62bc8eec8273522c6a8411785be0b8c7ab40438086473a076c18301da07240f890290ef61dfc3c387cb1161040644191ee815701cc0f6811725ce20c43d387a90f0e1f2405583330429026e3ac9233013604041a7813910820c0a09cc1a7020e16c49344101a43e1bd49a187590136069c771834f25ea2c647c9818b03a60bdc15c832b12e9026e9a192ab0eb210741a78e2d08ea0a4415f40998886248a00fc1bf003e06c204bc345012b02dc0a8407380e6005c04b8095112201cc7f08944812f02544488fdd00e502560398017012a01cc39180730e0e1c144a2409580ca248404a80730fd6025c04d8099075605b49a081da81331ff43f58253284205a40ef8900812b04e43fe809500e6105c34d844b0132097c39980b504a60e041b291f1002e1d0a04cc095113620843fe81390132094c14e86fb06ca1be41c1810128dd02663fe94210132266c2ec89a0813301cc00b85db129102560ec80730e4601cc00b80730e0e02544a485db12810256039816903d602544a9870703b21c8a04ac07303e601cc04c8169082a076404a8fe11389025604c806500e60eac130861d02be02540fa869900f107d620986410e6623f43aa81bd11a507ce33489ac83d7026444c81d9013201cc20a8da71fba253a0ecc09902d201cc20a816d00e6147c0ec41df812e026c17441d983b2076e48585df1221076644887eb0136025c174825300e610541d5816d9352177c4f640cb84da032a04cc09902d3005c039409983fa24ec0398097013605a4481809912e204843f6829705d105a603980790f66258412f85db12cd04e603c8072813b005c0404099812e026c5c6407380e607ac479807383be04e40ed81bb00e6029c24e8419012a537438987510e661a242c681d90ee501ce2da8073013202740b4816d288e07ca0b6c095211215546df409d80e6025c0b48099084a027404d8e65109a1014491956900e6025c04e809b1cca0b4c2128ed903e905a604c8073013a025c04d816d1cca213420282d317aa05a449181f5812e027404d93a91cc905a6039884d17aa027404b80990136399420281b7059e0b4c04a80db100605a40a988e082d30254011816912aa1b120b4c09d012e21340b48e59012a05cc3008e451cfa29f40c08daf00d61e520b6c09900e6155404a85231b7e422204cc073084a025404c8097013606ec0b6825f109a079472482cf059a)) (q (ReplayFast.packedGroup 6 0x40e058949e81f3527c05e851f058e03e40088279184903e6a4f80bd01df147c05340eb814e02f201dc61f007503862b2804a819f307c0078c24818f19c42d8804a817b3fec23340b18cea01dc02540999a4e003c695407f87321eca028c64d0161013e32e925d006e1352025c04f018e0474025814f018e013c2da887f00a21cbc6f2811880a318c40328399018e03c407c891c809f031c03f932119f2013c80e80c71a06026405e8aed00ca03849e68050817b340c0638099009e10b403280e106ce02f430585e523f62b2a05ec0c70b6a05fc19640999a0603ac80a821112f217b4196407f8096053a027c0c7118e003c3a88713009e01fc95a80bd0d6e2394429407f865a031c3a88065009e026480a91ff00fd0266aae80c680ff012c5cf8bff197e247c577404b8096407413a804f018e1d448ff404b8096033a028c5b52029012e028890d01de0d9c1cc80510e12013c063941f013248146098275065a040c45388a90ffa202ca10838307b2094c098804b025601fc660412b98460c2c0e781af1c3e167a03fc8730c32221c33195170b161624119807e82074dd4aa08c4881df014404c80ef1825026602780c70eae5294911841911fd0146067809918260144077c7350cc603e2067c06516c1026602880c728621d5c6fb8ac880a3026402886eb02a2019406385b5202a006c5c594230ff63f8c196870b1891026602886eb00ca0b6c0638663182616d480a93d707e2229c10887fd284603ba028c2db0e12031c0078c1300a20cdc0054051809e519404c80cf0a5e2b5c1968367014e013c30f8ed124fe014412983810ff63f8c9e485e50bde040c62340eb8b6a031a067c0c7009e1d64399841f04e902660638065009e507c5c5404f80ca2d8413a804f05161baa027c37f009e18c4463809911f62d2c09582d10e6203ac60083670276304c06794b103b22bd421382c3081a06ec18e85db003d04ee027814a81d71cb4075409982560264621804f0276304c0a5c69702b504ee04c804f168e095c43180990e5a031c43f8bf881d721fc063404f8d36330431888c701d6026464c873104ea176464b832d009e1c2a04cc14b0c62177c4c480c706fe0cb42da9015027602645fd413b82c604ea0a5c12b19f104ee9eb920f242904ae0639321029e052c3758731025604ec0a8c6631825052e0a586991981052e398812b0276031c990867b07ea4bd4362413b8052031c99083f500360ebc80a412ba686031a075ccc70bbe0c72063c0eb172e04ac06340eb81d604ae00b8b9681d72e5c0328d0301d622443fe83ab04a650845b040eb972e3f7468140c781021baa05fc2730755025e1bd90d0812b02548448351012e08fc0528150812f025484483510142054204ac09f0129024e67f85db029501fe3e981ec80c701646658063043e2c12031cccb00b2018c03f843b0f3a539a031cccb00c501fe260807f0b71018e582805983a6005c20a805903fd016e20a8afc80b31d54209843b00b6018c053805926a60ca48f780b480b3016c03180a700b20194049406380b610ec4d180590eaa019435e859b02a23cc403180938e8e359405a40638d4e283202dc43b1346016c353809680b710ec3aa834f1baa016c3aa87a3141a1d1c095405b80b210ec4d1841308be10541a780eb15f901661d58059268a1d54032841308764aec31f86992436029c4f7405987561d54209843b257618fc09d921a807721f4253400f81f6000c00787570d3a043caa593a70be1003e2d8875700c600ec157872b0de24d4400782730d3a5194081403b801e01948f99048801f16d402d806306ba03ec01d800e80ab386477e81811e91003e031835f0d3a556c04980c72862003c9368055017e0abc324859d02ee016480a832d1a062b2c0b18efc817f50c4031800f06be1d5caad8093018e49b439586f126a216740bb8dd700b2405202dc75700c60d7c34e80fb06ba51941a59431001e0a8402d82af0e5600ec15880c724da01547df80bf1595016e063800f0eae1a748f986492a52457c2bd90e080ab1a74a328063069650c400782a106ba03ec02a805b23e61924a94877080b7018c1ae869d0eae0154157872b0de60d7c02d85d104560754911405b80c603ec3ab82af0e561bc49a8805506be0d74347805b0455015602a806306ba50c434180c781f6000a02ac5b101f61a74a32875700c6031c15791f32a9a42d437c864907ee0ad49f384bb28620d7c1ae87210c621b44aad859d211e0be44f991ff0822490402a803b00b30e4402c8a7c80b7016c8bd80a6827b05ec2ce8174818f018c3ab872b0de255cc158825326a21a749f39431001e0d7403285b50b62167417c89f3018e05dc6eb40c79252405453e8167276e2e9c8ff831a80c71d5c031869d0dca141c30d406380c61a743ab86e509f6153c27a938d018d018e2d8869d0eae02f40318ed101f6000ca7140bd99924a82031c69d0eae1b9428080630e4e04f405e927e80c71d5c15f8063058104f634e87570dca14042a780fb0526000c36740559596015207dc757294903d609e80fb01ea057c2ad84170f3104f637c8b38821f037c30240f581ea2ce2081d40b020503d64d586f901ea105ca7a86212656194c47040f581ea37dc56a80f581f603d409e8427082e1bdc2e687570b9e1b742a7855903160fa42dc851f08da) (q (ReplayFast.packedGroup 6 0x27439094af03fe016401d8079002200940648065075603f404c407980f202262c680590d2a00ea03cc0ef0209016602c8421013a07fc0088059084a53e4067807880b3004404e80cb014e26740ff842b0832028a008c0590022147c044803b01974364053401180b2104c0328115007637941ed80cb002210dc91b941d02120c941d583c704c20bb40b793cf11fa0a8c90d41158b66016428f81d700b201944c683aa80b3027457e805929ba041604e81fe8193110406440fd85ae551a07dd21b001503de2e286fc81eb173c00540eb9bf6002a03bc077026602ea041c0630105034e0198ae8819f06ec169825f1be2220436388c8818f3ee47da85c31e1902ce00786ad16c612f45bd4077818e13ac03b84e50165031e06384e11f463d941718e74818f39e47d382e31ed102ee05d8f4709c23d0205dc4eb09ca3cfa05ac0270576165c39240b39ec60b8c73940b19ba2170c70840818166012a03bc4e51f41016e03b803a80470084011862e8077016c01d825300ca245203fc54b02c900ee01d807f0d32016c03280810162519404cc4b71da60262058c03b1da201fa04cc8fd028203aa040c51f007501fe077803a80b70eac01dc08100b6019401d8bf3172201fc383836718f2416c098809880771bb403f803b1bfa016c03f8b3d0292012c03f8ea50133176408a800a80cf517c392403b80ce026403f803b1ae1026643480679852140c614803ba9ba00ea02dc41503fe019c02d9363082a1bb202dc0290132016c098921b0162107c33640b18b1a02d41bc85e28133016c0c28067016a094ca1a84150a55016e02d845d0096105433a81c280cf1054014806717be0e140694067805210543d1807500ce17840538abe80cf0a14517403b8bb2002e005803b2901002e0058ccb00cd02366fb857880cf0234033817b0162002c0bb80bb0052012c04c8c1d1a4a058c063856500363532063c067001602c401483f5003605a204cc1390c02019c05d80b10052012c0058563018e02642f683f5003615e47e240998162002c0258099264219ac2c240c78162019c0058029018e4c8400d85850cc634aa063c0b10096002c09c8601011a17b433380c726423082063c08d00ce05ec00581772965019e00585b500ce02ea05ec655009502ee058800b0eb202f404685b502ee37dc6018cf114da33842bc81630dc20fd4776408d80164d0c01d800b07c61c5c8268c75011a31cc0588102811b00ec4b4800b011a03c4638408d801618c403280bd0b6a033a01dc0652a2200ec2da800a807700ec05d80c7038e03ec108808d00160d9c386842d01f223d4721825304fe349c2d880f6807702ec01d87e901f502ee0e380fb042202ec046825701f253c4318837f017a002c22580cf90fe0f8c2d88f3d0019031e05d81c7019e03ec108808d04ae031c07c8631001603d407e89e10231031e06780c70015033e0e380fb042202340678367085a4ac472188191fc649c42c240cf8076002c0678c210b62040e335804a81f703ec01d8c1d011a02ec07d800b1a8e003c6a68337299503f6318912e81f702ec12b808d01ea35344318c1d00162754318811881eb002c26d80bc817702ec07a40f986ce10b43b740f581ea4a1407a81c7042202342f689790fd103d60468735038e112c69280bb183a06b41b392990eea22bc9eb40bb8016112c05e80f5084a4a1c05d811881eb02ec046844b16ca07343ec89791676243c08c800a8177071c318803b011a02ec59d8b6506ce10b47218b5e8177071c318803b0016003c04686a101ea0d9c21685b102ee012c2bc80bb1c864a1205dc0bd001602ec692814d02c63bb43948fea81eb00ec498408d81ea04e404680f9169e002c3a885b7017903e607a800b011a04e43a880bd0bbe16dc5b240f581ea02360058139011a05b207ac2db017a029c00581390ea20fb405e40678bbe2a2a01dc00b00ce00eca188d548077019c01d800b001e48d405dc00b1a9a03ec5b2403b8076019e0ff8067009602c62d8800a80cf002c4ce866b01e2194201dc03b05b635540058717017a0dd407e80a6807750c4005c0bd007604e4005949f00f21064235403b817a002ca4f807901620b6c01d80f51a8e02f4005949f00ce02ec03c80b105b600ec07a8c7128d2307a058c0f5293e019c05d80b118e221a460f40b1816203d4a4f8079001602f401d8b6681eb527c04080bb802e527a058c51f293d007e61180f48017527c03c949f00ca002c00f8d55179a02c45b68017025902c600f89e1017a0324a4f801f001602046aa401fa93e002c03380170cde19d46388c1f003e1c1c21680b116ce069ca6040b1a93e005c005866f183e01945e4806718e219d400f8707085a4f4481d81310cd2354c4ce80b1017a109405d83571c4d02c6005806500ce527c129866f0cea31c400f949f0e02005c3378c1f179210b46d9400b80ce527c00580b118e9002ea4f800b0206005c61240eb88320984a7b89df07ce2602005d49f00ca002c00f867501d6527a005d49f00ca002c075c2791799002ea4f87070016527c28f8065066e2cd409088a927ad019e07c80bd083e527c03389d91bca0202033d49f00f20474075834f01f2527c0338d530cd235543ad85c1020a1aaa075c0f9293e02f420f80eb00ce354c33489831aa90476a4f8ec1082a07fc07cc24901f2) (ReplayFast.packedGroup 6 0x1bec1ba914500f102e6051804f08320b4c11f8127081a029403e810503de1d7201fc08529ae01e200fc14b003e03bc0a584190146013c09e933b021e00fc2a980850df600dc019840b04ca068c23184610172061a01fc13d009e00fc440810f01cd052e051814a81a7034c7e0414b88324cec3a0813d809e106409d805900f2029437b84990d42068c13290c70c8d04ee027800a826f047c49a410b826e3a9c4b98ea9018204546db8eab02161a8a09bc0bb016a3aac4c88ea8825b04b47a380c11bbd04b608a80c31bb90186061811500c10476776817d1e71034e7e285c31e2101c62cb861d0e2a1bf425784b7133a22ea01cc12d0072003c09d4039807204dc6cf4039827a04dc0a5811d133a00e44aa898f060e034a01cc12d027a04dc0a5811d0e2a2674330905f00e200e2009cda50182004a01cc039095615e201cc039024616c4069414b823a04b438a899d0b0213d44fc413d8a0204f42bc413f8dce022c104413d823a00043528597124e09dc9d380f4826f04b4259811d0af21d5c2cb8001274e1a9449380f51bee09da096c12d00e20272092c6f7066904762808125023a04ec573809c824b14040968757001e000409b83990aba01942da8ff10272049409e813f15022a8c182892914a62a441b385ed07462e9c987827f260d04fe000813f17222f8c03a8bbd085a528c0478163074a22a209fc001027e050c6988d3f04220fc209fc00102c604fc64487651bee2c9a09fc13f18f24f346fb8b14827f058c1b3891f042610b46fb8ade827b16146c48d6917ba2a7464285ed06ce058c6e4412580b61614000812515522fa46bb891f1bee2cb2092c12518f601d454993cd02c62c5c39b8d4b11cd04962f68df7111a184442f885d0ffa3f8c98f8a55024a4324570413b896215e209bc12f286204da09cc3f50a2504de3ab800f026e37dc2954137826e140402d413782e216c4a188578825f16c42bc412d8a0215e2092c06517250486524805b1495047605f805b0021045e01d80f48133137404c404b89be012a08ac4e500950346271804a8193139c02540c589da012a061c4f100950306274804a817713ac02540b589c2012a059c4ef009502462b4804a811f12f4025408b8ce2012a005c5d3001502162ea800a80fb146c00540778a3a002a036c5170015018e2fe800a80a306f4005404f8376002a01bc593001500ce2ca800a805f00044dc4027800209c200dc0650035008e00086a88043105c43d4013823a004c73182dd1ccd004e08b8a5880070c5c0254001a37a000438980268003004c01080130d4e00043a986ad00461bec09580a70006009c39587e3005e030436c8139032900be013955d1dea004c3a980270e561acc15982b50d4e029c3b5800106f655341be91c500061f8caae869d0d5a008c37d812b11ee02140478039026e012c23f812d1c6202eca5f802f0066395c2728e5a806709540198f470a5a3d12019c4e501663b2478e8f231d2e3ca43338238805f00bc2728f1d1cb60b84794402f9cae045c79640278d4e0452001c06302c1000600986a70002553401186ad03721ad40538065000600bc39894f5291a102409f86b312ae039c3a685cd0b9e273c1cb8085004e098a017c01300431d4c35986e5133a255a000c0010d3a5192000c037005e008435a802300261a9c05386ad0ea6000435980c311ee013c045808f020e012c5a984d500da00cc39582b300ed00ce01980be809f044c71680630fc500ce008808f00b5000601180130d4e029c356835f06ba0e5c01982ab056a413405f80110002024402d4001819208a400080511e6d00ce019826316a6013c03e85b30456049409e404f8b622d4a011c0130d4e029c3a9871b1de6110ca02899901a2255c39e40138d5a1d4c0328013237a013c38d86b500063bcc22183750d4e50143e880a70dae04fc2e4812f0c06417c37e8023286209f406290ce809f46f400986ad1fae1a9c05386b50372008401b81f50d5a06e401786b3024223dc30188f90216012c0278b53062e04b4aae809c80271ad44ce80b50d4e46f400940b580c601b42a7834c802704ec4ce80a72316180c82a81150dbe076c06d80a70d5a02d40098149889e2bfa009c00f00ca029c35682bb06f2004c26a800f2aba012c18b86670dcd02d600787130ea61cac03280a70d5a02d40058d65057502d638980650b7602d209fc1bf1fbe1d7a05ac04b057602d40098a75071a13540df83ea8277267408588f68273007401780650576000c13e40cd819a167a096c6e70cce2232095d05f03710486356869d28ca0cfa08ecf571cbe0b7c7ae4115814e0272084c5630095028e2dd80a2820b03f404e401f827e007a07ec8bf29ba028a077c75d0b6d033e8fd800a8023004410640cb80221cea064c011033102fe0088464815f004446740a38022527a04ec011160902660088676812700446074089802233b202dc6670095005e4bb80118022005c02d4011813a004457e40798ba2002a02cd037001500ee2c6800a8023016401d807901121c6c00883ab1da6187c05f82610b0218e2008c09d03fe01643908079012606bca57891700221094a7c803b04ba049c04480990e8227ca04cce1f0a361f746df823a8127027404480590076400c00585d9012502260088025011202642c8858f015e041204cc08900b2)))) (q (q (ReplayFast.packedGroup 6 0x12600d8448808b006c07e4037803608b201ac0110b6200442da801b006e3aac01a806924da3ef402280bd25ae23747378f39039243ec00d836f011e28a2022c01100d249b47de80371d5600d497a808900924b5c02b86a31ffe2acc73780e92a963ce47cd804503923f140758547027a23a404780ab1dd901a6008801b006e1c540c8806925ea1cac0248029018e3ef404492d71ffe0b2c09f8f3880d3004401b80fb25ea012601a80ef017100de0088035006e4bd42ce900b1f6e02cc70292d700d625fcaa58a7b14de29ac2f68fc4806f3ef405a859d1f6d00d60248135006a0fec034900b0b3a00da034c01b00d23ce401a804907f605ec114915f0b32028c0e88471010900d600d80691e720124702813502f605cc01a915f09a604ea034c0491c0a05ec0c181891c423aaa024c0110b620044032817b25ae39bc0b48119023a3aac2ce8fb7009216640298ab31f3655ec07480db04de3bb40348f3925ea181405a8fc51f7a13640b2900b0e2a03dc0e0811712fe3f0406980ad0a8a100c3c280731f5d0466008801b02f623a471081691e7216c413792d702ee04640f0943101e20824081888c82d3006c0bd88dc81cb0244933405f81b603942a6805e818f470406340178036005c05341618076013c06794d7010904e600d8011190604e43ab800f1ae2016c6bb871510fe01949148c3300ea2a6c69d81630eca37dc58f41498b6a004209cc1391ae2022c6c04139960e04e40d88a07118104e66c08103005235da09ac5b1002102761f18010813750c40084071851a02d44b2404d8bde17a4585401b80220fd400d402980e2004200dc04d013a006c957809b0021006e008804d0b6a006c7f885b10af20044a188138803700449a18011264201342ce809d0b6200a42da81610036042c7af8ab9026a040c0a4416782ce2a7c02d8aa482cf022c51e416182c200440268fff0b6a02745679321212e38b209cc011264204e20b0c0110b6a16c404e804d264225cc2ce81612a860d7439e4161878623bc0b083b3011e12d20b0ceb31cf207247a34155821203845ba4101950a2a5a02fc943022d013600883f502aa01344fd941e809b004495b86f30b6216d41ad804d2af6167a026c011256e1bcc2cf801102c2115c1a492b70dea4d0c0268f3307ea4c8404e85b1005216d421a824b063e0e2c02f89810202523a0b0c01102aa013495b86f10de64c841fa9343013a16c401485b50eb211dc398859f0c82092c1c5831e82ab004404e85b5212e00442da809d159e4adc379932107ea4d0c2d881551c590136008932107ea4d0c04e85b50eb20d3c0269232817f06cc07780be813b00441fa809c82b702cc05a8e168163030c05d81151c1d01de0a680b102b602cc03b8dd282b73f3c2e18f148163030c05d80b0829b02fc06180bb1c290276008815b029a1d6439586f30b3e054c20f92ab0b6216d404e847d156649b405e409d8022056c0a687590e561bcc2cf92f50b62067404e40bf9fa202cc70e409d817e038c04e415b8c4e04be0978010813b00442d880bd2016074404e80a282a3013c042414d80220fd40a6414f811204ec700414d802216c49a192ab0b6a1d6466986a30a2615e44b9814d0277022409d414d9c0200e4044414b882e10640994145802201c495a413d95262aa42f6858481df03bc9448a9a81df17bc077413b81863ef2082c0b50166380207ec1d1045103be2f48a7e819700442d8800f0af1015604785ef00a900ce0508032818f402c08b40c59176057205fc03b03a20884075808520a210c205cc0e31f8902be238899901c5028e2cc81d101a603d204fc0c9157a3aa204ec0c7018a16fa04bc5bf01923efc78785c31f75024e2c285ef1445022606081151c09012e02580c51c01021e2ac8f0080f3013c03c40839b76030475940779c36170c70e40599e9a3d2c2e18f06806f3edc70280d11f790046008809c80670294042402f8bb2007a008c011014e028c4ce801f8832013c01d89a70832013c00f80971de244ca010c4190c1230b200fc03700ee021200bc41929f2013c01d8085012e269c03b88d6802300840088419006652f2008c0210022111421d8419005e1d14a7c8feb002e00cc04381e50f56122417b803f028216e420785530aae068c25588da802f00bc0108011003e11c40278016803f028c03140178832008421d94f9088a18dc00b867b003e11c4073803b020e0214a90940104c500fe04f8c6a805f028c06740118042020c40a803f059a00441778059005e008420c80a3009e018c0cf405988321bd4019840a805f008402c874e802300fc161801f0022005c30b8065019619fc43a802f009e176c0498587011100be02c8017007e0b3440a867b0042106420586f5005e1ccc36182f705ea286410e810703b9016601084190e8200cc20586fb014601e201fc419081a00ce051804e802f008404a8016804303f400f80110172005c051804f015e0084a0e842f0066109c01f80850df6405c1618b80807f00cc051804f0042220405288c90aa603aa019c0a3009e106401940218146013c20c875d240a0084019c40b0df600fa010c0b90146013c0578419084e03bc16782f7080207940f3802100b204ec0428605006e00cc0824059802e142ca2c80bf0e3a4b1ca9e852100b204168af8145048903be0278419081e) (q (ReplayFast.packedGroup 6 0x124201ac1470045003609a800c806303f40d681851459003600e81490046019413780f1001900760a4801c805b05540ea401d826a008c04d8579006a012c318802302360194403804d001a01a4050801d005a00c4052826f25a2025a025c04b001e1b14011811b24fe3b441ba8c5a809704d402588d90252008a025c0230236012c0cf80c88097012c011811b00ca201c0268069001a0074016803101aa037406f826f138e4b4495e803700a901a6011806501d60284006404d80460194087800c8097008c0328a0b026a0032011c1490045010e80591e1001701dc005402382ee04d402180730292010c011826d001e013404180690096064c03a40698086008c136800f02f2136403482be8097022401a804b0276073a041c04d0086008c136800f01b2036c71684d9010a053a026c023008605a4007841b24d1008e02181c1026a008ca328649063e05240268ab48047052409a804303821cb404c86f10c8a25cc0078579006a05a406483c30b3a008c05c809080eb0214716407383561cb40a2404d85420364351404380ca0524026892900e6010c5408a49015a2a442f68074808701940a4804d125204d403987350086048402d80a3027a01d2026c149026a01cc021804d02ea136404180230b3a067405e4023806a04d40a4817509b21cd40de809f036204d426c8149021a067c01186f306be167c24f86a30112073a041c149037501360a481350086020c10780ab1dd23fc4048804d016a3cd2026c149026a020c0558ee900e61cd47f880fb01c64b5c0678e411d063bbc0e490fb0099033e0a4808301563ba4021813502fa042a048ceeb01223cda055c043029204d4041820f006a02e405d80aa817304d408a40ab9dd63ecc79b859d012305f47544083826a375c2ce90bd010602ec01a4083826a375c2ce90bd00865024082407382d204d40418073008604e405582110172024402d8c36819304e42bc80e5006902e609a808300b634fa055c1350106052402d8aa2812305ec04781631dd63b0c0ba84d8810704d404880830122010c0a48aa8812301cc0218091187a161409c821100ca2fa40bd8163123e3b0c59680491dde0714067409180e6010c0b8858524da050c000817b02c63bac0488ec3002208446b980ab011a00d2055c0e11a0102460bd81870376370c064803480e703f40398083029202aa041c00103a501ee000857880e701cc0b4808280e7010c0b4816300f601cc2ec81350076023c07a8eea808704d4021407586ce10b45d3930f10b60e8a021c043032205a42bc8075006a042404881c7181a0d9c074842d03a6390c6754085822202e203ac0650af207ac01a4043829205a409a813900ca01d404280f903ae022c02180d283af04d409840f982d204d409c808501f204c60458c2881f306440e98169026a04e4032807501f2038ca668163038a3bba07cc70d06ce04c407d80c703ae058c0be80fd01f210b412988f504fe2ad20ebceeb0072045401a408580ca01d40c88c2f010a2a5c69b81d106ce4f340b1860b199e2c6c2f280ce83ab2d440488b5883a7052409a8579078600d20e8c085085a30ba0e7cfb30d46380207ad00b247e03d20e6c3890212024458141c781ca04e20e2c5e70bde04e20adc15b1c2603047e6414b8aae1bec407401b8036052a09fc01b027d070e00d87e28023006c446400f801e00420e0c1df002106fe00d82b6837b006c69c419b8036066a0d0c01b034106ee00d90a0805700ac008419183220042054c01b015104ce00d81328373004400d8286836b006c3b841b180360ef20d7c01b0759009e0138010835b006c1b741aba54200420d3c01b142903c607880108347006c50b419fa09a00420ccc01b0dcd065e00d8208832b006c198418f90fe00420c5c01b0da9062600d85a2830f006c46e4185803618ca0c1c01b29f105fe00d88d6804b006c01241758036457a0b7c01b250d05b600d914c82d74f9c0084169a5ea00420a1c75100210476393801082371c5c00841198e2a0042086c757002103f600d814281e7006c62b40e98036317a069c01b18f102e600d83628167006c11440ad8036294a055c01b14b5028e00d8a5481331cac0084085803631fa041c01b17ed01ee00d8c8c80e7006c641406b8e520042021c70d27a500661e98d42800f34fc2f48d30800b001c759801909fe001200cc0071d6636ec09a80b300323ac2003c4bb000e04d40414007800e3a8c01a82ad0566001474f8e9b0626193483487df102e026431a85051d6100160088035055a3a7c1598e9b0462001c751831307ee4b5c00280411ca6388c325926d1d65010602382e30fae42fc3e187f504b6022c3ea4007802200d41f183f702ee004400d803505523a7c1578e9b00861de48418231056a0f8c1fb8e85068e3abc8a280070366043401b4007802200d402187791d0a0aa474f82af1d3608c484183471d5e0ad46dd804107ee01ac0038e8d080a100c75083c10c9619340cb8eb2800f3a1475b81fb0f6e1e9408d816b03e606d400385e708fe2cfc1d4406b8022006c01a82a91d3e0abc74d823100861de484183471d5e0f8c34140438022006c0358035056a36ec1578e9b00820f8c1fb8f8b008601ec0418eb10682457c0bb81b280d7006c0088035056a36ec1fb80f312a23a5a034c01b06e1005600882b30029) (ReplayFast.packedGroup 6 0x402c360917300ee0212003c01d0832001c0f181410019001e02280050232052420c8007034e04d40b7808d002e007400581b70012021c2018073004602bc006859f03d2017445284d100720152006c045000a052409a80650012001c043807306f6023420c81530b3a066c2688036800f001408c8017000e00340db80090806008a006c045026a023400b8419029200740f187ab01fe167401b84710085001e0228135011a005c20c8149003a038c00381e30f5603fc2ce8024800f005c0718045026a02340a48065001623a40db800906ea100c20380110b3e00f400f8007029a011409a808d006e402c00b8df7003a071400a801900de209407081810729001e0228005026a005c0718df7001a00840e2800680430014026804b0606029c33d8045026a01cc0468df70c960074010802d01763f1c7d281951ced00867cb8fab1eda21bc7c2401f808a052409a801701c637dc04680ef078600bc7e54011808a001408c8149026a06dc00486f911d2005c071808d003a47842ce866100e600ac07780548013001408c8149083205bc00e800b01ee16741e58860800b052409a80050022013400440118016072a004c135003e002401380108013001409a804b25ae008426c801d00123c747978f471cb601cc01a4009800a04d402592d70042136400e81151cae3c6c796909b008e0b8c36980731e420a2418980091d6a3c9c8bf8f448067012c96b801d00663c747978f471cb600d67918313046201048f4403380964b5c00e80bb022a395c79f8f1b1e5a011c171859d0da601cc4b28dd906263c82013c10300b6065c0078198804304d4002800b01b60524030401f826a001400f81490832007496b94fc803f10640c1801700160524002859f00d204d4066805301fe047c06d8471003e008c013840302b9007e0058045026a00140668df70835001609a926d029200d40bb803f026a00cc01b859d003a00ac096806900420524002800b096e53dc1f2803b00aa040400f841902de05fa01dc0211e0a05fc01d403f826a00840a4803502ee00cc01b859d003a00ac0b34033825e00860a48135008a37dc019802080730224077403380ca05240c64021803a00cc0108039025900860228df7001e04d40104033808a37dc0078135003a000c010c01100b60662002c135007e045c46880eb00a2005c0108005006601d4009c03300ca01240a4803d086a007400180450a42035c2bc83cd244e04cc1ff80128093032ca124033801601142cf8069124e15e491383fd25810016010803f022e23440758051002e002c019801d006e01540968069029216744748031002200ac047804f000a012400083c2800b001470b80ed1cf1013e246800b00ba0314a5f4049829200fc08b88d1003a04b400b818901d623a401b859d005601540c58b4c8043019401f811711a2005c00e805f00da01f40968ac10292008201fc55b002e1814000803b826a48fc0a4801d0af204b4010c197003f040c0084017803a002c20c8079002e013c0b081e50042018c01f401d808a007c01d80830832052409a8175011a136400e859d0092013c0b64049810610640d0800b029205d4034804523fe00ec00f8471009200d40ab812b004e0aec04a869900cd01260418045026a023401d801f029205d426c847100aa37dc0e280930206006201dc135020e002c0ce806b0b3d002e02286f30df6165c0a481350016007c0418749011a061c01b400b808a1bcc09a8065029200ec2cb807101c60204048800b00fe032c0018199027e00c402d94a5038a004409981250092022c12b8ab880170244040803b00e2038c09a85910b2e00dc805893500150246040803b00e2038c0228599026a05242cb84191bee02340d180bf038e05342f48015038a038469b40818b3204d40a492d721f60962038c6f30b3204d40a485970dee000404b809125ae012c03986450cc243ec86180710101025e37981350df649b4360880e8123000409a85970af20072045cf671bce03447b540898b3a00e40154085a016203408b405580aa3f4c0618e1880c31a8c066402b80c200ac0d94061825a01841d8406b80d61a8a017c5d9035d0056017914a801b005400640838386003203ac38d001901ce156800c80d706940064069823a0032026c2b50019012e159800c80930a94006404580d6003201bc509003900be2f48a66803f00340d4801f016500ae08a80c31b71007e0068135035205d40158119037e007c01b802f009201140ce8024809306e42cf4037801a06a40ba8049030e098c238900b0296054200fc00d0352007c0ba94bf0b2e00dc2388150806f00340d48175026a007c0158ee516a61674026806b023201a401b815702d606d405b804b08061014507830280d300340d48175037a1b2a003c0070116006202ac11501823872026c00d00d637da017c00d035202a496b80258086007200fc6b7001a080403581a9005604d400f8127004a00ba00fc00d0d4a049c04e8139004a007c02681d100aa10b4098404d801a027402680558bb603ca026c4510bb620746028a6f19c6213c2c1402b801a057c0e1802b014d012e212816c8047050c0114035813a0032011c0af02d50076058815a801b05a40a4801d00460a6ca1d8023003a0a6c01a818f0e5e003415e8f73009645f41dd862511d23332025c0230236))) (q (ReplayFast.packedGroup 4 0x59407381130023015c0398298800301140028149001204d4007800b0006167c48b81730d4a00040038065003a1b9402686af02ca1814a5f802b0e3e0152006c007008a0034a5292ae801b000c005859e801304bc0028001274e019435285cd022e001c13b4003800e052409a80650016167400193e900a6517c0048037001a04dc00893a70026045a008c1350b3a001c032814900064fa4029800900f600da006c00700ca052400193e900a616740048037026e017a004c003026a01940038149086a402c8b98137022d000e002813500ca0524003859d00121cc495a800d02ca000c32f804d00e61cf400a4003829204d40328007001a05942ce80370af2001408c8007029216740048731256a007409a8065001a059400181990036004412b80310016105c033843500021a9456081890c0a045c2f7808a8023001c214400d826a052406d957b0019002602280050232052409a800b00220df40918625149a52942bc801701b655ec0044017808a002c002811900220df40918625149a04d40328007029252942bc840f0e660bc430e859d02ca00dc03980158066001c0a48135027d004609a80650292001c2ce815900a600440b280370af2011436b87328023001c0a4806502b2014c006c54f0013001409a8065000e052421a859d006e) (q (ReplayFast.packedGroup 2 0x4d8480580010012007448b8935001e04fc02c400f8006001c09a801d039a030c6d0400d8016000c2cf800d00520012006c00b0006167c0008009000e052409a801d122e3b94006813f02590036002811900210006004800d001e000c00380050232052409a8065003a002c2cf89171dca000436c86af0d62) (ReplayFast.packedGroup 1 0xc00281350232002c2cf800d0682122c06f800110a612dc45d84c68003052409a800b0006167c006834101b61a8c00391dd018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37957 : (runProg 6 (evenMask 217) (s37957,get4 s37957 0) p37957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h102 h106 h107 h108 h112 h116 h119
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,(R Z4667 u112 112),Z758,Z758⟩,⟨(R u93 Z1484 93),Z5453,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),(R Z6841 u28 28),(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩⟩,⟨⟨(R Z165 u20 20),Z3830,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z928,(R Z4870 u107 107),Z928,Z928⟩,⟨(R u1 Z1663 1),(R Z5636 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7040,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4195,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1121,(R Z5008 u102 102),Z1121,Z1121⟩,⟨(R u108 Z1855 108),(R (R Z5733 u102 102) u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z3019 57),Z7280,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z551,(R Z4478 u107 107),Z551,Z551⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5316 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u112 112),(R Z5851 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3357,Z7602,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,(R Z4740 u102 102),Z798,Z798⟩,⟨(R u126 Z1544 126),Z5483,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),Z6885,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,Z4892,Z969,Z969⟩,⟨Z1724,(R Z5660 u102 102),Z1724,Z1724⟩,⟨(R u126 Z2816 126),Z7113,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4271 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5042,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1920 u102 102),(R Z5751 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3071,Z7416,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4527 u102 102) u112 112),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1362 u28 28),Z5360,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2200,Z6715,Z2200,Z2200⟩,⟨Z3415,Z7705,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),Z4794,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u93 Z1590 93),Z5507,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6907 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R Z297 u102 102),Z3982,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4947,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1782,(R Z5689 u112 112),Z1782,Z1782⟩,⟨(R u119 Z2868 119),Z7191,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4327 u102 102),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1208 u20 20),Z5239,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5810 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z3245 119),Z7463,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨Z652,(R (R Z4595 u107 107) u112 112),Z652,Z652⟩,⟨Z1385,(R Z5387 u107 107),Z1385,Z1385⟩,⟨(R u46 Z2304 46),Z6751,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3449,(R Z7754 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),(R Z4842 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1641,(R Z5606 u102 102),Z1641,Z1641⟩,⟨(R Z2663 u116 116),(R Z6961 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,Z4986,Z1082,Z1082⟩,⟨(R u52 Z1821 52),(R (R Z5717 u102 102) u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2920,Z7233,Z2920,Z2920⟩⟩,⟨⟨Z500,(R Z4427 u102 102),Z500,Z500⟩,⟨Z1228,(R (R Z5278 u107 107) u112 112),Z1228,Z1228⟩,⟨Z2038,Z5833,Z2038,Z2038⟩,⟨Z3318,(R Z7528 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z700 u110 110),Z4640,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1428 84),Z5406,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6790,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3574,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,Z4674,Z771,Z771⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5459 u102 102),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u46 Z2456 46),Z6849,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u84 Z183 84),Z3837,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z940 u20 20),(R Z4875 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1675 1),Z5642,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2751,Z7060,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z366 71),(R Z4210 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1126,(R Z5021 u107 107),Z1126,Z1126⟩,⟨(R Z1867 u116 116),(R (R Z5737 u102 102) u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3029 57),(R Z7322 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4488 u112 112),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1316,Z5325,Z1316,Z1316⟩,⟨(R u57 Z2097 57),Z5856,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3375,Z7636,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z807 u79 79) u112 112),Z4746,(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨Z1558,(R Z5488 u112 112),Z1558,Z1558⟩,⟨(R u121 Z2548 121),Z6889,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,Z3883,Z267,Z267⟩,⟨(R u84 Z1001 84),Z4897,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1738 u42 42),(R (R Z5673 u107 107) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u119 Z2854 119),(R Z7130 u28 28),(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4286 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5048,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1925,(R Z5791 u107 107),Z1925,Z1925⟩,⟨(R u108 Z3116 108),Z7429,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4531 u102 102),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1366 u28 28),(R Z5365 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2210 u44 44),Z6720,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3425,Z7715,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z4807,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1604 u79 79),(R Z5591 u112 112),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6920,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z4002,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,Z4954,Z1046,Z1046⟩,⟨Z1791,Z5693,Z1791,Z1791⟩,⟨(R u119 Z2874 119),Z7197,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u106 Z479 106),Z4339,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u84 Z1213 84),(R Z5251 u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2007 71),(R Z5818 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z3255 119),Z7471,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z663,(R Z4602 u107 107),Z663,Z663⟩,⟨Z1389,Z5391,Z1389,Z1389⟩,⟨Z2334,Z6759,Z2334,Z2334⟩,⟨Z3471,Z7777,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),Z4848,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1646,(R Z5619 u107 107),Z1646,Z1646⟩,⟨(R u52 Z2671 52),(R Z6993 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z334,Z4074,Z334,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4991 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u52 Z1828 52),(R (R Z5721 u102 102) u107 107),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z2941 57),(R Z7249 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,Z4440,Z514,Z514⟩,⟨(R u57 Z1244 57),Z5287,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2047,(R Z5838 u112 112),Z2047,Z2047⟩,⟨Z3325,Z7547,Z3325,Z3325⟩⟩,⟨⟨(R Z704 u110 110),(R Z4649 u112 112),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1432,Z5411,Z1432,Z1432⟩,⟨Z2404,(R Z6808 u28 28),Z2404,Z2404⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z777,Z4698,Z777,Z777⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5463 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6857,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z187 84),Z3859,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z944 84),(R Z4883 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1695 65),Z5650,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u119 Z2761 119),(R Z7072 u28 28),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4227 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R Z5029 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1894,(R Z5741 u102 102),Z1894,Z1894⟩,⟨(R u57 Z3034 57),(R Z7357 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 Z576 108),Z4506,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1337 u122 122),Z5346,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5862,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3382,Z7660,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4771,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1574 u29 29),(R Z5492 u112 112),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2560,Z6893,Z2560,Z2560⟩⟩,⟨⟨Z271,Z3911,Z271,Z271⟩,⟨(R u84 Z1008 84),Z4924,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u106 Z1752 106),(R Z5679 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u119 Z2858 119),Z7147,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z440,Z4294,Z440,Z440⟩,⟨Z1182,Z5054,Z1182,Z1182⟩,⟨Z1931,(R (R Z5796 u107 107) u112 112),Z1931,Z1931⟩,⟨(R u126 Z3208 126),Z7441,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4542 u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1373,(R Z5369 u102 102),Z1373,Z1373⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6726,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3433,(R Z7738 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R Z4831 u112 112),Z859,Z859⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5597,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2639 u55 55),Z6927,(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨(R u7 Z316 7),Z4018,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,Z4960,Z1056,Z1056⟩,⟨Z1803,Z5699,Z1803,Z1803⟩,⟨Z2878,Z7215,Z2878,Z2878⟩⟩,⟨⟨Z483,Z4350,Z483,Z483⟩,⟨(R u84 Z1220 84),(R (R Z5261 u102 102) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2016 71),(R Z5822 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3291 126),(R Z7491 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z679,(R Z4622 u112 112),Z679,Z679⟩,⟨Z1393,(R Z5397 u112 112),Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),Z6771,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3491,Z7809,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),(R Z4853 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1652,Z5626,Z1652,Z1652⟩,⟨(R u52 Z2678 52),(R Z6998 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4094 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1106,Z4999,Z1106,Z1106⟩,⟨(R u52 Z1837 52),(R (R Z5725 u102 102) u112 112),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2955 121),Z7258,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4447,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 Z1270 121),(R Z5293 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2054,(R Z5842 u112 112),Z2054,Z2054⟩,⟨Z3335,(R Z7578 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z714 7),(R Z4654 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1436,(R Z5432 u102 102),Z1436,Z1436⟩,⟨Z2415,Z6818,Z2415,Z2415⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z782,Z4730,Z782,Z782⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5479 u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u57 Z2518 57),Z6866,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R Z4887 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1703 65),(R (R Z5656 u102 102) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2803 126),Z7079,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4263,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R Z5038 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1909,(R Z5746 u102 102),Z1909,Z1909⟩,⟨(R u121 Z3055 121),Z7399,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4522 u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1341,(R Z5354 u107 107),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5868,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3388,(R Z7690 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z4787,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u93 Z1581 93),Z5500,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2592,Z6898,Z2592,Z2592⟩⟩,⟨⟨Z290,(R Z3947 u112 112),Z290,Z290⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4941 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1761 u102 102),Z5685,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u119 Z2863 119),Z7176,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R Z462 u42 42),Z4318,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1203 u20 20),(R Z5211 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z1939 46),(R (R Z5800 u107 107) u112 112),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z7448 u28 28),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z632,(R Z4550 u102 102),Z632,Z632⟩,⟨Z1378,(R Z5382 u107 107),Z1378,Z1378⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),Z6741,(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,⟨Z3443,(R Z7745 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z884,Z4836,Z884,Z884⟩,⟨Z1637,(R Z5602 u102 102),Z1637,Z1637⟩,⟨(R u119 Z2656 119),Z6940,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u71 Z321 71),Z4028,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1072,(R Z4980 u102 102),Z1072,Z1072⟩,⟨(R Z1816 u107 107),Z5703,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u119 Z2908 119),Z7219,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨Z487,Z4422,Z487,Z487⟩,⟨Z1224,(R Z5265 u102 102),Z1224,Z1224⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5827,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u126 Z3303 126),Z7507,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z686,Z4628,Z686,Z686⟩,⟨Z1424,(R Z5401 u112 112),Z1424,Z1424⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6784,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3501⟩⟩,⟨⟨⟨Z156,Z3823,Z156,Z156⟩,⟨Z909,(R Z4857 u102 102),Z909,Z909⟩,⟨Z1656,(R Z5632 u112 112),Z1656,Z1656⟩,⟨(R u52 (R Z2692 u20 20) 52),Z7017,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4102,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1113,(R Z5004 u102 102),Z1113,Z1113⟩,⟨Z1848,(R Z5729 u102 102),Z1848,Z1848⟩,⟨(R u121 Z2962 121),Z7267,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4466,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u121 Z1277 121),(R Z5297 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5847 u112 112),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z3351,(R Z7590 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R Z4660 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1443,(R Z5443 u102 102),Z1443,Z1443⟩,⟨Z2425,Z6832,Z2425,Z2425⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z765,(R Z4670 u112 112),Z765,Z765⟩,⟨(R u93 Z1485 93),(R Z5456 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6842 u28 28),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R Z166 u20 20),Z3832,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z932,(R Z4871 u107 107),Z932,Z932⟩,⟨(R u1 Z1666 1),(R Z5637 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7043 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4203,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1123,(R Z5009 u102 102),Z1123,Z1123⟩,⟨Z1857,(R (R Z5734 u102 102) u112 112),Z1857,Z1857⟩,⟨(R u57 Z3020 57),Z7299,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,Z4482,Z557,Z557⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5320 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5852 u112 112),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3359,Z7613,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z801,(R Z4742 u107 107),Z801,Z801⟩,⟨(R u126 Z1545 126),Z5484,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2542 121),Z6886,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),Z4893,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1734 u42 42),(R Z5661 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2821 u102 102),Z7123,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4272 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5044,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R Z1921 u102 102),(R Z5752 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7418,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4528 u102 102) u112 112),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1363 u28 28),Z5361,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2202,Z6716,Z2202,Z2202⟩,⟨Z3417,Z7707,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),Z4797,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u93 Z1592 93),(R Z5587 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6909,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R Z298 u102 102),Z3986,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1023,Z4950,Z1023,Z1023⟩,⟨Z1787,(R Z5690 u112 112),Z1787,Z1787⟩,⟨(R u119 Z2869 119),(R Z7192 u28 28),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4334 u107 107),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1209 84),(R Z5240 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1990 7),(R Z5815 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z3246 119),Z7465,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨Z653,(R Z4598 u107 107),Z653,Z653⟩,⟨Z1386,(R Z5388 u107 107),Z1386,Z1386⟩,⟨Z2310,(R Z6754 u28 28),Z2310,Z2310⟩,⟨Z3465,(R Z7756 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z895,Z4843,Z895,Z895⟩,⟨Z1642,(R Z5607 u102 102),Z1642,Z1642⟩,⟨(R u52 Z2667 52),Z6975,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z329 71),Z4046,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z4988,Z1088,Z1088⟩,⟨Z1822,(R (R (R Z5718 u102 102) u107 107) u112 112),Z1822,Z1822⟩,⟨Z2924,Z7241,Z2924,Z2924⟩⟩,⟨⟨Z503,(R Z4428 u102 102),Z503,Z503⟩,⟨Z1232,(R Z5279 u107 107),Z1232,Z1232⟩,⟨Z2041,Z5835,Z2041,Z2041⟩,⟨Z3319,Z7539,Z3319,Z3319⟩⟩,⟨⟨(R Z701 u110 110),Z4642,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u84 Z1429 84),Z5407,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6794,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z774,Z4676,Z774,Z774⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5460 u102 102),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u46 Z2458 46),Z6851,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u84 Z184 84),Z3841,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z941 u20 20),(R Z4876 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1689 65),Z5645,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2755,Z7061,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z367 71),(R Z4211 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1127,(R (R Z5022 u107 107) u112 112),Z1127,Z1127⟩,⟨Z1871,(R Z5738 u102 102),Z1871,Z1871⟩,⟨(R u57 Z3030 57),Z7337,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z573,Z4490,Z573,Z573⟩,⟨Z1322,Z5340,Z1322,Z1322⟩,⟨(R u57 Z2099 57),Z5858,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3376,Z7638,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z808 u79 79) u112 112),Z4748,(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨Z1559,(R Z5489 u112 112),Z1559,Z1559⟩,⟨(R u121 Z2550 121),Z6890,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z268,Z3884,Z268,Z268⟩,⟨(R u84 Z1002 84),Z4899,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u106 Z1740 106),(R Z5674 u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u119 Z2855 119),(R Z7132 u28 28),(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4287 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),Z5049,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z1926 46),(R Z5793 u107 107),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7431,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4532 u102 102),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1368,(R (R Z5366 u102 102) u112 112),Z1368,Z1368⟩,⟨(R Z2212 u44 44),Z6723,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3427,Z7724,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z4808,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨Z2613,Z6924,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z312 7),(R Z4006 u102 102),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1049 u29 29),(R Z4955 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1792,Z5695,Z1792,Z1792⟩,⟨(R u119 Z2875 119),Z7199,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨Z480,(R Z4342 u112 112),Z480,Z480⟩,⟨(R u84 Z1215 84),Z5257,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2010 71),(R Z5819 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3256,Z7474,Z3256,Z3256⟩⟩,⟨⟨(R u46 Z665 46),(R Z4610 u107 107),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1390,Z5392,Z1390,Z1390⟩,⟨Z2336,Z6761,Z2336,Z2336⟩,⟨Z3472,Z7788,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z4850 u102 102) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1649,(R Z5621 u107 107),Z1649,Z1649⟩,⟨(R u52 Z2672 52),(R Z6994 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4078 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4994,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u52 Z1830 52),(R (R Z5722 u102 102) u107 107),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z2945 57),(R Z7250 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z515,(R Z4442 u112 112),Z515,Z515⟩,⟨(R u57 Z1245 57),Z5288,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2048,(R Z5839 u112 112),Z2048,Z2048⟩,⟨Z3326,Z7549,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R Z4650 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1433,Z5415,Z1433,Z1433⟩,⟨Z2405,Z6810,Z2405,Z2405⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,Z4702,Z778,Z778⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5473 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2507,Z6858,Z2507,Z2507⟩⟩,⟨⟨Z189,Z3860,Z189,Z189⟩,⟨(R u84 Z945 84),(R Z4884 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1698 65),Z5651,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2764,Z7074,Z2764,Z2764⟩⟩,⟨⟨Z386,Z4246,Z386,Z386⟩,⟨(R u7 Z1135 7),Z5034,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1895,(R Z5742 u102 102),Z1895,Z1895⟩,⟨(R u121 Z3045 121),(R Z7359 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z577,Z4510,Z577,Z577⟩,⟨(R Z1338 u122 122),Z5347,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2126 121),Z5864,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,Z7668,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z4773 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1577 u29 29),(R Z5493 u112 112),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u52 Z2564 52),Z6894,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨Z272,Z3927,Z272,Z272⟩,⟨(R u84 Z1010 84),Z4925,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u106 Z1753 106),(R Z5680 u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u119 Z2859 119),Z7153,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨Z443,Z4302,Z443,Z443⟩,⟨Z1184,(R Z5197 u102 102),Z1184,Z1184⟩,⟨(R u46 Z1933 46),(R (R Z5797 u107 107) u112 112),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7444 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z621,(R Z4543 u102 102),Z621,Z621⟩,⟨Z1374,(R Z5370 u102 102),Z1374,Z1374⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6732,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3434,(R Z7741 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z4832,Z864,Z864⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5599 u102 102) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2651 119),(R Z6936 u28 28),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4022 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1058 93),Z4964,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1813 u107 107),Z5700,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u52 Z2897 52),Z7216,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u106 Z484 106),Z4359,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u84 Z1221 84),(R Z5262 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2018 71),Z5823,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3292 126),Z7503,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z680,(R Z4623 u112 112),Z680,Z680⟩,⟨Z1421,(R Z5398 u112 112),Z1421,Z1421⟩,⟨(R (R Z2345 u110 110) u125 125),Z6774,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3495,Z7824,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),(R Z4854 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1653,Z5627,Z1653,Z1653⟩,⟨(R u52 Z2680 52),Z7009,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4095 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,Z5000,Z1108,Z1108⟩,⟨(R Z1840 u44 44),(R Z5726 u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2956 121),Z7262,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4450,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u121 Z1271 121),(R Z5294 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2055,(R Z5844 u112 112),Z2055,Z2055⟩,⟨Z3337,Z7581,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),(R Z4655 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1437 84),Z5437,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2417,Z6821,Z2417,Z2417⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,Z4734,Z783,Z783⟩,⟨(R u126 Z1539 126),(R Z5480 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2524 57),Z6869,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R Z4888 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1704 65),(R Z5657 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2807 126),Z7090,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z5039 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1911,(R Z5747 u102 102),Z1911,Z1911⟩,⟨(R u121 Z3057 121),Z7404,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4523 u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1352,(R Z5356 u112 112),Z1352,Z1352⟩,⟨(R u106 Z2171 106),Z5869,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3390,(R Z7692 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R u1 Z825 1),(R Z4788 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u93 Z1583 93),Z5501,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2593,Z6901,Z2593,Z2593⟩⟩,⟨⟨Z294,Z3967,Z294,Z294⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4943 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1765,Z5686,Z1765,Z1765⟩,⟨(R u119 Z2864 119),Z7188,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R Z465 u42 42),Z4319,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1205 u20 20),Z5214,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1977,(R (R Z5801 u107 107) u112 112),Z1977,Z1977⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7450 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4551 u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1379,(R (R Z5383 u107 107) u112 112),Z1379,Z1379⟩,⟨Z2295,Z6743,Z2295,Z2295⟩,⟨Z3445,(R Z7748 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),Z4837,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1638,(R Z5603 u102 102),Z1638,Z1638⟩,⟨(R u119 Z2657 119),Z6941,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u71 Z322 71),Z4030,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,(R Z4982 u107 107),Z1076,Z1076⟩,⟨(R Z1817 u107 107),Z5705,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u119 Z2912 119),Z7220,(R u119 Z2912 119),(R u119 Z2912 119)⟩⟩,⟨⟨Z493,Z4423,Z493,Z493⟩,⟨(R u84 Z1225 84),(R Z5266 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5828,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u126 Z3305 126),Z7514,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z689,Z4630,Z689,Z689⟩,⟨(R u84 Z1425 84),(R Z5402 u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6785,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3503⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z910,(R Z4858 u102 102),Z910,Z910⟩,⟨Z1657,(R Z5633 u112 112),Z1657,Z1657⟩,⟨Z2719,Z7019,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),Z4110,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R (R Z5005 u102 102) u112 112),Z1114,Z1114⟩,⟨(R u108 Z1849 108),(R Z5730 u102 102),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2963 121),Z7273,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z546,(R Z4470 u102 102),Z546,Z546⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5298,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5848 u112 112),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3352,(R Z7591 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),(R Z4662 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1475 93),(R Z5447 u112 112),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2427,Z6834,Z2427,Z2427⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z768,(R Z4671 u112 112),Z768,Z768⟩,⟨(R u93 Z1487 93),(R (R Z5457 u102 102) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),(R Z6843 u28 28),(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩⟩,⟨⟨(R u84 Z179 84),Z3833,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z935,(R Z4873 u107 107),Z935,Z935⟩,⟨(R u1 Z1672 1),Z5638,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2748 119),Z7048,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u71 Z364 71),Z4206,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1124,(R Z5010 u102 102),Z1124,Z1124⟩,⟨(R u108 Z1859 108),(R (R Z5735 u102 102) u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3021 57),Z7300,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4486 u112 112),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5321,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2083,Z5854,Z2083,Z2083⟩,⟨Z3372,Z7624,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z805 u79 79),(R Z4744 u112 112),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u126 Z1546 126),Z5485,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2544 121),Z6887,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),Z4895,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1735,(R Z5662 u102 102),Z1735,Z1735⟩,⟨(R u119 Z2852 119),(R Z7128 u28 28),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4278 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5045,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1922 u102 102),(R (R Z5789 u107 107) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u108 Z3103 108),Z7420,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z589,(R Z4529 u102 102),Z589,Z589⟩,⟨(R Z1364 u28 28),Z5362,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2204,Z6717,Z2204,Z2204⟩,⟨Z3422,Z7709,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z4802 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u93 Z1594 93),(R Z5589 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6911,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3990,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1030,Z4951,Z1030,Z1030⟩,⟨Z1788,(R Z5691 u112 112),Z1788,Z1788⟩,⟨(R u119 Z2872 119),Z7193,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z477,(R Z4335 u107 107),Z477,Z477⟩,⟨Z1210,Z5245,Z1210,Z1210⟩,⟨(R u7 Z1992 7),(R Z5816 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3247,Z7468,Z3247,Z3247⟩⟩,⟨⟨Z654,(R Z4599 u107 107),Z654,Z654⟩,⟨Z1387,(R Z5389 u107 107),Z1387,Z1387⟩,⟨(R Z2321 u61 61),Z6755,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3469,(R Z7760 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨Z897,Z4844,Z897,Z897⟩,⟨Z1643,(R Z5617 u107 107),Z1643,Z1643⟩,⟨(R u52 Z2668 52),Z6976,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4058,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4989,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u52 Z1824 52),(R (R Z5719 u102 102) u107 107),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2930 u116 116),Z7245,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z509,(R Z4434 u107 107),Z509,Z509⟩,⟨Z1235,(R Z5285 u112 112),Z1235,Z1235⟩,⟨Z2042,Z5836,Z2042,Z2042⟩,⟨Z3322,Z7541,Z3322,Z3322⟩⟩,⟨⟨(R Z702 u110 110),Z4644,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1430,Z5409,Z1430,Z1430⟩,⟨Z2401,Z6795,Z2401,Z2401⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z775,Z4682,Z775,Z775⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5461 u102 102),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2463,Z6853,Z2463,Z2463⟩⟩,⟨⟨Z185,Z3854,Z185,Z185⟩,⟨(R Z942 u20 20),Z4881,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1692 65),Z5646,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u119 Z2757 119),Z7063,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4212 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1128,(R Z5026 u107 107),Z1128,Z1128⟩,⟨Z1879,(R Z5739 u102 102),Z1879,Z1879⟩,⟨(R u57 Z3031 57),(R Z7354 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z574,Z4494,Z574,Z574⟩,⟨Z1328,(R Z5341 u102 102),Z1328,Z1328⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5860,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3378,(R Z7645 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z809 u79 79) u112 112),Z4749,(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1560,(R Z5490 u112 112),Z1560,Z1560⟩,⟨(R u121 Z2551 121),(R Z6891 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z269,Z3885,Z269,Z269⟩,⟨(R u84 Z1004 84),Z4901,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1741,(R Z5675 u107 107),Z1741,Z1741⟩,⟨(R u119 Z2856 119),(R Z7134 u28 28),(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4288 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5050,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1928,(R Z5794 u107 107),Z1928,Z1928⟩,⟨(R u126 Z3201 126),Z7437,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z593,(R Z4535 u102 102),Z593,Z593⟩,⟨Z1369,(R Z5367 u102 102),Z1369,Z1369⟩,⟨(R Z2213 u44 44),Z6724,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3428,(R Z7734 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R Z4827 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,Z5593,Z1614,Z1614⟩,⟨(R u52 Z2623 52),Z6925,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4007 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u93 Z1051 93),(R Z4957 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1794,Z5696,Z1794,Z1794⟩,⟨(R u119 Z2876 119),Z7203,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4343 u112 112),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1217,(R (R Z5259 u102 102) u107 107),Z1217,Z1217⟩,⟨(R u71 Z2012 71),(R Z5820 u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u119 Z3257 119),Z7480,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4614 u107 107),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1391,Z5394,Z1391,Z1391⟩,⟨Z2339,Z6764,Z2339,Z2339⟩,⟨Z3475,Z7798,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),(R Z4851 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1650,(R Z5623 u107 107),Z1650,Z1650⟩,⟨(R u52 Z2674 52),(R Z6995 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4079 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,(R Z4995 u112 112),Z1103,Z1103⟩,⟨Z1831,(R (R Z5723 u102 102) u107 107),Z1831,Z1831⟩,⟨(R u57 Z2947 57),(R Z7252 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z519,(R Z4443 u112 112),Z519,Z519⟩,⟨(R u121 Z1265 121),Z5289,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2052,(R Z5840 u112 112),Z2052,Z2052⟩,⟨Z3327,Z7558,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z710 7),(R Z4651 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1434 84),Z5416,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2407,Z6811,Z2407,Z2407⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z779,Z4706,Z779,Z779⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5474 u107 107) u112 112),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u57 Z2509 57),Z6860,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R u84 Z947 84),(R Z4885 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1700 65),(R (R Z5654 u102 102) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2770 u125 125),Z7075,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z387,Z4254,Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5036 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1897,(R Z5744 u102 102),Z1897,Z1897⟩,⟨(R u121 Z3046 121),Z7372,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z578,(R (R Z4518 u102 102) u107 107),Z578,Z578⟩,⟨(R Z1339 u122 122),Z5349,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2128 121),Z5866,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,Z7670,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z819 1),Z4776,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1578,Z5497,Z1578,Z1578⟩,⟨(R u52 Z2576 52),Z6895,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z285,(R Z3931 u102 102),Z285,Z285⟩,⟨(R u84 Z1013 84),(R Z4926 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1754,Z5682,Z1754,Z1754⟩,⟨(R u119 Z2860 119),Z7158,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨Z452,Z4306,Z452,Z452⟩,⟨Z1196,Z5200,Z1196,Z1196⟩,⟨(R u46 Z1935 46),(R (R Z5798 u107 107) u112 112),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3211,(R Z7445 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z625 u29 29),(R Z4546 u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1375,(R Z5371 u102 102),Z1375,Z1375⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6733,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3437,(R Z7742 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z873,Z4833,Z873,Z873⟩,⟨Z1633,(R Z5600 u102 102),Z1633,Z1633⟩,⟨(R u119 Z2652 119),Z6938,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4023 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1064 93),Z4965,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1814,Z5701,Z1814,Z1814⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z7217 u28 28),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u106 Z485 106),Z4362,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1222,(R Z5263 u102 102),Z1222,Z1222⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5825,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u126 Z3294 126),Z7504,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z681,(R Z4624 u112 112),Z681,Z681⟩,⟨(R u84 Z1422 84),(R Z5399 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6780,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,(R Z4855 u102 102),Z907,Z907⟩,⟨Z1654,Z5629,Z1654,Z1654⟩,⟨(R u52 Z2683 52),Z7011,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4096 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1109,Z5001,Z1109,Z1109⟩,⟨Z1845,(R Z5727 u102 102),Z1845,Z1845⟩,⟨(R u121 Z2957 121),Z7265,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4458,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5295 u112 112),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2062,(R Z5845 u112 112),Z2062,Z2062⟩,⟨Z3339,(R Z7588 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),(R Z4658 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1438 84),Z5441,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2418,Z6822,Z2418,Z2418⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z795,Z4736,Z795,Z795⟩,⟨(R u126 Z1541 126),(R Z5481 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),Z6875,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z4889,Z958,Z958⟩,⟨Z1706,(R Z5658 u102 102),Z1706,Z1706⟩,⟨(R u126 Z2809 126),(R Z7097 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4268,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R Z5040 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1914,(R Z5748 u102 102),Z1914,Z1914⟩,⟨(R u121 Z3059 121),Z7406,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z583,(R Z4524 u102 102),Z583,Z583⟩,⟨Z1355,Z5357,Z1355,Z1355⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5872,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3412,(R Z7694 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R Z4792 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1584,Z5502,Z1584,Z1584⟩,⟨Z2596,Z6902,Z2596,Z2596⟩⟩,⟨⟨(R Z295 u102 102),Z3971,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4945 u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1773,(R Z5687 u112 112),Z1773,Z1773⟩,⟨(R u119 Z2865 119),Z7189,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R u106 Z470 106),Z4322,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1206,(R Z5215 u112 112),Z1206,Z1206⟩,⟨(R u7 Z1981 7),(R Z5802 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z7458,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4590 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1381,(R Z5384 u107 107),Z1381,Z1381⟩,⟨(R u46 Z2296 46),Z6745,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3446,(R Z7749 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),(R Z4838 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1639,(R Z5604 u102 102),Z1639,Z1639⟩,⟨(R u119 Z2658 119),Z6943,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u71 Z325 71),Z4034,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,(R Z4984 u112 112),Z1077,Z1077⟩,⟨Z1818,Z5706,Z1818,Z1818⟩,⟨(R u119 Z2913 119),Z7222,(R u119 Z2913 119),(R u119 Z2913 119)⟩⟩,⟨⟨Z497,(R Z4425 u102 102),Z497,Z497⟩,⟨(R u84 Z1226 84),(R Z5267 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2030,Z5829,Z2030,Z2030⟩,⟨(R Z3315 u112 112),Z7515,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z690,Z4634,Z690,Z690⟩,⟨Z1426,Z5403,Z1426,Z1426⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6786,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3505⟩⟩,⟨⟨⟨Z163,Z3827,Z163,Z163⟩,⟨Z915,(R Z4868 u107 107),Z915,Z915⟩,⟨Z1658,(R Z5634 u112 112),Z1658,Z1658⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7024,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4114,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1118,(R Z5006 u102 102),Z1118,Z1118⟩,⟨Z1851,(R Z5731 u102 102),Z1851,Z1851⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7275,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z547,(R Z4471 u102 102),Z547,Z547⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5301,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2079 u102 102),(R Z5849 u112 112),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3353,(R Z7592 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R Z4663 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1479 93),Z5448,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2441,(R Z6839 u28 28),Z2441,Z2441⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z770,(R Z4672 u112 112),Z770,Z770⟩,⟨(R u93 Z1490 93),(R Z5458 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6845 u28 28),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩⟩,⟨⟨(R u84 Z181 84),Z3835,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z938 u20 20),(R Z4874 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1674 1),Z5641,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u119 Z2749 119),Z7050,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4209 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1125,(R Z5011 u102 102),Z1125,Z1125⟩,⟨(R u108 Z1862 108),(R (R Z5736 u102 102) u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z3022 57),Z7302,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4487 u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5322,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z5855,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,Z7635,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z806 u79 79) u112 112),Z4745,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨Z1553,Z5486,Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6888,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨(R u84 Z999 84),Z4896,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1736 u42 42),(R Z5672 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u119 Z2853 119),(R Z7129 u28 28),(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u65 Z427 65),Z4282,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z5046,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1923,(R Z5790 u107 107),Z1923,Z1923⟩,⟨(R u108 Z3107 108),Z7427,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4530 u102 102),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1365 u28 28),(R (R Z5364 u102 102) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,Z6719,Z2207,Z2207⟩,⟨Z3424,Z7713,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z4806 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1597,Z5590,Z1597,Z1597⟩,⟨(R Z2611 u122 122),Z6912,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3998,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1044 u29 29),Z4953,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1790,(R Z5692 u112 112),Z1790,Z1790⟩,⟨(R u119 Z2873 119),Z7195,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z478,Z4338,Z478,Z478⟩,⟨Z1212,(R Z5247 u102 102),Z1212,Z1212⟩,⟨(R u7 Z1995 7),(R Z5817 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z3254 119),Z7469,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z657,(R Z4600 u107 107),Z657,Z657⟩,⟨Z1388,(R Z5390 u112 112),Z1388,Z1388⟩,⟨Z2332,Z6757,Z2332,Z2332⟩,⟨Z3470,Z7773,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z4846,Z899,Z899⟩,⟨Z1644,(R (R Z5618 u107 107) u112 112),Z1644,Z1644⟩,⟨(R u52 Z2669 52),Z6985,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4062,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4990,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1825,(R (R Z5720 u102 102) u107 107),Z1825,Z1825⟩,⟨(R u57 Z2939 57),(R Z7248 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z512,Z4439,Z512,Z512⟩,⟨(R u57 Z1239 57),Z5286,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2044,Z5837,Z2044,Z2044⟩,⟨Z3323,Z7543,Z3323,Z3323⟩⟩,⟨⟨(R Z703 u110 110),Z4646,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1431 84),Z5410,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2402,Z6803,Z2402,Z2402⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z776,Z4686,Z776,Z776⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5462 u102 102),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u46 Z2469 46),Z6856,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u84 Z186 84),Z3858,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z943,Z4882,Z943,Z943⟩,⟨(R u65 Z1694 65),Z5648,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 Z2758 119),Z7069,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u71 Z369 71),Z4224,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R Z5028 u107 107),Z1129,Z1129⟩,⟨Z1893,(R Z5740 u102 102),Z1893,Z1893⟩,⟨(R u57 Z3032 57),(R Z7355 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z575,Z4502,Z575,Z575⟩,⟨(R Z1336 u122 122),(R Z5345 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5861,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3380,(R Z7649 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z4750,Z811,Z811⟩,⟨Z1563,(R Z5491 u112 112),Z1563,Z1563⟩,⟨Z2556,Z6892,Z2556,Z2556⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨(R u84 Z1007 84),Z4902,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u106 Z1746 106),(R Z5677 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u119 Z2857 119),Z7140,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z436,Z4290,Z436,Z436⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5052,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u46 Z1929 46),(R Z5795 u107 107),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3203 126),Z7439,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,(R Z4539 u102 102),Z599,Z599⟩,⟨Z1372,(R Z5368 u102 102),Z1372,Z1372⟩,⟨(R Z2214 u44 44),Z6725,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3430,(R Z7736 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z4829 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5596,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z6926,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z315 7),(R Z4014 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1054 93),(R Z4959 u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1797,Z5697,Z1797,Z1797⟩,⟨(R u119 Z2877 119),Z7210,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨(R u106 Z482 106),Z4347,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1219 84),(R Z5260 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5821 u112 112),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R Z3260 u125 125),Z7489,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4618 u107 107),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1392,Z5396,Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6769 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3489,Z7803,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3800,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z4852 u102 102) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1651,(R Z5625 u112 112),Z1651,Z1651⟩,⟨(R u52 Z2677 52),(R Z6996 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4086 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,Z4997,Z1105,Z1105⟩,⟨(R u52 Z1834 52),(R (R Z5724 u102 102) u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7254 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z522,Z4446,Z522,Z522⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5290,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2053,(R Z5841 u112 112),Z2053,Z2053⟩,⟨Z3333,(R Z7568 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z713 7),(R Z4652 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1435 84),Z5417,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2413,Z6813,Z2413,Z2413⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z780,Z4722,Z780,Z780⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5477 u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u57 Z2512 57),Z6864,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z4886 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1701 65),(R Z5655 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2800 126),Z7077,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4262,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R Z5037 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1908,(R Z5745 u102 102),Z1908,Z1908⟩,⟨(R u121 Z3048 121),Z7378,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4519 u102 102) u107 107),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1340 u122 122),(R Z5352 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5867,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3386,Z7679,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z821 1),(R Z4777 u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u93 Z1580 93),Z5498,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6896,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z287,(R Z3939 u107 107),Z287,Z287⟩,⟨(R u84 Z1017 84),(R Z4930 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u106 Z1758 106),Z5684,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u119 Z2862 119),Z7164,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨Z454,Z4310,Z454,Z454⟩,⟨Z1197,(R Z5201 u112 112),Z1197,Z1197⟩,⟨Z1937,(R (R Z5799 u107 107) u112 112),Z1937,Z1937⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z7446 u28 28),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4547 u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1376,(R Z5372 u102 102),Z1376,Z1376⟩,⟨(R u108 Z2288 108),(R Z6738 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3441,(R Z7743 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3753,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,Z4835,Z882,Z882⟩,⟨Z1634,(R (R Z5601 u102 102) u112 112),Z1634,Z1634⟩,⟨Z2655,Z6939,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z4026,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1067 93),Z4979,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1815 u107 107),Z5702,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u119 Z2907 119),Z7218,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R u106 Z486 106),Z4366,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1223,(R Z5264 u102 102),Z1223,Z1223⟩,⟨(R u71 Z2021 71),Z5826,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3301 126),Z7505,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z683,Z4626,Z683,Z683⟩,⟨Z1423,(R Z5400 u112 112),Z1423,Z1423⟩,⟨(R Z2347 u125 125),(R Z6783 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3500⟩⟩,⟨⟨⟨Z141,Z3806,Z141,Z141⟩,⟨Z908,(R Z4856 u102 102),Z908,Z908⟩,⟨Z1655,Z5630,Z1655,Z1655⟩,⟨(R u52 (R Z2690 u20 20) 52),Z7013,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4098,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1112,(R (R Z5003 u102 102) u107 107),Z1112,Z1112⟩,⟨(R u108 Z1846 108),(R Z5728 u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2961 121),Z7266,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z4462,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R u121 Z1276 121),(R Z5296 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2075,(R Z5846 u112 112),Z2075,Z2075⟩,⟨Z3341,(R Z7589 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),(R Z4659 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1440 84),Z5442,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2423,Z6824,Z2423,Z2423⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z796,Z4739,Z796,Z796⟩,⟨(R u126 Z1542 126),Z5482,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2538 121),Z6884,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,Z4891,Z961,Z961⟩,⟨Z1712,(R Z5659 u102 102),Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z7102,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4270 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R Z5041 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1919 u102 102),(R Z5750 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z3069 u107 107),(R Z7413 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4526 u102 102) u112 112),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1358,Z5358,Z1358,Z1358⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6713,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3413,Z7698,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z4793,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1586,Z5506,Z1586,Z1586⟩,⟨Z2605,Z6904,Z2605,Z2605⟩⟩,⟨⟨(R Z296 u102 102),Z3974,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4946,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1779,(R Z5688 u112 112),Z1779,Z1779⟩,⟨(R u119 Z2866 119),Z7190,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨Z472,(R Z4326 u102 102),Z472,Z472⟩,⟨(R Z1207 u20 20),(R Z5236 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1984 7),(R Z5806 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3237 u55 55) u61 61),Z7461,(R (R Z3237 u55 55) u61 61),(R (R Z3237 u55 55) u61 61)⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4594 u107 107) u112 112),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1384,(R Z5385 u107 107),Z1384,Z1384⟩,⟨(R u46 Z2297 46),Z6749,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3447,(R Z7751 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),Z4841,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1640,(R Z5605 u102 102),Z1640,Z1640⟩,⟨Z2659,Z6952,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z326 71),Z4038,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,Z4985,Z1079,Z1079⟩,⟨Z1819,Z5707,Z1819,Z1819⟩,⟨(R u119 Z2914 119),Z7224,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z499,(R Z4426 u102 102),Z499,Z499⟩,⟨(R u84 Z1227 84),(R Z5277 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2035,Z5831,Z2035,Z2035⟩,⟨Z3317,Z7517,Z3317,Z3317⟩⟩,⟨⟨Z692,Z4638,Z692,Z692⟩,⟨Z1427,Z5405,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6788,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3506⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3829,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z917,(R (R Z4869 u107 107) u112 112),Z917,Z917⟩,⟨Z1659,(R Z5635 u112 112),Z1659,Z1659⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7038,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4190,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1119,(R Z5007 u102 102),Z1119,Z1119⟩,⟨(R u108 Z1853 108),(R (R Z5732 u102 102) u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3018,Z7278,Z3018,Z3018⟩⟩,⟨⟨Z548,(R Z4472 u102 102),Z548,Z548⟩,⟨Z1288,Z5315,Z1288,Z1288⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5850 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3355,(R Z7594 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z728,(R Z4666 u112 112),Z728,Z728⟩,⟨(R u93 Z1481 93),Z5449,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),(R Z6840 u28 28),(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37957 ok37957)
