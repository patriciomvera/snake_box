import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s32459 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490125) (lf 7305577262904345001996) (lf 155653)) (node (lf 2885984291) (lf 981894675969933319) (lf 7305793449980110340134) (lf 2885984291)) (node (lf 13624713411) (lf 1026906483659030556) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 109956934828104) (lf 15504023779) (lf 15504023779))) (node (node (lf 1138699) (lf 3383707) (lf 8781559983183671934988) (lf 1138699)) (node (lf 11611234467) (lf 1144037459983581280) (lf 7969930297422576746566) (lf 11611234467)) (node (lf 972888033719779464) (lf 136347495612456) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1949904) (lf 1026940568519524438) (lf 1949904) (lf 1949904))) (node (node (lf 1543675923) (lf 864776894657298443) (lf 7969849205141493235732) (lf 1543675923)) (node (lf 12953460881) (lf 12482936890) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 8486340043499488362550) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 1103492969715548186) (lf 2007261) (lf 2007261))) (node (node (lf 10478164980977407000588) (lf 837769595577647158) (lf 114359544709146) (lf 10478164980977407000588)) (node (lf 12953559213) (lf 864776894657396764) (lf 12953559213) (lf 12953559213)) (node (lf 6241869853) (lf 1008908577555513402) (lf 6241869853) (lf 6241869853)) (node (lf 3244321) (lf 6051198663690790535176) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3473755) (lf 7305604284502109274124) (lf 1204363)) (node (lf 2751766563) (lf 136347495530507) (lf 108863060230186) (lf 2751766563)) (node (lf 55530505150469) (lf 864785690750451752) (lf 55530505150469) (lf 55530505150469)) (node (lf 1603340847750348836) (lf 9150593976835685220424) (lf 1603340847750348836) (lf 1603340847750348836))) (node (node (lf 95118293049477) (lf 11543830572) (lf 7231817312605183361044) (lf 95118293049477)) (node (lf 11068532859376786243596) (lf 10469670940) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928820162573) (lf 837764093791649836) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023669) (lf 9150612001129799385178) (lf 2023669) (lf 2023669))) (node (node (lf 1946329107) (lf 1026906483658555403) (lf 122055723565076) (lf 1946329107)) (node (lf 3422855189) (lf 136352327729216) (lf 3422855189) (lf 3422855189)) (node (lf 52232641372183) (lf 981884780365316150) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243140798) (lf 11006861348) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8117414155484147122316) (lf 1026920777309929483) (lf 107762877497376) (lf 8117414155484147122316)) (node (lf 96114251522628260181950494) (lf 7084369465202851627036) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701911) (lf 9371954898024021098554) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326251) (lf 5903651732698609958920) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 6493992581253686394892) (lf 9463472261)) (node (lf 125355869642884) (lf 136348770959444) (lf 891817192172601406) (lf 125355869642884)) (node (lf 98531217821735768159698950) (lf 102260219002920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108012517094375590) (lf 1008926169741606988) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302667) (lf 1106004) (lf 6125057704176870785044) (lf 1302667)) (node (lf 3288719399) (lf 15033172008) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 981879282807177260) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 101164197568520) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615985488019) (lf 119855827861544) (lf 7305766419586253045782) (lf 100615985488019)) (node (lf 135802102669479) (lf 15435874380) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 1116992771199778870) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293449) (lf 118759604838488) (lf 3293449) (lf 3293449))) (node (node (lf 14966595743) (lf 102260353220619) (lf 7305703376888051138596) (lf 14966595743)) (node (lf 7084410014100092207262) (lf 8486340029205837201436) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843297) (lf 1008911876090331200) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 93467615510536) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3408249) (lf 8781415867995595816972) (lf 1237127)) (node (lf 1035927981531652230) (lf 1008926169741606923) (lf 13960151120) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 981894675969933352) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291535) (lf 136347495612500) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473609) (lf 15435874315) (lf 7305658332095684329492) (lf 3288473609)) (node (lf 12819226791) (lf 139649520484396) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 8265123224305089069100) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161176) (lf 738671711003901972) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120409073901723) (lf 94563637493767) (lf 7674566195271317061658) (lf 120409073901723)) (node (lf 11585104751532957909018) (lf 123159932829786) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510733439179) (lf 864793388808405050) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162391) (lf 972886379418288198) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884652048) (lf 105562176585792) (lf 108862657576996) (lf 10625756950164884652048)) (node (lf 106115691323553) (lf 85767544733724) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025179345) (lf 8412697187890150195264) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440961) (lf 8191246156226359771144) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 81373255860236) (lf 286739)) (node (lf 6644097059) (lf 1117002666804314123) (lf 7674737338654227218470) (lf 6644097059)) (node (lf 14161600707) (lf 8412697168098940895260) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 1144024264971288648) (lf 1892579) (lf 1892579))) (node (node (lf 614411) (lf 3539327) (lf 8781650055176219508748) (lf 614411)) (node (lf 6862972516324592599178) (lf 1144039658134208523) (lf 122059079008326) (lf 6862972516324592599178)) (node (lf 12175202411205714526218) (lf 1026943867054456872) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1704112) (lf 1026943867054456918) (lf 1704112) (lf 1704112))) (node (node (lf 1812127763) (lf 85771235721244) (lf 7969876226739257507860) (lf 1812127763)) (node (lf 483379) (lf 125356808634426) (lf 483379) (lf 483379)) (node (lf 46734814781461) (lf 864791189650931766) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 101165808181280) (lf 2089087) (lf 2089087))) (node (node (lf 86322065875085) (lf 100064618446902) (lf 7305649331493499338784) (lf 86322065875085)) (node (lf 1564735) (lf 1008892084880736284) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1144016568389894202) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 7010429355525432049672) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3375457) (lf 8191048000041778364428) (lf 1597587)) (node (lf 2751766533) (lf 9060401236) (lf 972878686393663536) (lf 2751766533)) (node (lf 125357748953282) (lf 1008900880973791272) (lf 125357748953282) (lf 125357748953282)) (node (lf 134155788124324) (lf 5772050508) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 774704907479523466) (lf 12214255627) (lf 7969687075554907602964) (lf 774704907479523466)) (node (lf 103915460059301) (lf 125354795368476) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114897932) (lf 9371783753541599313964) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023651) (lf 9150612004428334268512) (lf 2023651) (lf 2023651))) (node (node (lf 10182981046450943836164) (lf 1116978477548142603) (lf 6125057705276382412822) (lf 10182981046450943836164)) (node (lf 20669825044) (lf 13422477384) (lf 20669825044) (lf 20669825044)) (node (lf 1777753) (lf 1116992771199696950) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 936839990213214246) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 1116992771199516683) (lf 8191327234213792120864) (lf 2214846487)) (node (lf 140200686117051) (lf 8043600157037493141532) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862875) (lf 9150620990736868098106) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457325) (lf 7674566185375712411656) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3260783) (lf 90169349013516) (lf 10000375941)) (node (lf 30239724216359) (lf 119852807929867) (lf 12752191550) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 1026922976333217832) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040878251) (lf 1026943867054456908) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433735) (lf 704523) (lf 7010501419716539875348) (lf 1433735)) (node (lf 4228243499) (lf 17046683688) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1116987273641558060) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 16442785800) (lf 8523800631) (lf 8523800631))) (node (node (lf 819742003734659206) (lf 125351036780555) (lf 114359276273686) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 14630469716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16644776136) (lf 8412724203990356328502) (lf 16644776136) (lf 16644776136)) (node (lf 3244301) (lf 1103490773108179006) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 1008908580172857402) (lf 855785095276511268) (lf 12819095703)) (node (lf 9371810785588483047582) (lf 864776895999770652) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332690018337) (lf 981890277923520576) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 891813890416492552) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40134925950981) (lf 3506553) (lf 882806691430170636) (lf 40134925950981)) (node (lf 26940786663433) (lf 1035947770123173978) (lf 15973417070) (lf 26940786663433)) (node (lf 119310502125765) (lf 123151745384488) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958119) (lf 1035947767908483156) (lf 1958119) (lf 1958119))) (node (node (lf 5436219409) (lf 16644137080) (lf 6494019607249497178132) (lf 5436219409)) (node (lf 35737416622125) (lf 12214435894) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206729) (lf 9150593961442522431532) (lf 15101206729) (lf 15101206729)) (node (lf 136905775325369) (lf 1103486372243030036) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043618172539944263818) (lf 981879282806915079) (lf 7969732114849716273178) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 125359358771296) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 8486367067296275890234) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 1103503968992739416) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454623) (lf 105562176667712) (lf 122056797306916) (lf 123708011454623)) (node (lf 106115288670369) (lf 1035913683047907356) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890961569) (lf 8486511185782886891584) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457347) (lf 114358336749576) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 8191029985643268849676) (lf 1138821)) (node (lf 12013838499) (lf 5771984907) (lf 114360350015526) (lf 12013838499)) (node (lf 1613893) (lf 9150593952646429409308) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 1035937872303800392) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1663115) (lf 9060384779) (lf 828744804740546580) (lf 1663115)) (node (lf 24741897609229) (lf 1144050654123114616) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 1144039658134208552) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 1117018059967332438) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 85771235786780) (lf 7969885233938512265236) (lf 14161191059)) (node (lf 3959840803) (lf 109964048269376) (lf 3959840803) (lf 3959840803)) (node (lf 12544200349672429731860) (lf 8412580088802280210486) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14093884496544902398014) (lf 1103475378200330276) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 103914654638229) (lf 100064886947894) (lf 8781388857392947822624) (lf 103914654638229)) (node (lf 35738356211759) (lf 774704902915325980) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853149) (lf 1116994970223034426) (lf 14832853149) (lf 14832853149)) (node (lf 3375401) (lf 7969660047360073564168) (lf 3375401) (lf 3375401)))) (node (node (node (lf 872488965) (lf 3514795) (lf 6272613637970259607564) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 119856096297044) (lf 7969876242132420296752) (lf 88255274378863047984037892)) (node (lf 125357547602052) (lf 837769590141796392) (lf 125357547602052) (lf 125357547602052)) (node (lf 61029808136231) (lf 126450682986572) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385031) (lf 12483387450) (lf 6272613642368306118676) (lf 385031)) (node (lf 97318390243469) (lf 11543085096) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 864785692227010604) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 9372063005305799114848) (lf 1859763) (lf 1859763))) (node (node (lf 10000416900) (lf 94560953106443) (lf 828753600967917590) (lf 10000416900)) (node (lf 11437512784544503578646) (lf 126457259802696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 1008906378532257846) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 1071947979034574886) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 864793387331960843) (lf 7305658340891777351716) (lf 4228112411)) (node (lf 140200686117023) (lf 9371765730346996776988) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612367) (lf 900825484228100160) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 7305649318299359805448) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 828755799320117260) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 125351037157383) (lf 13154844740) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 105558753935400) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973761194) (lf 1117018059967332428) (lf 15973761194) (lf 15973761194))) (node (node (lf 1695919) (lf 14630871130) (lf 7674584206371291693076) (lf 1695919)) (node (lf 7449600047) (lf 109962706092076) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1008900880974118956) (lf 16040845519) (lf 16040845519)) (node (lf 17114800375) (lf 1103475376589717516) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590831888008332066826) (lf 136348770959400) (lf 6051252716781923729434) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 16643981396) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 8486529194683838267446) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 1103490773510832196) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 1035930177937129530) (lf 7674701308757696561188) (lf 1318945)) (node (lf 175926223028272) (lf 9150449837458353291292) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 1144019866924777536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473723) (lf 1071957875511640072) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 8191210129628363997196) (lf 79791760605864921497911300)) (node (lf 1333091880732508168) (lf 1117012563684425818) (lf 7674737355146901635140) (lf 1333091880732508168)) (node (lf 119310502125705) (lf 5772050472) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718439) (lf 1117015860944044116) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 85770966990876) (lf 96766955749396) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 123157516910646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 9372062976718496792620) (lf 1728595) (lf 1728595)) (node (lf 136905573990584) (lf 1103469879702585366) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 18143888236565) (lf 1026915282100977708) (lf 7453250302382673575962) (lf 18143888236565)) (node (lf 855787295844221098) (lf 126459138850916) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 102260219150394) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 16443490398) (lf 3293467) (lf 3293467))) (node (node (lf 123708011454609) (lf 1008911876090232843) (lf 96768163708966) (lf 123708011454609)) (node (lf 869299194036617376) (lf 981870486714220572) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976714764448) (lf 9150620994035402981440) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260743) (lf 8781650052977196253192) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 6272586616372495335436) (lf 1138823)) (node (lf 15235080355) (lf 123151745384459) (lf 7969786166841337839658) (lf 15235080355)) (node (lf 46734412161093) (lf 9371981903129110954012) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603340847750594628) (lf 8486484168583169130568) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 81000833945388945089052676) (lf 10470121500) (lf 6125012668180596998164) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 102265050841116) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 819749695953223724) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 1144050653250650198) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 981870490002604060) (lf 7969930269934786052116) (lf 12013756563)) (node (lf 12282388627) (lf 119859653066816) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 8043681236124437119030) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310257855) (lf 1103500666968145956) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6936696433977169445004) (lf 981884783385329718) (lf 855785095008075808) (lf 6936696433977169445004)) (node (lf 69823216705591) (lf 8412490002516081475612) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 8486484160886587736122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 7305586267904576503816) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 7305631306099873546252) (lf 1409392645)) (node (lf 125355869642914) (lf 125351037141003) (lf 114361021104176) (lf 125355869642914)) (node (lf 56630687899719) (lf 1026920777309929512) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 123151745466444) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 13422911560) (lf 7305631310497920057364) (lf 1187975)) (node (lf 846773498580123788) (lf 13422362664) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989319) (lf 900814489246040108) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 16443179131) (lf 2007269) (lf 2007269))) (node (node (lf 47832447049751) (lf 5100601355) (lf 891813891356016662) (lf 47832447049751)) (node (lf 105015777091751) (lf 704588) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 1144014369366638646) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 16443113520) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 102263641767994) (lf 7969759141945038684196) (lf 6375858207)) (node (lf 140200551866543) (lf 837755298369716252) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479582) (lf 9371846814931498893376) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3391797) (lf 7305658325498614562824) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3506547) (lf 7674611223571009454092) (lf 188423)) (node (lf 127005875298467) (lf 136348502523990) (lf 13289062470) (lf 127005875298467)) (node (lf 44535120453641) (lf 1116998268757737512) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693645) (lf 119852807929940) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 15301640199) (lf 8781388850795878055956) (lf 2214731789)) (node (lf 16040468655) (lf 119858310889516) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 1144008871808499756) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783927) (lf 1103466581033435156) (lf 17114783927) (lf 17114783927))) (node (node (lf 102814874558611) (lf 837764092583575563) (lf 7010483408616565243930) (lf 102814874558611)) (node (lf 16644571321) (lf 15301640278) (lf 16644571321) (lf 16644571321)) (node (lf 104576584816600607743361050) (lf 9372062982216054931510) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 972885279906660420) (lf 3293455) (lf 3293455))) (node (node (lf 35736342732817) (lf 1144016568994218042) (lf 107763145932836) (lf 35736342732817)) (node (lf 106115691421881) (lf 8043681221830785957916) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944727638820388896) (lf 1035933474257289280) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326271) (lf 7969876220142187741192) (lf 3326271) (lf 3326271)))) (node (node (node (lf 900799099506311300) (lf 3473789) (lf 8191246158425383026700) (lf 900799099506311300)) (node (lf 10994466657705893576714) (lf 1026943867054456843) (lf 7969930296323065118788) (lf 10994466657705893576714)) (node (lf 119311039013001) (lf 126450682986536) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114718439) (lf 1117019159478976596) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 819740897712504843) (lf 936849887495585812) (lf 11879587985)) (node (lf 12953460911) (lf 139650191573046) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 837769592020877366) (lf 6107619411) (lf 6107619411)) (node (lf 1007725) (lf 16442900502) (lf 1007725) (lf 1007725))) (node (node (lf 51129505521685) (lf 1144008872412823596) (lf 999900282681540634) (lf 51129505521685)) (node (lf 855786745484361882) (lf 139653412798566) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810525) (lf 1026922976333365306) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 8190984947447971807240) (lf 3490077) (lf 3490077))) (node (node (lf 8265006124671624773776) (lf 1116998269764829248) (lf 972878685722574886) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 1116978477548601372) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 109956934762568) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 6272559594774731063308) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 7453151215494289850380) (lf 286725)) (node (lf 6644080675) (lf 981894678989979720) (lf 7674728331454972461094) (lf 6644080675)) (node (lf 14161584323) (lf 1116978477548617756) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 1008916274136907848) (lf 1876195) (lf 1876195))) (node (node (lf 106507) (lf 3408255) (lf 114358605185036) (lf 106507)) (node (lf 12550774955) (lf 1117018059967332363) (lf 114362497499206) (lf 12550774955)) (node (lf 972891882211819656) (lf 139646433148968) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1949872) (lf 1035947767908483158) (lf 1949872) (lf 1949872))) (node (node (lf 1812111379) (lf 85767007469575) (lf 7305793440084505690132) (lf 1812111379)) (node (lf 864788446912544912) (lf 12482953274) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119860928987282) (lf 9150422830154240180278) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007229) (lf 972862190162477082) (lf 2007229) (lf 2007229))) (node (node (lf 10478164982626875768844) (lf 864791193073483830) (lf 118757591285786) (lf 10478164982626875768844)) (node (lf 12953559197) (lf 85767007567900) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 1026922976333430842) (lf 6510321749) (lf 6510321749)) (node (lf 3277089) (lf 6124985639985762959368) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3490139) (lf 7453178237092054122508) (lf 1335435)) (node (lf 6778298403) (lf 136348770959436) (lf 118758665027626) (lf 6778298403)) (node (lf 55531042021381) (lf 94563100622888) (lf 55531042021381) (lf 55531042021381)) (node (lf 134155788370116) (lf 9150611991234194735176) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 6346382602072256233604) (lf 11543085067) (lf 7305604288900155785236) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 10469687324) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 837764094328520748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007267) (lf 9371972930014716657754) (lf 2007267) (lf 2007267))) (node (node (lf 5704425491) (lf 1026906486276390940) (lf 5903651740395191353366) (lf 5704425491)) (node (lf 20669939748) (lf 139650862661696) (lf 20669939748) (lf 20669939748)) (node (lf 65426780905495) (lf 1008906378532192310) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203706269886) (lf 855775196920397862) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 8117414157133615890572) (lf 1026920779927552054) (lf 7969885240535582031904) (lf 8117414157133615890572)) (node (lf 106115691405495) (lf 819740899189112860) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701903) (lf 8486529196882861523002) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375405) (lf 7453178234893030866952) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 828752500785184780) (lf 10000343173)) (node (lf 1368103) (lf 139646433132555) (lf 936853188446388286) (lf 1368103)) (node (lf 127007486189767) (lf 102260353220648) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 1026940568519524428) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433739) (lf 688139) (lf 6272631656766815633428) (lf 1433739)) (node (lf 4228259887) (lf 15301640232) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1008900880974053420) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 1103489669972656136) (lf 8121147447) (lf 8121147447))) (node (node (lf 86871553228934) (lf 119852807553035) (lf 107762206408726) (lf 86871553228934)) (node (lf 135802102669463) (lf 16643981388) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007624) (lf 1144014369366655030) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326217) (lf 122058139721822) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 102263910219834) (lf 7453277329477995986980) (lf 10671579287)) (node (lf 9371810785588751548590) (lf 9371783744745506291740) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 53332690051161) (lf 1026926274868248640) (lf 53332690051161) (lf 53332690051161)) (node (lf 3359031) (lf 828759097586614280) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3424633) (lf 7305703363693911605260) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1008926172627337306) (lf 999917876880851032) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 1026930672914726952) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291503) (lf 139646433149012) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957257) (lf 16643981319) (lf 7674593213570546450452) (lf 5435957257)) (node (lf 16040452263) (lf 102266795671606) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 8412697176895033917484) (lf 123709085573321) (lf 123709085573321)) (node (lf 25233924214) (lf 1103475377126588436) (lf 25233924214) (lf 25233924214))) (node (node (lf 120409073868947) (lf 94567060373548) (lf 7969714100451206758426) (lf 120409073868947)) (node (lf 11585104751532957843482) (lf 125358956118106) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733439131) (lf 8043645209526441345082) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227927) (lf 16443293766) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516225552) (lf 105558217064459) (lf 114360215797796) (lf 10625756967207516225552)) (node (lf 106115557171377) (lf 981870486714155036) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025179297) (lf 8486484164185122619456) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506497) (lf 108860778528776) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 5682272791614206427148) (lf 548883)) (node (lf 3422904355) (lf 9060384844) (lf 7969885243834116915238) (lf 3422904355)) (node (lf 15235342531) (lf 9150566931048665137180) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 981894675970048072) (lf 1859779) (lf 1859779))) (node (node (lf 1155211) (lf 1105931) (lf 5682272796012252938260) (lf 1155211)) (node (lf 1417261) (lf 1117019160485757030) (lf 118761215164496) (lf 1417261)) (node (lf 12175256455500754599946) (lf 1117015860944044072) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007735) (lf 1035951066443415638) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 85767544340487) (lf 8191237155624174780436) (lf 10134659219)) (node (lf 417827) (lf 126456320278586) (lf 417827) (lf 417827)) (node (lf 48933972254741) (lf 864791189785149494) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438225983) (lf 1103500666699710496) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572230805) (lf 100060658843659) (lf 7969732118148251156512) (lf 121506572230805)) (node (lf 35738356244535) (lf 1026906483658653724) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820701) (lf 981886979388653626) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 7231790284410349322248) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3408225) (lf 8781343810401557757964) (lf 1597603)) (node (lf 6778331173) (lf 5772050443) (lf 12349472816) (lf 6778331173)) (node (lf 109964384813188) (lf 1026915279751708712) (lf 109964384813188) (lf 109964384813188)) (node (lf 1892455) (lf 119852807913548) (lf 1892455) (lf 1892455))) (node (node (lf 774704907278172292) (lf 12214951990) (lf 84672327663636) (lf 774704907278172292)) (node (lf 95119232770189) (lf 126454307012636) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 7379562415175108132908) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 9371972933313251541088) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 1116978478823964700) (lf 7969732112650693017622) (lf 85771907383428)) (node (lf 1499191) (lf 119860189937736) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1144014369366573110) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 972868787232243750) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 1116992772475125814) (lf 118757993938976) (lf 4228128799)) (node (lf 106115691372703) (lf 8264961085922410414108) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195679) (lf 9371981919621785370682) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506477) (lf 7969714090555602108424) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 7453232280287582666764) (lf 11074117765)) (node (lf 56628540153895) (lf 119856096297046) (lf 1071961177267748926) (lf 56628540153895)) (node (lf 1035941177416278150) (lf 1116994970222805032) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040681643) (lf 1117015860944044108) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695879) (lf 1138774) (lf 7231862348601457147924) (lf 1695879)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1144008871808434220) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 9127813128) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 125353654517800) (lf 8191327228716233981974) (lf 1269787)) (node (lf 9076653868811560468630) (lf 15033172052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354476007624) (lf 8486511180285328752694) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260685) (lf 1103500668712976446) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 1008908580441292858) (lf 882806693040783396) (lf 14966579351)) (node (lf 9371806279240076607646) (lf 8043645193033766928412) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332689952801) (lf 1008911876090396736) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 936849886690279432) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 12349177868) (lf 40134926016521)) (node (lf 26940786647049) (lf 1117012562409111559) (lf 108864402407486) (lf 26940786647049)) (node (lf 110514274869385) (lf 125351037075496) (lf 110514274869385) (lf 110514274869385)) (node (lf 2089199) (lf 1117012562409111636) (lf 2089199) (lf 2089199))) (node (node (lf 9731940489) (lf 17046757502) (lf 7010555462912068419604) (lf 9731940489)) (node (lf 35737416605737) (lf 12214501430) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027399313) (lf 8486529189186280128556) (lf 14027399313) (lf 14027399313)) (node (lf 136905708437720) (lf 1103500665894404116) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8043618171440365453450) (lf 981879282806915083) (lf 6272640667264605274138) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 126458870415456) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 9150449853951027707962) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 999917872787210328) (lf 3195163) (lf 3195163))) (node (node (lf 106113677893777) (lf 105558888153099) (lf 8781650068370359042084) (lf 106113677893777)) (node (lf 869299194305118384) (lf 1116978477548535836) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709890896033) (lf 9371954901322555981888) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162439) (lf 8191327221019652587528) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 82472767504396) (lf 1204357)) (node (lf 15235063971) (lf 119855827861580) (lf 8191327237512327004198) (lf 15235063971)) (node (lf 46734412128323) (lf 9371954881531346681884) (lf 46734412128323) (lf 46734412128323)) (node (lf 59930162520101) (lf 1117002666804428872) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1155085) (lf 9060401163) (lf 7969669061156398088212) (lf 1155085)) (node (lf 59926403964965) (lf 10469310492) (lf 59926403964965) (lf 59926403964965)) (node (lf 981897982089117834) (lf 1144050653250650152) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 1144039658134208598) (lf 1007715) (lf 1007715))) (node (node (lf 10403111059) (lf 85770967367708) (lf 8191246162823429537812) (lf 10403111059)) (node (lf 3959840787) (lf 12885524544) (lf 3959840787) (lf 3959840787)) (node (lf 12544200348022960848916) (lf 8486367065097252634678) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14093884496544365527102) (lf 134702523777060) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 121506840682645) (lf 100064618528822) (lf 828753601639006240) (lf 121506840682645)) (node (lf 35738356211743) (lf 774704903452196892) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101304989) (lf 1144016568389910586) (lf 15101304989) (lf 15101304989)) (node (lf 3408169) (lf 81372987424776) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 828750301761896460) (lf 1409359877)) (node (lf 125905692565667) (lf 123154362794068) (lf 107763951239216) (lf 125905692565667)) (node (lf 125357748953220) (lf 864791188308672552) (lf 125357748953220) (lf 125357748953220)) (node (lf 13208400242012121219142) (lf 136347495596108) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647199) (lf 12886007872) (lf 828750302298767380) (lf 647199)) (node (lf 103915460010125) (lf 12214255656) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 8043645201829859950636) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 9371981942711529554020) (lf 1728691) (lf 1728691))) (node (node (lf 85771907383428) (lf 94567328481320) (lf 7305658333195195957270) (lf 85771907383428)) (node (lf 11437512780695877238806) (lf 136352864600136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 1026920777310175286) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 972870986255499306) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 900822184887795723) (lf 7969741127546529169444) (lf 6375596059)) (node (lf 105015911309487) (lf 7084387479601361141788) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202699612319) (lf 900825484362317888) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244337) (lf 90169080578056) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3359091) (lf 7010528436916257636364) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 125353386082390) (lf 936857586492899398) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 981890277923356712) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973564586) (lf 1144039658134208588) (lf 15973564586) (lf 15973564586))) (node (node (lf 7600842271574581133446) (lf 15033491552) (lf 7969732111551181389844) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 11543347244) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1026915279752036396) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 855760903269236748) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897410068490) (lf 139647037456424) (lf 6125039693076896153626) (lf 85232590957989897410068490)) (node (lf 136352328261814) (lf 17046683732) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 9150611981338590085174) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 891820486613844036) (lf 3211535) (lf 3211535))) (node (node (lf 35736342749213) (lf 1116994971229945914) (lf 7969849213937586257956) (lf 35736342749213)) (node (lf 175926223028256) (lf 9371810766343270563868) (lf 175926223028256) (lf 175926223028256)) (node (lf 106389051217826615441096736) (lf 981890277923536960) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3506491) (lf 104462731952136) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205152083120300038) (lf 3391869) (lf 104463000387596) (lf 9740205152083120300038)) (node (lf 1333091880732491784) (lf 1144034160575987723) (lf 7969885260326791331908) (lf 1333091880732491784)) (node (lf 119311039013061) (lf 119852807913512) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911055) (lf 1144037459110920276) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 774704906874748956) (lf 855785094202769428) (lf 10805715081)) (node (lf 11215908654132681310224) (lf 125356540198966) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5839167571) (lf 7379535399074901999670) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 1103486372377247766) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236557) (lf 1026915279751708683) (lf 8781415875692177211418) (lf 18143888236557)) (node (lf 855787295844221082) (lf 136354743648356) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 102260353368122) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375389) (lf 5460866824533992112136) (lf 3375389) (lf 3375389))) (node (node (lf 864779649745649808) (lf 1026926274868150279) (lf 855785095410728998) (lf 864779649745649808)) (node (lf 869298094524989600) (lf 1008892084881096732) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1013431976714698912) (lf 9371981922920320254016) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293511) (lf 130851011411976) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 828747003226963980) (lf 1204359)) (node (lf 12013887651) (lf 123154631229516) (lf 96768432144426) (lf 12013887651)) (node (lf 55530505183301) (lf 9372062967922403770396) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603340847750594596) (lf 9150566955237920948296) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 81000834017446539126980612) (lf 1105960) (lf 6272586620770541846548) (lf 81000834017446539126980612)) (node (lf 11068532859376786292772) (lf 105563585773596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 8043600165833586163756) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 8412724223781565628506) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 1008892084880637963) (lf 114359142055956) (lf 14161240211)) (node (lf 12550824099) (lf 123158187999296) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 9371846809433940754486) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773386943) (lf 972867687720615972) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117288054694580748428) (lf 981884780365135883) (lf 891813892027105312) (lf 8117288054694580748428)) (node (lf 69823216705567) (lf 9150359765465805717532) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034767) (lf 9150566947541339553850) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244331) (lf 7969669054559328321544) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 7674566187574735667212) (lf 4630618117)) (node (lf 1026915284114751620) (lf 125353654517844) (lf 118759067680816) (lf 1026915284114751620)) (node (lf 56630687883331) (lf 1144014369366392872) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846534) (lf 125351037157452) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302673) (lf 1105996) (lf 7674566191972782178324) (lf 1302673)) (node (lf 846771849111306380) (lf 622632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 8043681230626878980140) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 134704670924888) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 9060384808) (lf 972878684648833046) (lf 10256632915856606773254)) (node (lf 105015777091735) (lf 14630469708) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 981884780365398070) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 11812167728) (lf 3178761) (lf 3178761))) (node (node (lf 10805829787) (lf 102260219002891) (lf 93469494558756) (lf 10805829787)) (node (lf 140200551866527) (lf 8043618171436002656284) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918371161129118) (lf 105558754033728) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424565) (lf 7674593206973476683784) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3539315) (lf 7969759128750899150860) (lf 319495)) (node (lf 819750800901554310) (lf 136347495612427) (lf 13557497930) (lf 819750800901554310)) (node (lf 48933166964745) (lf 1144019866924613672) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 123151745466452) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 15301927012) (lf 6494001592850987663380) (lf 3288473613)) (node (lf 11745452199) (lf 125355869110316) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395921) (lf 981879282807259180) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781943) (lf 1103469879568367636) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407060603027) (lf 837764098019508268) (lf 7231844337501482516506) (lf 120407060603027)) (node (lf 1531963) (lf 15435874390) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 7379562422871689527354) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195157) (lf 16443277380) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293661) (lf 1144016568389681163) (lf 7674737337554715590692) (lf 53330676293661)) (node (lf 106115691421873) (lf 8412616103305648078876) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212121) (lf 1116998268757917760) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 107761266884616) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109960357789828) (lf 3506557) (lf 108861046964236) (lf 109960357789828)) (node (lf 10994520702000933650442) (lf 1026943869671735392) (lf 114362363281476) (lf 10994520702000933650442)) (node (lf 972891882211819716) (lf 136347495596072) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114718415) (lf 1144040757645852756) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027071633) (lf 819740903416971292) (lf 972878684514615316) (lf 14027071633)) (node (lf 106114751766673) (lf 105565599039546) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 8043618185729653817398) (lf 5839151171) (lf 5839151171)) (node (lf 1007709) (lf 1103472078994309146) (lf 1007709) (lf 1007709))) (node (node (lf 51129505521677) (lf 1144008871808172043) (lf 104463939911706) (lf 51129505521677)) (node (lf 12953559227) (lf 139654620758136) (lf 12953559227) (lf 12953559227)) (node (lf 6510321755) (lf 1144016568389828666) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 76974940848136) (lf 3522845) (lf 3522845))) (node (node (lf 1008911880453079184) (lf 1116998268757737483) (lf 999900283486847014) (lf 1008911880453079184)) (node (lf 6644359235) (lf 1144000075715477532) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 1008916274136842312) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 828743704692031500) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 7674512144379207122956) (lf 548869)) (node (lf 2886000675) (lf 981894675969933323) (lf 7969876236634862157862) (lf 2886000675)) (node (lf 15235326147) (lf 1144000075715493916) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1026930672914825288) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 3441023) (lf 118756651761676) (lf 221195)) (node (lf 12550791339) (lf 1117018061242564708) (lf 8191327255104513048646) (lf 12550791339)) (node (lf 972891882211803272) (lf 1026940568519524392) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15973613744) (lf 1117012562409111638) (lf 15973613744) (lf 15973613744))) (node (node (lf 3422724115) (lf 85770967285788) (lf 7453367392674450538516) (lf 3422724115)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 9371783759039157452854) (lf 48933972369429) (lf 48933972369429)) (node (lf 1810621) (lf 16442933274) (lf 1810621) (lf 1810621))) (node (node (lf 88521223397517) (lf 864791188308672523) (lf 7010501426313609642016) (lf 88521223397517)) (node (lf 12684992669) (lf 85767544438812) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 1035930175722389562) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 6493920521460625080328) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3539291) (lf 7674539165976971395084) (lf 1597579)) (node (lf 3020234789) (lf 139646433067019) (lf 122057199960106) (lf 3020234789)) (node (lf 125907571876035) (lf 94563637493800) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788370084) (lf 9371972920119112007752) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 702640716170477700) (lf 11543863340) (lf 7453178241490100633620) (lf 702640716170477700)) (node (lf 103915728511147) (lf 119857237147676) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947084) (lf 8043618180232095678508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007251) (lf 9372063002007264231514) (lf 2007251) (lf 2007251))) (node (node (lf 5704491029) (lf 1035913685262712860) (lf 7305604289999667413014) (lf 5704491029)) (node (lf 20669939732) (lf 13422395464) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038939215151174) (lf 1026920777310109750) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 1103490771497566246) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 1035927978913873974) (lf 108862389141536) (lf 1302559)) (node (lf 106115691405487) (lf 819740899725983772) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451415) (lf 9150611983537613340730) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391789) (lf 84671522357256) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 7453223273088327909388) (lf 11074084997)) (node (lf 30239321546787) (lf 139647305891924) (lf 972881985465417790) (lf 30239321546787)) (node (lf 927851487757353094) (lf 981886979388424232) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 1117012562409111628) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 1138772) (lf 6493992585651732906004) (lf 1695883)) (node (lf 7449485359) (lf 15435874344) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1026915279751970860) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 1103490769484300296) (lf 8523800679) (lf 8523800679))) (node (node (lf 100065692762246) (lf 123154362794024) (lf 8191246163922941165590) (lf 100065692762246)) (node (lf 7010591510958326464662) (lf 17046683724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034163400) (lf 8412697182392592056374) (lf 15034163400) (lf 15034163400)) (node (lf 3178765) (lf 2007224) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 981886979388424203) (lf 7969786163542802956324) (lf 12819095707)) (node (lf 9371810785588751548574) (lf 7379562406379015110684) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 53332690051105) (lf 1144019866924712000) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408183) (lf 96766150443016) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3449251) (lf 7969786150348663422988) (lf 1630343)) (node (lf 26940786663461) (lf 1026940568519524363) (lf 14497022040) (lf 26940786663461)) (node (lf 12101460473106039095364) (lf 5637767208) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1648378493358686254) (lf 1008926169741606996) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288604689) (lf 16644104312) (lf 7969741118750436147220) (lf 3288604689)) (node (lf 16040583343) (lf 105565330604086) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 9150566939844758159404) (lf 14027448521) (lf 14027448521)) (node (lf 206716307161176) (lf 134702523645972) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6862900449933387776138) (lf 94563637493771) (lf 6493992588950267789338) (lf 6862900449933387776138)) (node (lf 11585104749883086422042) (lf 136354072559706) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733373595) (lf 8265006138411358617658) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 972888578441543754) (lf 3277079) (lf 3277079))) (node (node (lf 106113677910173) (lf 105562176651328) (lf 8781587017975575740452) (lf 106113677910173)) (node (lf 106115557171361) (lf 1008892084881031196) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025113761) (lf 9150566950839874437184) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 7969930263337716285448) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 6272568601973985820684) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 5637767179) (lf 108862791794726) (lf 11208532131)) (node (lf 14161633475) (lf 9371927859933582409756) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 1008916274136924232) (lf 1859747) (lf 1859747))) (node (node (lf 1269899) (lf 85770966892555) (lf 5903633724897170210836) (lf 1269899)) (node (lf 26941055131685) (lf 1144050653854679160) (lf 122060286967896) (lf 26941055131685)) (node (lf 13893198019) (lf 1144037459110920232) (lf 13893198019) (lf 13893198019)) (node (lf 974947) (lf 1117015860944044118) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 85770967351324) (lf 107762072190996) (lf 10403094675)) (node (lf 417811) (lf 136351925076026) (lf 417811) (lf 417811)) (node (lf 51132995510293) (lf 8043645207327418089526) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093884496544902529118) (lf 1103503965234642976) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 103914386186381) (lf 100064618512438) (lf 8191093047033168429088) (lf 103914386186381)) (node (lf 35738356244527) (lf 1116978477548240924) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241755165) (lf 1008908577555529786) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 7305577260705321746440) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 6051252709085342334988) (lf 7158066364012550996100)) (node (lf 6778363941) (lf 119855827861588) (lf 104465416306736) (lf 6778363941)) (node (lf 1026930679425286276) (lf 1116987273641295912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808365607) (lf 123151745450060) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 139275) (lf 12483354682) (lf 6051252713483388846100) (lf 139275)) (node (lf 103915460059277) (lf 136349911810076) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 864785691555921964) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 9150621011627589025888) (lf 2023603) (lf 2023603))) (node (node (lf 85771907383428) (lf 1144000076319801372) (lf 8191093041535610290198) (lf 85771907383428)) (node (lf 34638307581975) (lf 123158724870216) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 100061330178102) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 16443031590) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 1144014369366392843) (lf 130852622024736) (lf 6375612447)) (node (lf 140200686117047) (lf 8412535038512355262492) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862863) (lf 9372062984415078187066) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522861) (lf 87970057289736) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 8191102043237306908684) (lf 13221601413)) (node (lf 56628540137507) (lf 123154362794070) (lf 936856486981271620) (lf 56628540137507)) (node (lf 1035941177349128326) (lf 1144016568389681192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15235375275) (lf 1144037459110920268) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433759) (lf 14630838362) (lf 7305649324896429572116) (lf 1433759)) (node (lf 4228243495) (lf 102266124582956) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 94563772039212) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 1103466580496564236) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 136348502523944) (lf 118757322850326) (lf 50031738724379)) (node (lf 136902151184567) (lf 15301640276) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007624) (lf 9150593966940080570422) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293453) (lf 972881981371777086) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 1026922976333217803) (lf 936849888569327652) (lf 14966841503)) (node (lf 1581121) (lf 8412580074508629049372) (lf 1581121) (lf 1581121)) (node (lf 53332555800609) (lf 1026926274868314176) (lf 53332555800609) (lf 53332555800609)) (node (lf 3391803) (lf 972878683709308936) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 7231979437793722482700) (lf 9740061023700435124228)) (node (lf 1333091880732508196) (lf 1117012563415990362) (lf 114361960628286) (lf 1333091880732508196)) (node (lf 119311039013063) (lf 136347495530536) (lf 119311039013063) (lf 119311039013063)) (node (lf 1958095) (lf 1144034160575987796) (lf 1958095) (lf 1958095))) (node (node (lf 10805715085) (lf 17046683659) (lf 7305703368091958116372) (lf 10805715085)) (node (lf 35737416605713) (lf 12214517814) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206673) (lf 9150611975841031946284) (lf 15101206673) (lf 15101206673)) (node (lf 136905708437688) (lf 972858891627593748) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8043618172539877081226) (lf 1008900880973791243) (lf 7453232287984164061210) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 136354475212896) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 8043681238323460374586) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 16443441240) (lf 3244315) (lf 3244315))) (node (node (lf 123705863938193) (lf 981890277923356683) (lf 828759099599880230) (lf 123705863938193)) (node (lf 869299194305118368) (lf 1144000075715411996) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709622460577) (lf 8486529200181396406336) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211591) (lf 118756383326216) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 8781325796003048243212) (lf 1335429)) (node (lf 11476983971) (lf 119852807847947) (lf 118758396592166) (lf 11476983971)) (node (lf 55530505150531) (lf 9150611967044938924060) (lf 55530505150531) (lf 55530505150531)) (node (lf 55531981545509) (lf 1144024264971305032) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 42334217805837) (lf 10470088732) (lf 8191029990041315360788) (lf 42334217805837)) (node (lf 26941055082509) (lf 94568469331996) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 819749695282135084) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007699) (lf 1117019159478976598) (lf 1007699) (lf 1007699))) (node (node (lf 12013723795) (lf 85767678558219) (lf 108861583835156) (lf 12013723795)) (node (lf 12550856883) (lf 12885590080) (lf 12550856883) (lf 12550856883)) (node (lf 12544200349672429617172) (lf 9150449851752004452406) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140204310388959) (lf 1103486373316771876) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506840682637) (lf 100061329932299) (lf 91270202834976) (lf 121506840682637)) (node (lf 69823350956087) (lf 774704903586414620) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160135155868) (lf 8265123232001670463546) (lf 123160135155868) (lf 123160135155868)) (node (lf 3457321) (lf 6051207670890045292552) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 7010483400919983849484) (lf 2483101701)) (node (lf 125905692565637) (lf 123154631229524) (lf 7969885249331675054128) (lf 125905692565637)) (node (lf 1630279) (lf 100060658843688) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 139646433132620) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81605370723245044590002182) (lf 12885426187) (lf 7010483405318030360596) (lf 81605370723245044590002182)) (node (lf 846773498580123812) (lf 12482723880) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5302214727) (lf 8412580083304722071596) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 9372063008604333998182) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10470203524) (lf 105562176487464) (lf 96767089967126) (lf 10470203524)) (node (lf 105015777091763) (lf 139651399532616) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882121) (lf 1035927976699134006) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 16443064362) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 102259682131979) (lf 8191102056431446442020) (lf 4228112407)) (node (lf 105015911309471) (lf 837755297698627612) (lf 105015911309471) (lf 105015911309471)) (node (lf 1144037465621479630) (lf 8043681241621995257920) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309873) (lf 828753600028393480) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3391859) (lf 7305676342096147333132) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 125351037157387) (lf 972886383511928902) (lf 88859811120685952419553286)) (node (lf 40136939708425) (lf 1008911876090232872) (lf 40136939708425) (lf 40136939708425)) (node (lf 15168258218) (lf 1144040757645852748) (lf 15168258218) (lf 15168258218))) (node (node (lf 1187857) (lf 15033171979) (lf 8191093040436098662420) (lf 1187857)) (node (lf 11879702695) (lf 11543412780) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412365) (lf 1035922479140995116) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130743) (lf 1103490769752735756) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815008792731) (lf 139646432772107) (lf 6272613645666841002010) (lf 102815008792731)) (node (lf 16644513974) (lf 14630469718) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357961242) (lf 9371972910223507357750) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 1103496271069052996) (lf 3244303) (lf 3244303))) (node (node (lf 53328528793629) (lf 1116994970222805003) (lf 8191210142822503530532) (lf 53328528793629)) (node (lf 1441187619047604256) (lf 900805693018800156) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944728738600517664) (lf 1008911876090413120) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522875) (lf 7305793433487435923464) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79174032212100) (lf 3416479) (lf 107761535320076) (lf 79174032212100)) (node (lf 1400875) (lf 1144034161448697946) (lf 108864805060676) (lf 1400875)) (node (lf 114912455598217) (lf 123151745450024) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718415) (lf 1117018059967332436) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456905) (lf 774704900767711243) (lf 882806691967041556) (lf 11879456905)) (node (lf 106114751783085) (lf 126456051843126) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 837769591349788726) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 1103489670912180246) (lf 1007707) (lf 1007707))) (node (node (lf 15944730714125) (lf 1116987273641295883) (lf 7453277323980437848090) (lf 15944730714125)) (node (lf 855787295844155546) (lf 139653278580836) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 981886979388571706) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391773) (lf 5682227753418909384712) (lf 3391773) (lf 3391773))) (node (node (lf 1008894837821505680) (lf 1026926274868150283) (lf 891813892429758502) (lf 1008894837821505680)) (node (lf 4765294659) (lf 1026906483659014172) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 9372062987713613070400) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3342663) (lf 5534689831825006821388) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 7010456379322219577356) (lf 1335431)) (node (lf 15235113123) (lf 125351037075467) (lf 12349423658) (lf 15235113123)) (node (lf 55531042054213) (lf 819749693805658152) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 9371927884122838220872) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017453136398098442) (lf 327691) (lf 828747003763834900) (lf 81000834017453136398098442)) (node (lf 11068532859376786292748) (lf 109961632350236) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928820162629) (lf 8412535047308448284716) (lf 59928820162629) (lf 59928820162629)) (node (lf 679987) (lf 9150593986731289870426) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 1008892087766876188) (lf 8191327227616722354196) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 125357211287616) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 100061195894838) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204243271902) (lf 1103503965503078436) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8117414157133615939732) (lf 981884783653765174) (lf 972878685319921696) (lf 8117414157133615939732)) (node (lf 96111964126363120197550110) (lf 9371720694350722990108) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701915) (lf 8412724206189379584058) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 8191029983444245594120) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 7969714092754625363980) (lf 2483200005)) (node (lf 125355399856260) (lf 126452897726548) (lf 122057602613296) (lf 125355399856260)) (node (lf 98530627489893313900199942) (lf 864793387331960872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 136347495612492) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433745) (lf 622603) (lf 7969714097152671875092) (lf 1433745)) (node (lf 846773498580074636) (lf 688168) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 94563637755948) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 1103463281693196296) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777031044682629126) (lf 5637472267) (lf 999900282413105174) (lf 10256777031044682629126)) (node (lf 135802505339063) (lf 15033172044) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 1008906378532274230) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 134702926594110) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 102263910203450) (lf 828759099465662500) (lf 10805829783)) (node (lf 140200551833775) (lf 8264979100320919928860) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621381278) (lf 105558888251456) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3473717) (lf 7969741112153366380552) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3252619) (lf 8191120057635816423436) (lf 581639)) (node (lf 1035923583015338118) (lf 139647037456470) (lf 972891881070067792) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 109956263641128) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315497005) (lf 125351037157460) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 15301640203) (lf 7010510426915794632724) (lf 5435957261)) (node (lf 12819226795) (lf 126455380754476) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 1008900880974135340) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1144050661371723958) (lf 720657312494387220) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 120409073885339) (lf 864785690750451723) (lf 7305631313796454940698) (lf 120409073885339)) (node (lf 34638576050203) (lf 16643981398) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 864793388137316410) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 1103496271203270726) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293649) (lf 1144016569262653498) (lf 7969885242734605287460) (lf 53330676293649)) (node (lf 106115691389105) (lf 9150485866255372320796) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 1144019866924793920) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375425) (lf 7674737322161552801800) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109960827576454) (lf 3539325) (lf 8781541968785162420236) (lf 109960827576454)) (node (lf 102816082665643) (lf 1117015860944044043) (lf 118760409858116) (lf 102816082665643)) (node (lf 7969930299079227113608) (lf 139646433132584) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773452463) (lf 1144050653250650196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027202705) (lf 837755296490422283) (lf 999900282278887444) (lf 14027202705)) (node (lf 12953460909) (lf 109963645616186) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 8264979114614571089974) (lf 5839151123) (lf 5839151123)) (node (lf 893021) (lf 1103475377529241626) (lf 893021) (lf 893021))) (node (node (lf 10478164982626875818004) (lf 837769595309211702) (lf 108861986488346) (lf 10478164982626875818004)) (node (lf 12685107373) (lf 774704900767809564) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 102260353433658) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 5682263782215928414216) (lf 3178785) (lf 3178785))) (node (node (lf 1008911880453062800) (lf 1144019867529101376) (lf 12349390886) (lf 1008911880453062800)) (node (lf 97322144410151951708749891) (lf 981870486714236956) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6913024067) (lf 1117002666804346952) (lf 6913024067) (lf 6913024067)) (node (lf 3391821) (lf 7010429357724455305228) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155659) (lf 3342673) (lf 7969660049559096819724) (lf 155659)) (node (lf 3422871587) (lf 981894679258415176) (lf 107763280150566) (lf 3422871587)) (node (lf 13624729795) (lf 8265123215508996046876) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 1117002666804412488) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 3506559) (lf 122055186694156) (lf 352267)) (node (lf 12550758563) (lf 1144039658134208519) (lf 118760544075846) (lf 12550758563)) (node (lf 1663051) (lf 1117012562409111592) (lf 1663051) (lf 1663051)) (node (lf 15973613744) (lf 1144034160575987798) (lf 15973613744) (lf 15973613744))) (node (node (lf 5570207763) (lf 85767007469579) (lf 7674728321559367811092) (lf 5570207763)) (node (lf 450611) (lf 123157785346106) (lf 450611) (lf 450611)) (node (lf 51132995624981) (lf 864791189114060854) (lf 51132995624981) (lf 51132995624981)) (node (lf 16376365244) (lf 747685507328426016) (lf 16376365244) (lf 16376365244))) (node (node (lf 121506840682651) (lf 900819990092513334) (lf 7231862355198526914592) (lf 121506840682651)) (node (lf 864795044787617948) (lf 85767678656540) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510321693) (lf 1116994970223018042) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 828743704423596040) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7969687071156861091852) (lf 1335443)) (node (lf 55528357437477) (lf 139647305891916) (lf 855785096081817648) (lf 55528357437477)) (node (lf 125907571875973) (lf 981879282806915112) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 9372062992111659581512) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 774698310208405636) (lf 12214919222) (lf 7674539170375017906196) (lf 774698310208405636)) (node (lf 97318390292621) (lf 123155772080156) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 8412553061706957799468) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007219) (lf 8486529217773582450784) (lf 2007219) (lf 2007219))) (node (node (lf 5704425477) (lf 1116978478555529244) (lf 87970996813846) (lf 5704425477)) (node (lf 169328146415636) (lf 13422461000) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511432038939215151126) (lf 1035927976699068470) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 891803993939427366) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 1116992772206690358) (lf 114359947362336) (lf 2214846491)) (node (lf 106115691405471) (lf 819740899860201500) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195727) (lf 9371972912422530613306) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 7305631303900850290696) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3211631) (lf 7969732107153134878732) (lf 13221568645)) (node (lf 56627600613411) (lf 119855827861590) (lf 999903583229689918) (lf 56627600613411)) (node (lf 8486430125394151096454) (lf 1008908577555300392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878283) (lf 1144034160575987788) (lf 16040878283) (lf 16040878283))) (node (node (lf 1302663) (lf 1106006) (lf 828752501322055700) (lf 1302663)) (node (lf 3154468903) (lf 16643981352) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1035922479140929580) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 1103500665089097736) (lf 8523800663) (lf 8523800663))) (node (node (lf 100066162565254) (lf 123151745089547) (lf 108861718052886) (lf 100066162565254)) (node (lf 9076653869361651925142) (lf 704596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644833497) (lf 9150566945342316298294) (lf 16644833497) (lf 16644833497)) (node (lf 3195149) (lf 1507451) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 981886982677020730) (lf 96768029491236) (lf 14966579355)) (node (lf 9371810785588751483038) (lf 864776895462899740) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690018385) (lf 105558888316992) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 855785093397463048) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3473785) (lf 96766418878476) (lf 1122313)) (node (lf 22542605918217) (lf 1026940571136852058) (lf 14899675230) (lf 22542605918217)) (node (lf 114912455614661) (lf 119852807847976) (lf 114912455614661) (lf 114912455614661)) (node (lf 1648386740299874350) (lf 1026940568519524436) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5436088337) (lf 16643981323) (lf 91269397528596) (lf 5436088337)) (node (lf 1450033) (lf 109963377180726) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 8412724198492798189612) (lf 15101206735) (lf 15101206735)) (node (lf 25233924184) (lf 101165002874900) (lf 25233924184) (lf 25233924184))) (node (node (lf 8043492070650799079562) (lf 94567060389932) (lf 7453223280784909303834) (lf 8043492070650799079562)) (node (lf 105016045559979) (lf 139652607492186) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 8412580091001303466042) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 1103500669920936016) (lf 3293463) (lf 3293463))) (node (node (lf 123705863954589) (lf 105558753935371) (lf 118758262374436) (lf 123705863954589)) (node (lf 106115557105825) (lf 1026906483658948636) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709890961617) (lf 8412724209487914467392) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 8191291192222633558024) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 7010438364923710062604) (lf 1106053)) (node (lf 11476967587) (lf 9328820300) (lf 7969930279830390702118) (lf 11476967587)) (node (lf 15235375299) (lf 8412724189696705167388) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1026930672914841672) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 102263641554955) (lf 6051207677487115059220) (lf 1400971)) (node (lf 26941055131661) (lf 1144050653250650123) (lf 130856782774366) (lf 26941055131661)) (node (lf 14698537163) (lf 1117018059967332392) (lf 14698537163) (lf 14698537163)) (node (lf 974931) (lf 1035953265466703958) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 85767544340491) (lf 7674737328758622568468) (lf 12013707411)) (node (lf 3959873587) (lf 139650460008506) (lf 3959873587) (lf 3959873587)) (node (lf 12544200349672429731908) (lf 8265006136212335362102) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 14093884496544902529086) (lf 16442982432) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 121506572230797) (lf 100061195714571) (lf 90170691190816) (lf 121506572230797)) (node (lf 69823350956091) (lf 1144000075715117084) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305051) (lf 1026922976333447226) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 7674512142180183867400) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3490145) (lf 6125039685380314759180) (lf 1089541)) (node (lf 6778298373) (lf 119852807913483) (lf 7305793455477668479024) (lf 6778298373)) (node (lf 1026930679425286276) (lf 1144008871808172072) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 56631493189671) (lf 125351037141068) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385035) (lf 12482723851) (lf 6125039689778361270292) (lf 385035)) (node (lf 103915728511141) (lf 139648446742556) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 864785692092792876) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 9371981940512506298464) (lf 1859795) (lf 1859795))) (node (node (lf 10470203538) (lf 1144000076588236828) (lf 90170020102166) (lf 10470203538)) (node (lf 11437512784544503578662) (lf 125357748158536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 981884780365381686) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 11141079078) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 864793392096739386) (lf 828753601907441700) (lf 2080595991)) (node (lf 140200686117039) (lf 9150404801462079504412) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862815) (lf 900825483691229248) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178801) (lf 828752500516749320) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 91268860657676) (lf 11074183301)) (node (lf 56628540203047) (lf 123151745466379) (lf 972885284000301124) (lf 56628540203047)) (node (lf 1646665) (lf 105558217064488) (lf 1646665) (lf 1646665)) (node (lf 15973761226) (lf 1035953265466703948) (lf 15973761226) (lf 15973761226))) (node (node (lf 1695903) (lf 14630469643) (lf 7453223277486374420500) (lf 1695903)) (node (lf 7449468967) (lf 105564659515436) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 981879282807242796) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 747674512212148236) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 136347495235595) (lf 122055857782806) (lf 85231410240267290920763402)) (node (lf 12886417590) (lf 15435874388) (lf 12886417590) (lf 12886417590)) (node (lf 1794139) (lf 9371954895824997842998) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 16443228222) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627843104918) (lf 1026922978950807610) (lf 12349374500) (lf 8191210140627843104918)) (node (lf 35738356162593) (lf 8486367050803601473564) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 1116998268757901376) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 12349145096) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 7305766414088694906892) (lf 9740205138888510980100)) (node (lf 1333088032240467976) (lf 1117012562409111563) (lf 118760007204926) (lf 1333088032240467976)) (node (lf 114912455614601) (lf 139646433067048) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958063) (lf 1026943867054456916) (lf 1958063) (lf 1958063))) (node (node (lf 11879456909) (lf 17046790270) (lf 7969786154746709934100) (lf 11879456909)) (node (lf 35737416572945) (lf 119858981978166) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322158224) (lf 9371972904725949218860) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1121531563521802424) (lf 16442884116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1286173) (lf 1026915279751708679) (lf 7305676349792728727578) (lf 1286173)) (node (lf 105015911211163) (lf 139653010145376) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867210) (lf 9371846811632964010042) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 1071975466825269336) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454621) (lf 981890281211904064) (lf 7305703377987562766374) (lf 123708011454621)) (node (lf 869299194305052832) (lf 85767679016988) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1013431976714764496) (lf 9371972915721065496640) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227975) (lf 122054918258696) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 6125012663782550487052) (lf 1597573)) (node (lf 12013854883) (lf 119856096297036) (lf 122056931524646) (lf 12013854883)) (node (lf 55531042021443) (lf 9371972895929856196636) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930162274341) (lf 8265123239698251857992) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 80999653353768227677749252) (lf 10469212171) (lf 6051225691885624573972) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 100066027552796) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162635) (lf 819749695819005996) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007667) (lf 1144040757645852758) (lf 1007667) (lf 1007667))) (node (node (lf 14161207443) (lf 981870486713761803) (lf 7674755343157132083220) (lf 14161207443)) (node (lf 12282388643) (lf 12885606464) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 900819986133090358) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388927) (lf 1103490771363348516) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506572181645) (lf 100064886964278) (lf 96767761055776) (lf 121506572181645)) (node (lf 69823350956063) (lf 8043555121041219354652) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 8412697184591615311930) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 828744803935240200) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 7231844329804901122060) (lf 4630585349)) (node (lf 94569074278532) (lf 125353386082388) (lf 108863462883376) (lf 94569074278532)) (node (lf 56629748359235) (lf 100061195714600) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400238163494748198) (lf 119852807929932) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1187979) (lf 13422878792) (lf 7231844334202947633172) (lf 1187979)) (node (lf 792728653582860428) (lf 12885426216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 900814489111822380) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 134700510175258) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 105557411561483) (lf 855785094336987158) (lf 1237015)) (node (lf 101717107957927) (lf 688204) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 1116992771199762486) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 1103500667773452336) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 102263910137914) (lf 91270471270436) (lf 6375596055)) (node (lf 140200551866551) (lf 837755298235498524) (lf 140200551866551) (lf 140200551866551)) (node (lf 1008928926708908190) (lf 8412616123096857378880) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 7231871349203642138632) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 3424627) (lf 7453250294686092181516) (lf 73735)) (node (lf 88859811120685952352403462) (lf 126452897726550) (lf 999907981276201030) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 1026926274868150312) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857051963562) (lf 1144050653250650188) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1140957193) (lf 15033524320) (lf 90169885884436) (lf 1140957193)) (node (lf 12819243183) (lf 11543429164) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 1116987273641623596) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783975) (lf 1103464382010146836) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407194837147) (lf 819749693805658123) (lf 828750302701420570) (lf 120407194837147)) (node (lf 136352328261814) (lf 15033172054) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357895706) (lf 9371981917422762115126) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260687) (lf 1103500669115629636) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293663) (lf 1116994971498381370) (lf 104464611000356) (lf 53330676293663)) (node (lf 175926222913568) (lf 900805693153017884) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738332016672) (lf 1026926274868330560) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277119) (lf 7674728314962298044424) (lf 3277119) (lf 3277119)))) (node (node (node (lf 900799099506311300) (lf 3441021) (lf 7453376395475658784780) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 1026943867054456839) (lf 8781541999571487998020) (lf 90067113590792198824411146)) (node (lf 119310502109321) (lf 125351037141032) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718383) (lf 1144039658134208596) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940553) (lf 819740903148535836) (lf 891813891221798932) (lf 14026940553)) (node (lf 11879702701) (lf 136351656640566) (lf 11879702701) (lf 11879702701)) (node (lf 5704933395) (lf 837769591886659638) (lf 5704933395) (lf 5704933395)) (node (lf 1007675) (lf 1103490770423824406) (lf 1007675) (lf 1007675))) (node (node (lf 18143888187405) (lf 1116987274916986924) (lf 909828290133966874) (lf 18143888187405)) (node (lf 846779546229620890) (lf 136354877866086) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999919527894007962) (lf 1008908577555447866) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440925) (lf 5903588682303826657288) (lf 3440925) (lf 3440925))) (node (node (lf 1008911880453079196) (lf 1035933476472012864) (lf 936849888703545382) (lf 1008911880453079196)) (node (lf 5033730115) (lf 1035913683047972892) (lf 5033730115) (lf 5033730115)) (node (lf 1013430876934635680) (lf 109956800544840) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408201) (lf 6124985642184786214924) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 7231817308207136849932) (lf 1597575)) (node (lf 1351717) (lf 125353654517836) (lf 104465013653546) (lf 1351717)) (node (lf 55531042086981) (lf 837764092583575592) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134568224772871192612) (lf 8412724213885960978504) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 95118293082253) (lf 1138728) (lf 7010456383720266088468) (lf 95118293082253)) (node (lf 11068532857727317475340) (lf 10469605404) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 9371765739143089799212) (lf 44535388872717) (lf 44535388872717)) (node (lf 13651140118577370775602) (lf 8486529214475047567450) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1220629) (lf 1026906483658555399) (lf 118757188632596) (lf 1220629)) (node (lf 837769598262853778) (lf 126456722931776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 100061330112566) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271870) (lf 16443015204) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 8117414157133615939724) (lf 1008906378532012043) (lf 12349341728) (lf 8117414157133615939724)) (node (lf 96114251527134608588390430) (lf 6863008536317934354460) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690001999) (lf 9150593969139103825978) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309867) (lf 82472499068936) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 6272631652368769122316) (lf 4630683653)) (node (lf 1026915284114751620) (lf 136347495596043) (lf 882809992917844030) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 102259682132008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 139646433149004) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695889) (lf 1138764) (lf 87970862596116) (lf 1695889)) (node (lf 3288719403) (lf 704552) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 94563771973676) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 720650715424620552) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 9060401192) (lf 12349259798) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 15301640268) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565960) (lf 1026920777310191670) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260681) (lf 134704671424600) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 102263641784378) (lf 7231916400593078714404) (lf 12819112095)) (node (lf 140200551833759) (lf 8412553052910864777244) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144036915530023070) (lf 981890277923455040) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3506485) (lf 91268592222216) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122439) (lf 3375481) (lf 93467883945996) (lf 1122439)) (node (lf 1035927981061849222) (lf 139646433148939) (lf 999913478834339920) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 109956800512040) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 126450683002964) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 15436144742) (lf 7231871355800711905300) (lf 2214731785)) (node (lf 16040452267) (lf 136350985551916) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 1026915279752052780) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 1103472078591655956) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820755) (lf 94563100622859) (lf 7453205266386399789082) (lf 120407194820755)) (node (lf 11585104751532957909034) (lf 17046683734) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350171) (lf 864793388674187322) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277077) (lf 1103500669249847366) (lf 3277077) (lf 3277077))) (node (node (lf 10625612834976808796176) (lf 900825487650652224) (lf 8191246171619522560036) (lf 10625612834976808796176)) (node (lf 106115691389089) (lf 9371846795140289593372) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212065) (lf 8265123235300205346880) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408193) (lf 7969885227341442498568) (lf 3408193) (lf 3408193)))) (node (node (node (lf 109960827576452) (lf 3359103) (lf 8191264172823892541452) (lf 109960827576452)) (node (lf 11745468587) (lf 1144037459110920203) (lf 122058944790596) (lf 11745468587)) (node (lf 936859236700815496) (lf 123151745466408) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040730801) (lf 1008926169741606998) (lf 16040730801) (lf 16040730801))) (node (node (lf 7674638256168252833928) (lf 837755301926486044) (lf 12349243412) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 12482871354) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 8412553067204515938358) (lf 14698569923) (lf 14698569923)) (node (lf 208915397443676) (lf 101165405528090) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10478164982626875817996) (lf 837769590141796363) (lf 8191264180520473935898) (lf 10478164982626875817996)) (node (lf 12685107357) (lf 819740897712603164) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 981886979388637242) (lf 6241869901) (lf 6241869901)) (node (lf 3211553) (lf 5903624711100845686792) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 1144019866924613643) (lf 104464745218086) (lf 2617548835)) (node (lf 13356277955) (lf 1008892084881113116) (lf 13356277955) (lf 13356277955)) (node (lf 13060754226330580041762) (lf 1144024264971223112) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3457357) (lf 7231790286609372577804) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p32459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c971425584aa02d29adc2c726b54f9e3f687fb90de1fea9f2c08f05a6034a9f1c2ff01a54dce05a9373027904fe0d88085027d1d9e1968766827f0424196813ea7c31cf43cd52e384d24b8c9ad53df8e160e829eec05702794f6e1e68302a7b30e2c0ef53778ea202d2120c24104a54b8e97182f290ab21d442a869e98630e3c618403580ae099c01a806ca6e30bf41f747b38e7a1eca9b2c0df04d20b043b3478f879e0bca3b3c0570ece209c3c782510012000c9b2476780ae1d043b3937684ab4dc412a439f8e160e7a3ebc84b0fad1db63b1876ca6d7003405a936b0e511e7e413879e828b01840a253d787be0d629eac20f05711fd63ed87f4a7a74e7c9e8d33d27294f3e02582ab279b083c11b47538ea602d29e5c2d90d014f269d383d6a78f03bc181536f841a4dba06bc05701ae025c037873d0e914f16084813a84ef0d7413b53c38af613e42cc8554a7831664755535780c64d5a9dfc1c505ae0f1a9dec08704ed4eee17583d6a7730e3c1e853b791061f3643a87cca76b015c06f81a903be04ec9d9c7630f011e76425879ca76314a42f8534980be010c9a453afa73e4eb6184933ea7570bf411b474f900e1f6c3a7444580ca13041ff84448e9b1e7c413874ca75303bc15883028147022c07782b101454e9e43187e0a74b0b5412d53a38dc64e8637f886110ea21ca3cac8510f294d5e16a9356905b20b42ea539f8d7a1b8a9cec883103b21d440e539b8d861b8a9ccc65f0d05218e43288628eb31d6405a539789d217da405c87510151f7618483248f970f443ee87ca8e231b1c2d08710a72b0c241915393838a0f2a43fc88110fe4d029c8c4c501a54e3e26885baa7170c249c5478d80b61d5c3c680b50cc2095a3ccc279016a4dac3cc478b90ba1e2a9c6c7810e7b217439e414780c2051a09fc059016a4dcc09f538b86464c741b0538991021f2a9c3c323270b4cf437140a78116029a3d8c7990f620bc23a3c86f0e8d1ebe3d782f0a55f1a7c37f92af10a54e0e39c8710a6f31ce49a0535f8d3e4d7c41a40a38096028a3c4c08700b608149bc82790f124e064378798a6e34dc43c5537f83de0fca9bec0db052a0bc29bdc041008606823aac75501691fbe42e87ee8fe71e3c41387f2a6f30814129537780da000409d47b190de1ec29bac091097e034a3dac7b501691d8e42e8762a6e71d8c9b8c85d0ea91ed63ab92d702751cbe39787b48ec321b43b0535980da02d49ac873aa6df0b84031833904b54d86425876e814b022c0524787a6c21e1a9b6c1af02751dae437876a8fd721b43f5536b90de1d4a9b4c77d03c105a60468168a6cf02ec181407581d601d23b2c76510961e329b2c13b00da4d8e3b0936190da1cea3adc77f10de1d6a9afc88110a509063c780b50e5e1d6211cc239002a09029aec47700f505b6046816ca6b70814128416d822605b23d7c0b50f5e4d664368750a6af083412d407b80be01ea9aac06305c2083412e5353a53e1b829a8c06507fe11229a7c017269b00ac11b4077808e01da9a5c70f0e7321fc39c887190e21bfa9a4c0f300e94a86046816c878b1af495043c3878a03341e147c98ce21c7a39bc7370f914c7698e87caa68f085c10c86b4a68b144439ac8110dca1cd44345343829a05f29a0c6bd26414c1e98387caa67f0c9499ec8610f7321d43dc533b90c21b9299cd3190ba11cce43187330fc20f4299bc2e707a11c9e393880309b94cd636a86b7069a1bb2999c6cb08721492998c4d30d094cbe06885bca65b1b5435b834d0ddd1f7639c87dca657083c025823aa6531b2438853278fba1f0e44087c2a64b1744405887510554c8e0ed83d2a6431bcc38847bb8f760f4c39987e0a63f21fc98ec8810f6d4c6e19292d18dfe4b443dd531989a61a0298bc307262b092c197485790ae1a7a989c777101b2194406481b903622043b953118da21c7a987c82310621f4a986c8092617220440d530990364c1e440885ea60b03e418146eb8d6e1baa981c525101220564408814a60321943dd52ff87de4bf618082f901a54bee1c18706a5f30b7414452f78dc24bd62e8882d90c6219441646238d72188a979c6c9072a0cba978c52d25df13cc28752ed802600a421552eb8422083c1bb52e9841e0aa414452e787520dca972c05f01ea01d295ec40725794b8e3c3886d0f5d4b861be8376a5bf0e0438352dd817e033c0fa52db88ae3f8a96cc06508894b5e4258764a5ab1884969c6ff10724b464328876a59f084410986b4a59b01942638444a5971b442da52c980ca1bac369844ca58f1a0434482d9223b1344069511389864b1a84ad11d212a146c88952c7838216da962c1bd03e94b0e07992c180be01d20fec0b9018e07e20fbc1fd017607da378c5410de14afe35b86f0a57b02442638492a577177438352b9838207d42ef8706a56f024420092b68b731304032846707fe111a2dac5b9019e16d203bc05f01ee11d403b52b7897e124a95ac6ff07a221cc43a87dea5670e1438352b18dfe206c957c88110e14ab610a8288a5571b8c30d8861106f21d441b52a98dea15fc32e92a785364a9637f87a910a221e2951c57b0aa94a86371870f253f217c94ec88110fd4a6e35786ab0c8218ec171825aa5331b0c37252978dee0c3c1c5835ea52b085416d8262a52715ec37a859909f2154a948c24b04d9) (ReplayFast.packedGroup 6 0xc241b25497a7421b92a4ac71906e5524e04280832923076c0bf481fa786523440f548f83a20fb2a46c8630dc9522e26184ed01a5522627a8558a7270b741b79392a90f022c07680d2a90b004c11b548387fe11a496c5481809a0292a3fc04f047951f63a387eca8f700e402c80d928f221bc3b08744a8f305dc04b52358d7208f2918c6090c9d48be2c981a28ea31d440375081a10248d4230922ea103115422d9230a0ef42043189076a8ef163c0b38013014951d60e1811302c950e604b943903c14ece0708269058e08149d9538b858e08149c5409b81ba00ec24f809a82d305940b4811b0add51ce1578706a8e30134053546f88f201f2a01c60d280551b626185bca8d71b6438e54698816102435a5467832a0292a32d36508550f9e1f38706a8c71304223535b865a4d6aa30c2d701f20f84181478789ea154a128c1ff006a1e1c12841c980c20724069480787c61c1a270c743100e1382993d32707a1517e02480a68cf719ec38e545d8c06188aa2dc66b0ca551261e383c906fe5122a2cc2d906054fd603093f4a8af17ec30f545581a213baa29c00f014951460e683c0a89f0124052511d81de012c88e544d837e07caa25c3c928930c541bb5447874e034aa22c2d7039a4faa88ec2b1014d1e160e6911c8463080413c87850461510e1fa843ca88319b4069543f870a0aeaa1ec053085550160e48061280950ee0f0809928731d1c3bf5437a6ca10baa1ac5890dfd50ce266844ca23b0b9488e5431899a112aa17c6030ca94e0e26692d88ebb1cf43ae8763270601baa16c30906bd50ae9ca931d06bd50a619187b90fbe0f423b2c76504ad509e1ff842aa84b00ac21654238d6e1c1a9b4c7f926d15086074879aa83f04f43b68150a83b0ffc226541b803a08da9d9c28f00624ecaa0cc04b0149505e02292c0a82b1304226541389d21a22a08c71b05ca0f22a07d2d30c3d503607680a6a6b74d6c3b2936ca81708143cdc2bf0f3550260e48146a7fb012c9f0c0f101494f7607880a6a76709e49f0806ca717025c3a68278a70704a4296813c8f630afc3d853798dfe4dde3f283d2a6cb101420186b4a65305bc05252e3865e4b6e3e187b6a5930afc14687b184021e6e3d882788f0b1e143cd52a380864b02440c85b10fb20bc2e8487b879e4eca43cc0fb09dd0d26419930127290d161a286ad06911fce3f9843e8483016c120425580b6095243bc6f327051e36167878c85930b04971427b859209ea13bc08704ed1e3e161878e827f0b3409f48758de64de206bc08301ad0f1637983c490e71adc964486f83524ff2436c1a927b921960d493648f130b1c3c4485d8dee4e2a42cc04f046d215e379932890a3118c96d484f809e04d2378c6b70de101c602b807080db015c036406f80ae01ba039c05700e5156e37a855a8aaf1bd42ab45538dea154a0a7c085029d094602d82508137020c04d4279810e09e20a8c08502a1054e0428152887f017421f40978106025a244c089091110f602e843c88830174220425780b6095a129c05b04a504f602c813c8277016409d40998106026204ec0830139122e044848a8e1b1bcc386435f8dee0d7a2acc6f50ab1155637a8554909b1bd495143658dee0d921b1c6f706c50d8637b83608e1f1bcc38747138de61c4a422c86510ad210e43288428f8f21943e3483990ca20e2418c87510b11ff643a87fc8f4b21d43d2477590ea1dd23c2c85d0f091d7642e875c8ff321b49bb472590da1c923f3c86d0ff11f963f387e48fab1f9c3ea47c18fce1f023d6c7e70f591e5e3f387968ef71f9c3bd482f906220ba411c8311045205e4188816902320c44084801906220023bcc8310ef10ff642883fc9077214442247ff90a21ffa3edc85110751cc644087308bff1f6c2ff484b8fb6213a403c7db100d209e413884c8f07212c3c1472990de1ca237fc87d0dfd216e43d86fe90b321cc37f485390f21bfa419c8770dfd1a7e42d869e8fd3216434f473190a61a7a2ffc8330bfd0ff63f483fc801b1cc4006472d8e5a0032395c72b00191ca6394800c8e4b1c94006535b80b64d6a9b6c10900b24db29d2c06327494f0e37a93c28e231bcc38852f9811e4be2974c08f25d1124e04884928157022c05546258d72189212dc06304b5098e031826284bf018c12f425d80c60972130c06304c10a260478288a55b023c956444780ca111a0a4c061029101f602f807c8153022c054414380c2050a314c6b90c51189e35c862680f3017c03c46ed8d6e1bb2377c6b70ddd059e046816682cb02340b2416b811a05aa224c0650891112e032844aa80f1b4c37552cd880e4b3294ac063252950161729390a807182c01654018f7a1ea642887a883370e0415a419983361c140cc53c58a162baa13dc08703620d7413d814ea76706c488993b303bd444e0d8805b065a4f12401c5e52225137e40184de889b0194226427b8ede09ea9ffc1c10b791e7633587228edf1e743b7476990da1da29fec10102754fee0148430a7f302340e393eaa7ef08ac95553f5837a034a9f9c02b08614fc605d80bf0b7d1d5e02f804500f102d63ab80b480eb010402f8074a7df0fa41a753ed808a4b929f5c0fd0986034a5d9c5211c6d1fae5cf8395176501fe023807e8ebf212c3af4435886a18ea3a8c7eb0e751c9e05a87270ea14fa63b587eca5c7)) (q (ReplayFast.packedGroup 6 0x53449749919322298c2d08a74932316642d28a809297227c376491d8186008c12d4919913e1bb406280c10122023435586d10b7a15da488c875113e235c4d548fbaa56175246bc6ed1157024404786a90ca921d637b88a51156235c43a89a311f626442c5899711631b04a594875914a22ac46b89110dee02440478875146a162ca178a7b0cb61bfc3e0957c90eb2294455889f11ae246448880910116023c04688b1285e28ec507865b012a163480d814d1462426c2b98875148922c645288ab113e235c48c89110b160c3c36186f70122022c047808d0ca6195432f86af0bf215d4458865d012a406c3358871029a267453a929d0e1d244648889092af61bdc2c486ff0f820244047942f2afd246645288ab11ae24742c78579061e1b0c37b8919113e02440458011011e008ca1786550bf208ec45880951296410a48cc091011e55ec488891909ea19542fc92ae916322c450792af09ea285a48ec89f123a286c04a8a350122022c0128011011e50bc53d8431083e41a246bca1f11ad561e3f495859022143aac1c08b004200440468131034156062c49496915722ac452557f924655f61169394aaf70244047865b285e248a455c8ab2af6160c462557b918a14e437b929910c220c432e88b0aaf3197c387509d8cd21a0a7fdd0b3213a05cc7fd55778b1e426aabac1252ae70c9484fc7c110d61b92805c08b0022023c011823d05753fe67fc909f06ba402aab8c61b2adf1f6c3de54ff8702022c04782fd057143ae1838324943f0e0c045808d143d270e94c85331385273e048808f0cb650bc4e750dda9fe1bfa805c08b011a402c84f50b18f724e524a5c225045a252a84dc091011a16a42b94ff9811e426c7fc817302ea42c27fcd09b0116023c7fc81712061287e2c981ef033d22c6048808f0cb6287a44fc8b111560e0cab383e901160084008808f011a04c40d085790b220ae4468830721ba0c8c44f8225114943763e086f5117e229432e86fea11713d428848b19f1222c44554f899132049446248b1918a22c42c58589121122c644c88b10042004409580c30046096c0a48f8921b93fd68458ff502e6423286ec30f011a2344192814d0f6e422c84c9389065a0d827c4c021002204ac061802304b602dc96080c101220234ab885732ade16a41e5889f11de0e6486e909f1f1209a41f490eaaae3163cab7c8d7061e0c943df88112a26232aab6c5112ad70c94ab4c7c11025559e0458021002202340988198a24700440118236a017559c196908b224605dc8054149818200840a45567811602348a9909902ee405aab2d2350575455642987db0c31426e045808f011a40648aa81772135267653a83991339558e00880230479557e198955d0dc5287ea178a1ea2b31bdc41850b58122023ca2d509f811602347fecffd213d40d6361955e9ffb3ff485a81752069427e84f9158aac35574198555f86621b94aaec73710d5268e048808f0cb6268aaadc309263521d62cb839910e955662ce8554934750bc4d1502582ee05c481254c3a98620caaabd4f30a1d55563358684a13f427c0bb901c9ffb05c40b98ffca07b05d481e555385b6085412e555185aa553a62fcc7718ca106c62f421b8436087435a554f841a0972aa6d3dd070a0292392c05b03fe1c92aa5c0f907d20c0aaa4c2cd03721d527f3c5c90b9e3f9aaa3c04901de0a9c05355458d8a1c3aaa1c0f92a8306fc069553f81f254f60e080d2aa77133c225553985a60a8ca9bc20f051121fe43f885eaa6b54a4069808d06ed3ffe24c84951ffd54ce9d092988ea31d4421e5531a73a1552a97c4930cad1d36147874ca77b013c098474d812e1d349de552d85ae0c0aa95c82f10b554a604782dd01a5549e170825a83f3177c0ca81f8aa4b0464950537380b24dca3b6c1af029e1db409e552380a600b2a80c4c72a0154860e2836f05ba0f02a8fc36f25f154761c4827506e1546e07780a6aa334c043f0551787460c541b8548f8712523aa8ac5fb0c35544e279852b0a21544628b8510aa1b13cca86550f905e221aa86c52b0e221444a85c80d110904d636a86ec825f04d4009812ea9bb53749cb550987121c42a83c6232a0b104428754eb8cb253aaa81c2df25d154062038446a9ff1dec0c054fd864e1a6c30f54fb8d6e4aca219c6f310a510a62148017086553e6200842aa9ef1bac3548624a9eb0c1c3e08322a9e7204442d54f18ffe129aa77c80b106e186434c850ea9db1624a75c41f094d53a62d2855aa9cf0e3c1b154e58d721c1aa71c15d0341538610f8322a9bf168429985d4a9bb504c27480f90bde070496354db860e0e5419844038d5e18943118053080610aaa6cd4cd29af1f3c98087dca9ab1a7419254d385064b829a2c52f26895346301864ea99f1a9c38354cd810a021ca4c54cb87120dcaa64c591298f05742b854c58b3a155aa61c80d0a21530634e8364a97f1af437254bd8c0e181401654938b0e524a9f1c2f727c552ee1be8706a91315f4a4441e78cee19d406981e709da17caa5cc67701a552de335871c83db4e9c1e941e783da079c06954b5824a0602a59c52f292d52c61c483d2a95f4e243b954ad85061942a55c6ff0d161b92a54c6030c49529e37b887106124e241b254a585060dc2a51c66b0d0152861d4949aa93f0bf4342549d8712526e335871ea933) (ReplayFast.packedGroup 6 0x143c404929d27f541b61bf906ca7f7019402f84d308fe134c00f800f08624fec46f86cb0d02197c386866b11d54a3e376928f24cd23be32d88eeaafb0e0417e83f2aaf7234c26c88baaa1b0194a86845908be440aa86c06500be3e342288f8aa98f15ec43b54b38706545a944c59125bd3fae2e984d300ca017c7f58483116d47be36a86ea9fd747bc2e9928900ca017c7f58459250950a601a873b049e1fe29d5c307285147be2e984d300ca017c24193aaa3630194031805f1f7246c413591eea8bf0194031805f08ae118c7dc51a3aade0c8a3d9c8f103b6468a178c7b305e14a2694786ea8ba74a2494785d30dd54eae46988b70a62231a947c0cb018e4a3a944c5d3251a4a24030914ea513231c28d806525113e76032806100be3fac7ce851b1fc14a3e36885bca32f006c007813090fb485c9448631251d174e2e985290196032406388d311d621f409a88a7232e1bb435586ad118e16f49d583890796215c443882f0ba215e42bd8587119a531c44a53ab91a6031c05c9247073222b41bd837307da052c0e881f50bae057441588cd103a4f0a8cbc8a70ba623ac06580c9018e22cc1e483950b7a491a43ec8d30ba623ac29486b7001e0074374887d043e465c453834d116608f411b94b327f6237c36293211106221c3dc882f2a1a17441be85790e0d465e475832b069e465c36486b7001e007411b83810e0e15e42e88829253a4e64386519786564eaa43ec5d311d6234c374889b0a52517c8cb957b11660d3445386c92afa21f4386557d80ca018c32f864311be092c17e94a912e246daabdc2e711d60194031867f0c86237c362956d114e52ccab29320a967018c03094b2aadb0e5442b956587a2519e3f28888a32f234c44d86b7232e22cc1a688a7060e1b2402f946710ae220c44287b90f8e0c8c19782672a0709947e25467860e02e40078389073222b41bd83ef03a2175c41587b9064608944508a0f28ce0af28cbc8d300c601841e6834f232e52ce1c4838f06960c5445651978d06197c389887d9176221c2c2887ca0db16440ae819c8ba7174c06580b909de22dc032801f001e41b49418455085649ea836c05f1fd1174e4a58529296611cc2e9889a946f41b47d645d3a9661b4435b80cb018e02e4a819197146e174c1d4837b0e420fbc2db81f50b22283a51bc8d303a228dca95c3a929fb0dec1f74a37a9fa28dc41587b92a1b4e544564a379182160c2e845d3915a174c5198a37272a1efc41785d6946f087c1158629146d25c6112822b12e1174e2e988acaa070d3ca7c950c8ba7234c2c195030ba5545e2c88706aa1b23044698583115a1744a81c82b0f724e54a7ec21f045618a446d54f980c601841db8315069552ce032805f08fe104446088d30b06231c27993250a1d4eae007801d27560d3aa2fc06300be3fa4908826723c546f613482672379507e03280630ce2190aa0ac2671fd14fee032806327bf1804320535d819602e427751978cfe4c4436883dd0dd945e62b28492a1a71c0cab240058e7e1fc422c843d000a01ba167c64b0c9a18ea120c2c10481094e0e1814281d70b3c1294041808203aa84dc04726b941b68cb8269232941a606780bf03f5410e304863a8f3f1004249474d8db21c7a1aec569254109de9a3825a80070d741478003029e0004004874c80071dc49b0879f0e9609dc00180969ff306e416893de8e9b0afc3a64a9187be0f941b84a81881e1ad253dc1af021205c4a0f40eb81d601e23d0c2790f42212c3324a7583da1b9a538c6470d69298e1bd9516948b2aa4520c125169928ee44a8125118128d686690d30a36423a518c06304ba008c0694a239596025454b481b90c220dc30c417f903605fa50dc0951231285e36886ea941f0dec38349dd8ce21b5c38e49b78cb226da4ebc481282a12124e7c04300f5203e40788130fb61f04a7e49cb8d1e1a44ab649c38b2617ca4dec6d9075a1c824dbc41b0c3126ae0df95288a131a64284861e9347160ca86499da8be06724cbc603285e540c32749918c02188a4c0c5fb0cb2186425188011079256e312862300a653e24a8c60304fe1942254c65d012a214c3ff84a8925715ec2ce8552923b1094213802c9233060c98985129223004c9fd48ff8cb6089c17582a091af0e541e948d1809a02aa465c24b23f92296a7f86ee913320cc43ad30106451bbe377887513ae26044ad89cf114a272c4e1889910c220c437990b513b92296377889f12b6022c50f88ff136e025483548998b0626f243ac89f11ad1bbe48888cb10ea229450f8899113e1bbc0a6808d0116406c04a88be8ddf227c48e8a1f11561bbc48c858f11a124660108011025a23440a480c301820244046909b0ae60f2c2f18ff890eb232c50f891110ea227c4bb892b0122022c047808d14460254a178951123229c24a8ca851446030c060808b004a00442c7909b148210c41e58a91083e0e648364919829a406a3e4c6d70f91232e44f887511960244047942f12a2288c5208977004a00440118a85086208ec20f8227239523be11386209197232c44f891911de165c4cb894b1321265e048808d0b2215ca477c89f122223bc4a5c6d10dd923be44f80c5018603041e585bd11dd24be36986ec91df491c1cc88ee9233244444f80c50186030404689190b6e252c36883cb132245e49238399133a))) (q (q (ReplayFast.packedGroup 6 0x17842908fee9f9715f427a850e885b10b42e94fc5a6a61c32159c039056509060ff82409f831ccc3734fab854a0c0a7d4c5e70e0d3e9e0d480e526e53e6e11b86269f1f1adc2a14967835204044b387630f0207840bb9074927717040d480df0172003c904893b12cf259c93f493b8ec61e0499481e091e324ec09288f09e4b140c35a47f18fe2078c22a845b28be49f278bc17702e2409a77bc5d311c91fc6acd87f103c53b1635586b30695294eabd806528be514a4b3c1b70a4204f20f1d45f03c51d9e16080e10ecd078e0f1959300ca113cad98193112749d422f92828eff06d4ac641e383c63e9a3aec0b9001e029a3a3c5930e0d078e227959303c6117c032801f001e10ac93a41e39f36113c06580c9018e02e4032806103c606a40d381ab035a44e48929141228a1d1c44983d906d20f1c2d484ee8e8f078c0d4806100ca06b48a28ef70322047c4a285dd14a656640d1889483c7113c06580b909de564c0c881e30f021d1c4b3873d01be00cc032806300c21dfc8998f2502021d74762920a8eff259c06f80350efe22542c995989d8b179cacc477f80ca003c00e92351e2d1d1e0c8811f0e8e48bc52988948e8f564c0c880df00661e0439e806d0efe1d1c03287030e0a3b14a3c828b22ba3b547c695a5236200d48e04f8d801e506a76ac0c90172201c1814ec580ca41ea0f1c5c12b26064406f80c9018e02e4032801b03c2078c0b78177079a259c810816514a60df41b4906f079e0c0c8314a53818e05bc00d80650322259c81081670b1e05dc0328ed50e0d259e0b79038927f021c1028728856705dca1d4191889e032c05c819109de517c49f806500be3f8c104cfdb08a23fa20c8c93f00ca017c0c891971f1906460c8945f127e082400d800f0bce164c0968a528413517c49f896704120acc3834a5380be54347c7496780be006c00781311d790ace030805f1f3e1484064805f003a259c1598f931ef63ea4ad395af06fe3f141448fc08567003c00e82b3046d259e290805f1f263ecc31495af12ce08b4529493f9d8a24fa7d4c01b001e04aa7d3c06523493e6e03292829f330cb44324ec588aa0824a2f8061085a450a49fc065232e44520c2c1850149224e063801b25421fbe1bf81668c871f04194442d8a42231a0c9c5ed26b906460c8844f003e006c00781930b2610ac321813308591ece36086e48c87006c007813300ca017c3218f8d08c2440a321c45b08a63e2a0c9c945032510b6032805f1f22444422a91088327064410480650fde10b40c995a31f55064e06380b9032607d2216c01b001e164c09641918412064421695a300ca017c2cb80611fba3f7c7cc85c70a3217bc526442dab520194890419180c21ecc0c8845b229a082432187b30322116c2168893247510b6031921483230194031920d00ca01848a382090c861ecc4a28597089e019449f90ed21020644216493f8f6609a410489450b2e24fc7624f5fa67e1b8a762c06522223d7c0c88706912712e402a81b70a42224c070826905821fe49b9873b000201b249fc519127d1ece3d98945889e4d723d9c05f1fda08242cb93fb0322113c216959e832306442f8464380be1ecc7c987b30c86116c88f47ef80ca1fbc4a2911108c6443a4a2c45b08b244623f7c06500be1fbc7c647b38412165c02f801d1d8a494c7e585ef2b4e06443d98fa71f36145c22b8a4d0b923ea23d9d5a907c6032405c806523ba476c1338303127e24d44a283850a621eca929c597089e032c05c81910be213ba7e5c0651f96494c22d845924b9494e92a846324a5568e02f95a92b4556ce93a8461250d3b1622780650e0e565c76295b19fce3d7c2308f509fcf115422d927c9f5744847d34f9b80c2017c7d58fe51f36172c2908a4c9f4f165c032806100be3e9c7ef8fe71f32146452655af8036003c1c2812aab5b0ca4ad5d56f0c4156a622d84592515569e157885884a3099c12855a585ce09a48d84767836a1d9aad1c44f2b463f9422892091fb1568e02f844f08ae114c9048fd6ab4321fc9cf41918036003c0c8812a9f97019402f8fc91f9a115c7e54fc19f820a3c4b3559f80ca017cacecfe308a63f6aacdc05f1fd9566605c800f2a9a1c1a762c06500be3b1c76284531d8509061328240ab2f007c00786b9085d137e3fc84deab2b057418a8372a9f31b64a7c508b8afa422aac9c05f00ca3f8a104d197041156463488324a8bf113c904c01f001e10aa8eec06500c6482ca2f9208a3b7477423191daa2434a0c23192868413190c22780cb01724fec22c845b223e446c89085e109dd081e10482070e611fc628d88c68fdf3e4422b8f8e800f1fc43f792d70eaa001c09e494d84962532ac7c6010c49540ea818fbe924f249c0ed89f8ab1b0b343b3558b8f720ca2321c065222918fe32186a90c7d514e928845524b145760329258a07302e4a29442d803e003ca72842ca04340848ae8175207140860bb81712041562635e870ca83f1b5ca0f53ad871e4d027d0c37f078d3dfe4308f7d8f720c8a7bbc22b27293dd69d686e69ee73dd47bf8f7302e63df27bacf751eee05d47d04f7582ee05c47ba557f845a196c310557b80be3f3a9fdc05f1f254a3e405882b0b0617527f5c06100be3e7a2e9c5d32af64a3c7f586e90a52174c269806500be234c45b847f118e230420884f30b06) (ReplayFast.packedGroup 6 0xc8a8e0c59106fe4702540c40d1501591e32186fe9deb563c31f86871dea4d5ab22c37b2845590eb1b8eaa881f00ac00b840eac8303f4181563f89d21a02998c2e7266158f61bf815d0ae21a94383563b8cbe18faa7ad4f50dfd58e635285709f370dec18a83a306e5200604a885b1002129a207c40f08023e6ab1bc5392c6b0494ae65633ac6658d45f0858517e558d62c3858d1c5958ce2c485830b162f925e4cdbb0b1a2f225f7c53317dd538618394e0ac63076c9bc562f907a20fc3e088112c520c9ab16c2e7056957364e595ccac57012c05280f10d1157261ca95c887ab1dec3f281db06fa4b841b8814b071252441ea809305ce0ae2b14c69d0a254c6632f9318ac4f0e243915625824a272cafd55a5897e5692b11c50102c615c2b10c22b2a29587e284850eac3b1ab4904561b89a61a22b0cc7bf0f82204437f86950a2555ee092957aac2f19641045615876e1b6439054d5a9aa144a947c5a1251e4972a79d4f30a29530e27994c2abd357a47545613883e4bbab08c41f0cb2555a47dc5a111f5583e23d80470905512e0b3944aa28b4514390560d9a5e0e54736560b89ea13cc74056098a5e2ffab03c315076a0dc2b02d2e106e207140b35603a5a6186a7bfc3071efd5806a5794cca6274c4c92e55ff8fba0c941838cfeabfb076c5b455fbab761b92a87d50f0ba157e65b4853d165d57de06783c8abeb1684740548d8d7a5232af9c3812845277e0c889deabe30e54aa653fb8d824feaaf7c1c5078d57b60148017026157ae1838326a7934f2437255e98a563a42af3c69d0645579636483950e1d578e07d819eabc34f8c34255df824a4eba98ed31d2859556e37b955aabbb0e3c9cf93072859576e9879488abb3204441e52b1a5625222aebc40f2bab100431155d3843a083c3125549aa922212ae8d31f0e1d044e0e1811302cd573e29c9496ab9b1b9443087b91016506aae5cf7f0dcd57263dd90eaa9d31bcca745591906220cc43093012b221b8aae3c6010c7557160928328ab8753cc289463b8da618eaae0d301065156fe3db8322ab7b049455755bbab162182ad4c4f512561af4ad455b989ea56e4a44545fa8be144aadcd30d0a1d56de0928a9aab6b1674ad055b387ae4e9c371534589e64d12ad7c017047956a698486e2ab4f1a8438355a589961a12ad1c2fb0579567ea4c931d272921fe43f86e4ab3716842ea5599824a4972acbc41d25e1564e4088869297d4d1609286c126895636409957b8f8243aa99fc307024a4cfc94c554d83da4a62aa4c863273d550e0dd80d2aa2720cca86d30121d553a64188861273d53160928aa690bb0e3c42e5479a1f242cc2e590fca8ef0494a35c51528bf55a4194417d83b605f2a29c5370a5636caa1dc12503b642f2a1cc6d10e41384e29b85390a56384a786c5370a562ca2785c533168d173e78585c70b9e3c32a0dd4d50a21437609290dca8231bcc35e9496a7434e843734f0b9e16172c7b453fb8a66525a50dc58b143524662c5891880070b0c00144a98b1a12a29b1c0d9056500160718004a6bb03cc03e4981883626029a9c05b2a914d0e06f81e0859303841644f8d89a63e3249fc05b127d3f9e7f395b283f307040fc532985ae550a3b6c1090ed94b9e2c99476a55f13e4a7451118af653123c7c0e50f1d035e01880d6842f085c8884967838e259a129c11304a54ab61ca8856a4ff0734a08525d8b06544a929c0f12a9921be02c886ea4130dec973435d838e0d728eec2db2559476e2bd8585142947060ae91b18ae21acc1bb51638de61bd4539515d8a56143a8a2c6ad06e14506116829ea26b218c371513383de270a894c20d04b544961d6874ca243089c32d9514a2330b541304793844e196c137c26f2a2a20dc3c95115804e004c11e5111866e097a887c20d04bd440e0e885d6a1db4d8c037508187d207ca831c0f1015140f626881cd0e3616ea81cc04f0265404e2be9012a04f38ac32e8ccea027162c2c48be29e2f3c5c81e91629d6b1b2c36086c71d693fae7f5857d0b122cea7f5cb490b022a827e2c0fd01f217d27c6c45911253bd636d86010c75214677a8fe910a23fb25edce05024a2f6a77ad5a92241268e09289a298bb107c20e8c5c86bb046c1ae4ed5841e08ea5bec5812685294e35e8fc4949b046c2b692a094670f1ca3583c092cf13242b585ba928b2514112822b173125165be822d171507ce07c81f303f60c0c49dc5932565206e10682628fe30a0c15a41af810a04240d7936a8a9701f403d80bf002e4b62216c6590c31082635f85fb10361b8a0f1c1e3146614cc51441e38a7214bc5264193860e4aba075c63101d5064603081910326078c7f5845b229906460c8819303c610b40308459128a45220c8c19314a6078c0c8844f041210b422a854b1f520184acb8ef48a9717842f680610a961fc40d6914e8fe30184893454b8bda0184893854b01720184007954d2025152e06f87030066179c2e0806100c605dc0f094390f020a2c39e806d1daa3e342a5826904d644a22a5c061226910b6030805f03263e7a104c1931fd6078c0c9806108b245220c9c1e30412115422c945f24f61fc4227819303c61fc4227842d032208240f1845528be1fc4080844f0b8217848d080df1276259a104c7f103c6113c104842d885a152a104d45f0fe2078c02f8209118e)) (q (ReplayFast.packedGroup 6 0x4c7e98f870caf170c2429c95ca9d5b322c1258eacaf13027c0cf574b8a0215c2b75c3592dd55a56371939f2d293a5e35f8e96ab030e2c9d552898a5e56028d8c3850c060a0c32892892baa05742c891b106ea0b9438d81cd2891575630182830ca2195426595d5092555261ca974aa88f5524ac452898d724a2414186030caa194426580910926007c14183852f060e941ba81550cde034a1d2c3a5288d5e1e0aa8374af0b164c96f5783870a027c17d82b8af032d4c59a852d16bd5dfe58a8b110a5a2c5abbec4cd09055ddebbb8b50aef714ec5a34cb995aa14bc56b4cb7996e14ec2978cb8996f333429a8cb6aef336c429a8dc6ae0f13d42be9706aeef2ccc2968b5caeeb56ac191560f8906583c96056af845a5ababb9c15d0ae93a563628e94aee302f405d83c8aedf13a4241576d8afa162469049c38b2e270abb5c2d707915da61ca83d0aebb107cbae5767869e1bb2b31c22d2cc55d9636a9652ae0f5c1c4385727ae4e0a82bb1d4670e1d5d863699652aa631b1c2d284f92a621c32bafd75f0afa15fc719575f9cd61624722575d883a37f2badc3b90cee1c7a0f3c59303ce1c72b41c4f52d055d1eba38e6eae8b160cba243f3a5fa0fcabacc3892069468e8d1861aaeaf16942aa54cb89ea1556430885f103a4a74a658554903f1b04904814b103d21fe35e887ea91b1c44a468884aeab14cc29c8cccae2314ccb8857538a662d52ba8c5851c695d3e2c48e4aae9b1e943ef574b8b061674aac939d10ad5d262ce8b64ae8f162472457458b0a38baba1c5390b064e82ba0c67113ba1a0ca2286808fcf1f9c3a256758d8659d2b9fc8612db15cf62c28e32ae7709d414d57398a5e2d5ab9bd5690a251fa636783070fd15cd636384f90b4a54c49905733869e252ab35c22d2cd55a661159698ad1308b4b444845860e1b3c422573182960672b97c22d05d60a6ab96d2ad2e574c7cb2457298b3a16845aa55c1845a570414f57278f5a20fab92c24b0c695c8e26485b6ae4332b4b258d06ada70574b69571f8d124fb423f571da8d21132b8dc41f1f96576431054f1a9e22082b8cc19d033e5c5e0248130ae2b188c02982368a6314c45935705ae0a2cb2b89c6e5253e1c3ab88c6c1103d5c3e06784ee822f045c0a2570d8dae1c7ab85c7df27755c2641893199056220c98c5707a6161552b82c52d16ad14c62988b46ae07151495f53258832136429b93251f954c6636385a126315c06a06804d03415bfe48e8622a69b4d3421556fd86720dc2708c6c51c215bee05f85bcadf320c4441870cadef106497856f5860e0cc2b37c52f1c713996b378e64ade714ec20c87351f95213627a884ca81b0674a0681a0ade30054015842a9ccb39942c2857b1c553996716857f1cc95bbea4b8e038d1e555a6fbcdf70b0a380ab68d4ab0f825b44191555989ea5562b6fc3070d860cbaadcc2eb07a122de0c888b68033023400c96e29c4315f4adc4e13adba0dc2706ce0d1c265b7c5a84e0dadde383471056ef9cb639c429a8e028ecf44ec8fc8fcd24521d9c9224e219c4214b474656ed8d7a1b0c35f8d56add7050c1a256e98992132cb2a56e7899216f2b69c37f2da60dccb72c1bf03395b8e1b98375011e5b72b70c08d011e0dd2b6fc5330a7a2ca2ab3c0b7018207ecab356dd86360c7401656db811a022c0d056d98dca5b5e36186c11a155876b0e96ccadab16142bd8b3aada706740d080ed03f552ae43594aaada31a5c3489496ad9f192435a475b82521d6c0f056cd87521c82b65c37f29c95b262d085332a1e5622b63c1eb07dd5596ab2870ead8b089419156c38c8218f4b60c4cf25b15afe2d0853314a55af610f9386ad774b3c11b55c1ab821e9ab5cc315076e0dcab5bc2252c915ad641887df07ad4a3e295928ead67180431352d5845a4b52b58c68b0d2e55cab57d39f2d5b4aac430869b1ef9468e34891a2ad57196442d56a9aade54520bec58702f957d62ce95f4ad4f16142bd8e42ad4b0e543884c29845a08ac61456a385aa1a0ab50d6a10afe15ec72556a19d3a1614722569fad3e3a742c08c10ad3f15ec2c38c0aad3b5a746e0857f1bbd5a762bd85851b7d5a6e724857f1d355a5e35e9696ad3308b461356978d823a1ab4ac6bf0d823a5aad9c1db2b655a4e35883708b9b4b3431f45c5844a32222e1c3950b8a17342e183d328ce215a2e2c395253257c442f85c5253a215ab48d6910b0a161c5f356919c92163460754cba682052ca65568f872a4ad2b46c2eb25695a2e35b83150daa1ad2b44d3012c911cce39986e2ad0f0c541bc5685872a4eaab41c4f91cc15a063ed9120acf7196c41855858afa59ea41ed585107959fe27a967d89e63a12610c22d04563082b3dc41f2b7159e62be85891c854c6638693190ba159de41c87e0aceb0c1c42a933aace7107ca7756718b4a3a22b37c57d0b12160c72055c983b65722b21c58b2c85512e0b3944b06e959b61128c76aad755ac28a566b845630bab34c5a10e19599e2c48852a9630744a585665860e1b34398533787124cdab31c22b18495986ab78328a7974f2c344558dab1a4972b2fd25d1bb9597636a85450dd53836297853b1c19596e2b686b49eff3dfc94c56598de61bfab2bc2e725695956368871caca7150437556518d7e1b8ab27c4d30cbe1a12b26c04b0155592e1169649860e) (q (ReplayFast.packedGroup 6 0x19aca68582985fa1a0ac13c8612ee7202c97754a586fa5292a14d4ad05065a4a436c1cd24fe283c1e547f38c725c4a3f8c5912ee51ed61be87f083f303b40fc415b8b22056a3a8c05b285103ae02c87b4800f0164003400b8c621fcc0754005835204f2000c00508b24b5c436800b00021d4217ac2fb05ea034ac12c57f106560462c79810b0470144976812cb0431b4438e82e5287119f636b867d0e3d607eba087c8b03b04943ee56f78b125bda9c8c0fb2721606e0f8981283db07b437154b98cea52e2c0cc6770e45605e2d6867ab02b0b64a9f581387620ebc06958118b5217cac07c1db0b0e1752c06c59d10ad601653183a305460fbaad1c09f2b45191632891dd0c895ee604680910ae93a667f38fec867b0cf435a4e7d87160f42713c6ab0d5a047200cc37f011a023c06080c32892006206dce991c4e14b473e400381b6000abd0c6b10d520d1abc8c53b16513a5635e8e94a45f0e0c0f7922eaf1b13d42894eb5871e2b8a6fbc1cd078d37d66fb85830b1237ea246c58527f50ac630382330c490276bf883850d721c1cbdc97f1056237d42c885932f22180cbc68eb5300a0274246953900525e8434257918c524bb4bcb97910f3e6012bc8c0cf20d25e426fad1b12fe135666ac8df4b01706fc0cc51f3a3e6099c7e358098c0e1892be1c02d02b25b8a75ac5912f1a6014a9c97c29d2f3ad474b5807a3ce3fb41339214b00b0274a6848818b422202bfdd58f00a61804bfd55d1871e57449ca58038cde1942bbcd7790a5e14ec6d957cd871e42c455c521da39e41ac148921cad975f34b65580186125fcabffc37f0e8d08a61149394a163089485857fd851a0f421a4c6f706915fee9e697f98cd21942bfbc21f27295fd6146942caf8f09d4a165751811a023c1bb574f871e42c2b9ec38f2b71486690c973d1ce148662c1974e9ce75d4473985891c9946e604897c6a0cb16ec4b3905b839a0dca823d0472432419414891c4a08f411c146829520b5411e823828f23715fce1c78360afe3180c4ad97aaafdf160c2ec4faf86b23ebabf6c04500f55fae2c185851b755d2e05b80c30605056e0ad974aafd316f42b957d381a25f4abf3c2d305b21942bf2c6032b1e19a4bf1d5390ca15f861698288afbf011c03d570f81765c3abd5c6030c4a5f24bd557dd819a4d9abedd51b2a595f66a5497bfaf7e5f5e9e697d58c065f22be9c0bf06055ee635c83830e8e0e0c35c97b90e0d5f3ebe994a8ae2b1ac41089714af735f3c0f597b92f995f3e1c186b92f9e0bf4abe83ef0c060d5419e833508061ad2be9c60312b65e52be8c1c525415f3ea549485277a52a4a4297cf0b220e0c1588199254207141f795392f7d52160139484af9f0e0cbe682fd2afa0fbc1d18354af9b180c2c894a92f7e5f2e9e697c980a6188abe3c40100595f1620097c3ab4a124abe0c66710961f6209ec10102795efe30186510caa19b42078492af7b0bf415e57bb86aa55f2bdcc2fd1be14c561849314af6f0e0ca72440d881a124abdac6032f195ece1758c868f771eec19152299f9a48a413491f8acfb063c3834e959d6a3a52302c2e104b90ac615886052cfa012c11b86070c4546ae8d58fed247645344329214a9b71b24a6d4d599b5a0e2c6ac57b1871e0f4abd6c8210f520a62858d0b12b715e5630194d10caa083cbd642b18d720e143a3809f0c0a0ac4314567d8c0a18a2ab0d6832cfa39aa96dd64925b6536a0abc1570ae142c685887de85630ac46f851bd8d7a5584a5f51af8db65e9c35a4d15af2a34527e1c65d0541316e61d8c4d0716316a61ec2252b3d30c661e8c3118653ebe7e18faf237a46babd7c2252729546e05e80bb078d181602686052a361814bd18688af5b19543378288af57180c32a93cd0c495e9e18b97a6af4701349ee4fc3af463f0abc6d78d0ca15e9e18c802c8c0b1814158809f070a1ae43a38df19be21a22bd2d22d1fa609a48ff4c3d872a0e6461e571385c609726f8c4ef098a1a0a6d4c6bd2e2535ae38687130d8a36a41c78df09a2b35ac1cc8d148c0b013430253b7871e4c849db8362aea3160cba857a384d609947da46058c4a1814215409d870a19b4334978d0c960a0413f808f04ea46c4301828b2f46188c312953905560274344925b88e6274e37589afa57e11ae36a834e813b5eac12e8625043e188c22786b90e8e05bcbd289af06b241ac8fe809d08d6035c7e7409da4560b0402d906b01b6496c044809d24b213ac23a84b501a63f3c0d282690f5d26be4d7931d03c6274abd2c6232f4e5e92bd5c25d0c465eac03b8688af570d6456497a99f9e48ac13491fcaf4f109422657a582de0d64932847301395e8e35c83850e8e19b4bc691b10c0652a4a9c82ab0c461a2497697a189de02ec07d92a1277a0662bcfd3951b1133e61c7839519f15e761c7835eae530e2c5874f0dae522d842d28b568a633c34298579b96ce47b62cc8b5e9f8747b48de8fc2af330c7c9b2579780a204c2684cd5f07323422bcac395071e340abc9c7c711091f9e2c99422821f043c08886b4813b496c04e83f924b112662c494a6813b496c92c922b20d6498425a80db093212243f3809caf234a840cc578f9fda035c842531da72a0e3c98e578d870a180c35c86550996188c2009517092527261c789c90b4226fa4d7c9f927a626bab95d72b2bc9) (ReplayFast.packedGroup 6 0xe2435b88b3071b226c85892b3114104f609d88d3018e02e42e988e5114e14cc3d989bd29f2218443581fb116622b43dc87e50e324e542a3806300c23e74909914b23522194128838d07a104ee09d813d0dbe151a40fc0df10de00cc87647658c1252b23a8c5910e4f0e0ca1141e386560d5209ec8d311ca60f42e9413ba32e032c06385bd11a60194031806111d61bcc39386bd03c652fc42f929d118e168438892852426452c84a813d059a147cc268101036a04ec103876483c7078c393c8eb00e61c9c3758a588e4f234c2d08ef687431acc1b941fda4c6146c92b4073b08a01cc0f188e483ab519cbd840e98d5a1aac0ae94c906fe5252039c0e91dee03a403981d514b101ce0ea80e911a62a3436c80730dae2a2c3558351134e234c2cc8a6d0b2e0324063806500c601841d0913923ea0cb440f83c12992249c0fe919a8743018c0308521129a44c20efc06500c24954290913a83ab610c469417d91a627e42e986d113fa16844f440e980e622cc0ea88d330b2234c07485790b222254b1b88c081d31aec46986e510c21f340ea85970d5615c40a580e903b6077c1d0817d07f30e2cc2a43a180e6075435585970ae2052c07488d303b6077c19586df0192031c1a9889529920f04456838b103d077e46985970d761b9443087cd0f72077c2d083a1114d077e355899307f261540be40e983aa165c46986bb0dca21ac3f2807307a603a42c3858503be1c9c4c983f98d560fe41c7817c8e4f234c0ea85a10d761b9443087b91312165c1d0c6d9125a1d444a941df83aa234c03980e90b0e160c35d86e510d61f941e98861103a165c35686ab071605f40ef890c82fb244ca6489be81d31aec46986e510d61f941eb8869105e1764074805507a60b0c0dc84b10d56165c43087750f9a22343fc873b0ae2052c0c8805f0e4e0e840fe888f292205f401c84a100de3afca4b43a18d761b9443587e507a60e242cb879d0d56165ca6486bb11a61b9443587e507a60f5c16181b9096203a402a88610eea1f3444680b50fae1ee41d095f1071627621d0c6ab0b2e532416181b913920e843a8939525925262447c3890b2e1e7449685a112252236a49888c909b1ab435585710e0a0dca40fc06500c244dc29092408ec3161441847518d421aaca64859113b25ebc95989788e3321ac3f28869105e07742eb865781d20f5a27ec10109fa149a0efc389071626e41bf8373029605749e18a2c83ab077c38488d300e61aec35580cb018e22cc372887f10d20e3c41788ad301e225446385bd03aa532446641df83be231a1fcc6d914b9077e0ef86d911d5077e1fc88eb0d76234c36f80730dca21a4417885f0f860d4c35680650dae22cc46f88a703be603c18387150e322254ab9811f0c5e22b41c5982f249618c4920462f8b225b4a26ac15d096b0dfc1b9400b897607fc00543f980e6031c36f80cb0b6e23ac36b86d906a6077e032806300c23d0c89e925723f6147c46f88a70c5e59d20eac6bb0d521b9452988610cbe207494981af890e193a039c8d3308e616c039413d80c60184909832d229501ce06580c700e616f44d2984711d604f436d86df00ca018c2a39213250a613446f413d8dbe1b7403280632c76294a039c9a5308e234c06580c703c601cc2db8715027a1aec3728869105e4ce42c38585120904f635094b280e7611c46981e3134a1a8435581d500e604f42c8983a827b01cc35580c70172006c00781650ae21c1405286bb0db21b94430880b027a264cacc88f72aea263209ec3071efe55cc10f88f1044a5ef44b1812511e501ce35d86d70db21b94434882f10be1f0c43083cd0f3a0e2438b84d50ba21754073875100e620743e686a9132625f4949942d090e09d432b407383221bd440a87c3103a1f343dc8055060e0cbc198807314ae274427c929327861f749ca942d0a4a081c1fc84b5007a0b1c0d740738496207c0d4881d0f7201cc39d873f0ec21e0c0ef90eb02e24f0c09e481f80ca017c7f086311fe11d464cc8a69060e250419744d58af6161450941d58dae2694c2386bb0d5a234cb0e814b03aa13540f18a2d103e28a226ac06500be160c29c86e510c2217c434880b103a2054417884d0ba2291c53484d309e64bbc999841108fe280a0ead61d0db2269446998470d761aac44794c90af215940f186e510c221a43dc880b105e24942e881d50ea2264cc2e891283ab175448681d509a91d4600780b9014a49749778125120a127c24a907e89ab17442ea80e7001e02e4052806300be2244486898d141643ac0bb84d51efe41343a88f78934b234cc23985730a5249636c86d7134a1aaca648925147a617609290ea911f1a84507488d911a5334a64888eb0af615cc2dc533118d615e36c86bb0dca21843dc9857114e28ec87558578706615cc2cc8c70b322332c2bc6a12a2d61561848360b0a760f446958518cb253a2accc6d90d560c244be94c911ee56644c6494184962502c27c4f30a4961363188a52b097037c0ef9849a71a01bac23c8e5308b234c2e998438da260f2c20c591284560fe22a927ab07b23ac2d088c6b07760ec2b84a8d951a168452c583b818e006c507870707060592c1cd2d3085960de2c58514b06b019403191f50a4247eac19c6f706121cc2c18cfb50c623f22000c521000160be187838b065d60b63359828b057))))) (q (q (q (ReplayFast.packedGroup 6 0x214166832d054e444c075907b0ec6135c0b99006854f49ac05d97e927524784bee82a72442099c9ad57e99166029abdcd79b0d1101fe07a807eaf3703d403e57998d0219b434488b70b564f8cbcc86472f215e66bd58428af23256c21450b78aba269280fd5512952407c85b8262a03f1adc36a86ed04ba085c00a94368ba7285c85a866b203e595434085970bc2174ab14c1252c524c6abb1c58b0b1a38c2b2bc3892cad5c963f293b8a5131b04944571d812a04940c1530789e614bc2885137824a44da78bd299260e4a5a514cf17145150fe045808f287d235e46b92acadb703140608091011a5fa2b69c291051e4312b5ac37b2ea14c3e9878558ac63161cb18515187020dec377502da05a45440ba90acad5f3ea434456ad83b65ad2b2dc3152ea140be047808d062a4b82810c175205d282e8108a0aac774d840a9562d8186030437783c0ac3b0e6443b55bb8122023c32a5599818a03042de5593811e0234821c37b06e919c636b8671208555d611595bb273d55ce1be82a705ae0ddc0e280d2aabb1bf48545503aa0616042be8bb6aa072eec2c58d7e9b2b540c6ca85871775540e2c0857b177953e6301802905060c74a56942f25c2132c0b18492a9df023c048942ea9bb0a0c1be87b50576526607780a4a92b0e3cbb197b0a91b0c340908324a8df161c418546785ca1942a15c0f30ead50965758125152d4fce26793f4a7d708343f953dd906e3df67be869b0c394dc632c8926a68739d41158c7aa667305c1158b8e98531b0c9c296488b8b30a42e28ce6a62b1a6c19153038d7239bc1158c74a5f305747cd52dba7e608f2909c6b716ba2d1c91585290a722d5cbc888c7242543b632d90eca50b0a0c531526388ce3d6a92bc5fb2cc949563519802a4971b0c0f65245845a2dca915c11f0e021c0cb6d8f88a4271c04a6e51f9a1461a028fac4eb0d1147c65518125168d475ebdc85b69e1b3c34bcd8b6ea353182432851a384564f4a8cec6cd2e49407e3358681203e1a0a8cdc92d232f44643415165a3fa44fc1969248a2b707040dd961ca2af0e2c94b83d104ea58b28a5c09f057944de2c5931aa25f0c24a1550ed845a249a85cd4ef267542de00a9424a15f0b8419c8276a15308ac49350a389a26052850c3990d864c54aae939ea13313442649230a0b7071c82d5095a12a540c7d95095a12a09a413391c6a12b46dc13591f0a11b00ac011801d002a0dfc7095037a31e46dc8978fb31f32475a819c6bd0cb65aba80fd655288a4c4280bc59d2b111d6e08081a90eb5401e3c081e0a003163c2c981669fef1c1415c4ff1a5de13cc9814fe187320c3c1af4ebfacb60dda4ecc6092ff1272675f89c913b13e7602493dc9ef319a49184f43811e0b7c9c84ef78e061c040ce4ebf82ee2762546c17702e2405a545cdf31ad20e646894a6d8d9a092cc1744c18982112a534d1cf245609948fe4a5db0261c8246bd46711ad29662c5883094af421424d927c947b28f40ba8171206d28f680f817722b5282e50590009407280c7fb4a2d802e01e2514d007215205cc85e4a13a14205cc85b4a0ba17205cc8514a03a13205cc85749d9a06605c480d49d188a6142c5ea49c982ea455a159c22b044a327206cc0d9218a45940d382b2937f09a4827434184c209741a093469373180cbf393ea934f0e0c0cf421b84360a224d2c4c90f3d266610d92f887b70f6c38349938c06263633f8650888b119c2224361861e0d824c4c087010a40624bec02b00525e6216dc0f728dd096e1c287e6842b085416d825a92f3098406681468087010c0984963898e101c22649538b422c5c0ed8aa2929b2c8c5b781db155d250625e84b30ba10cce02c805b066524ce2c785a90ae124b61718260924f249c34691a2924f5ab43714925824a162cae642f181c20bc4038491385c6206a486c4ad09b90966300958f13224d3c02996c304b208da482c533291923de279852f2b261442479c4c9092523c6304863c91d75694336864e91bf12442b748db8cbe527a466c37b06ea0fbc0dd939091670e049b848ad80a646e2450c52f304e52fa44ac6c925b5223631892588fef4d1c12f42b7811e022c15b89328e33085c226971d00560d0412f438d81e617da10ec289043a193a0fec5c9035a4d0a0f1c6030ca1077e3358682827b19ac32840b990161fda039c8c7027601cc50b88d3111a1c640f188d3027a2394446830700e61b3c19580cb018e02e403281fb06a622cc8ce81df03fa076c2db9573112a0e3408f906c83c7234c09e888d0e3201cc09d8063071a0ea40f18891a3f20cb4922488d8a66239238cc073027a0cac0308355227501ce09e813b0a8e01cc2e985970e42234c2cc832b119a465c38c87511119223e43287dc911b230451d958c90cb55a492e471991a6166446680c9018e02e4032806103f622cc1e0906d112a28ec0ed90b90a42423209ec13d0b2e04ec45385d311a653e41c6c8e5071a22b209ec8d3027601cc45394f9115a04f41c686eb11c90e3618486f70a661b043d988610f72202c9ca88c1043e160c27988b125de215430b84110bf2189c46d413d91a604ec453813d0b32233438c854729f222b44de88b328720e241e987df0f721f7451d859107191c6645389bd1166234c2cc88cd03b622542c887190a8d0e3635b838c8e3353e445689bd2872) (ReplayFast.packedGroup 6 0xe1404f81a29adf56e4a8c96c49acb35947ec845924f1359622884551fc9356e29e8b4a9ab32b6c68dc65d167d345632d8659199533ce32c8ad297bf379c29c8dcc939327247fd4bc598fa0e3c6204b2b84d6479a545ca8b1b560e2c6ab4acb9aaa37bc1c58da6956f295c68883991acd295e1ca838f19fd27465458395071e34024dfc5e52e522c8a4d2cda9155917962f28af8930334546ac490da5323552478cd0f07323592455d5bd16a521ee56a81251529055e2c88156908b3ffc883449b908a445c24d9004908b127c24a9002900b039496447fb8cd21a023f9c4cf0fe618e4015844c81d704040754133809204ca244c495108a20143fd848890db014c218405180a204ca422c49512191d2e35b874a8f232af40928a928f171ae435b878b260614bc754822b19151e2e35c86b70a5614cc9a14769899e11323a7c52f1c1d13763a784dc8eab1adc17e874b86b23d123a4c6d30e8b19a447845f7a39e47f41338fce81b3446410a89d880ff419c4df8f7a806b174c35b803501b24aec03f45e59d6a2b92291d7150471135e1c7839519f90f3e5608ab703b62a4a156c5bb2db6034a06cc03501b21bac2e985e100fd081e8788f9304d2439a09fc11902c9036601a84c3116e174c35686a90da61b54455807f03fe50c427685e50bc2522c0e681c70b56036432a8379134a124c014801724a604c40cc8079027e282c51480792f020f3c1038fe71f25036601a85d300fe178495f86a903fe13b406c83e31f5504fe2918e991539036601a86a903fe174c03f82ad0daa1b4c94a88ab116e522c2d581c7039a072c2f085e52862134c09f819901b2087ca54842909ae148c7f58aa9153a2a7c5558a571301148e54e851f954214b455144d7885228a45058ffd079e3fd4501851b065a2bb21e7ca3d0a16114c59340d9915600d445b85d300fe1aa40ff948b038e04fc2f282ad03321a0c325865f0daa1b4c94a82750b5607340e585e109da1704a1886bb0e0a165c35b80d925d20aa450783cf14522a6c557972d152d0f3e0cc8feb2f025dfc38688830eea202c26b8ffd072a0f3c5758ae92e3a2b2a26bca9d153e2a84b7b8aa2879f0e541e78ae915de4aa456540d9a95210a403e80d8855b494c156801505120dfc83140d989ae147c81b80d88a3f06648c39189215a40b44e840d9a38646fc820849b01b1135e8958a29238a462c8e991b322d2039443d446b9a7236241c58dd0859b364c6a1838b1bb904fe01a85d300fe178495f813f08d50a9e6108c5684ab197414f41ffafce19bc341407f89865c3c2de4035916e1a0433693cb0d1201fc37588ab2a7e1b5435692bf006a174c15381ff25fa0bf41ee8301038e416c16692cb30820952166c7e704ab04bc0548b35153a081e7fe8afd07322b9a0ffc6b7054e1c1c2bc86890d0201fc37586d50d761ab401a866d0cbe0b9c2cb85d324fe081c2c787e70b7e071c82d825503fe346c6b78bdf1c3a0e2c0a6917a84ab36e46d98d5b178a36d40a69530840f1adc153870700fe1bac36a86bb0d521ab401a86810cda197c34482e70b2e174c96585bd0aba416c32a82552a7252a410342a7916e1a0433693cb0d1201fc37588ab2a7e4afc36a86bb0d521ab435580350cbe0b9c2cb85d30d6e1c141f185f710da4b2c2de81c70aea192c4ad837904aa081e10387df11061c3468d8db91cfa35ba12ac6f30dee35ba103c80b1bea095410381ff1c4a053c6ff41ff8e1a07fcb928888840f36c4a29820683ff33ccab68d5a80ff00d434086690cbe1a24173859700fe51742a285db059a1bcc153870d1106222441b87e503fe135c99a86b716622cbc5888ab92772448457e94bb15a1135e2cb870d110a1bcc5988b27165e2b9c27985fb108907fe7008e0f03fe16246fc42cd8ba62cd2153c6c71c21095e32c8b2484ab37ec0a78e1e840f36cc6d78db72c2636c20ffcdf9029f1964418407f8d02135c2088529006a19a432f85970ba61514bcc8b31164e2cd45948b2b0d9601fa09fc383025d01fe386950b1f9500d6344914700fe04fc0a786810cd250c4153803508b23e7a0a7c681228e135c33693cb116e174c0e5917d01a504fe45b86810d1219a4a1882a7228e135c01a8459027e3f4c8898784827f1a043349431054e00d422c91470d124f2c09f832d203e3efa09fc6890d0219a4a1882a7116e19b49e5914709ae54fc01a84591f5a06a40738ecb095e0174173901f1f7e0b3409f8fa5038e034c9f180ef1ef6401c04180510eaa3e4c3b1886e827f0b3402e8085027e1d5421c851f0a461e2c12a825703fe081c3c88272806b22dc340866d27961a24334914709ae54fc7f491a701be48849638785034a072c0e3926d229246043a2936d25ae1cfc04b9083009a5fa49d491e3006a407c90840978212037c0188173029e025c14593db27691d16195832d233648420a7c1090e921d143a587630ed21e0c9b693d9029d4886344914722270bfc889517da7e25e642de51478d0219a4a1882a72f72224c93d84551fd1224e22c84511fb50a9e45b86810cda1a24bdc8fe31126135c15393e32227401c02994a90851401e214934d2951135e008802529de10ba153d2832f723f8c07188930d0219a49e58689039607340e081c7228e49ac8be901f241a0b3419682a704a2014c8f042a781c6069493591a50212)) (q (ReplayFast.packedGroup 6 0x19424189deab832e7c0928cf697a72f0c0928d888fd72e843f5400382ea000a5d0d5c117a60e645d05605824a2d22ae7cb51024a2ab2ae0c38f07162ec2ad1c1db2f61556694e9544aa8335c429c8d76aa7b39345f6824f1c69548e54c950d824a2c02a85d50d0eed541e94a826305c6078aa6bc335078552d60b897b0a92355a41935477871e21fa565ce772c86305a55bcab71595514e7bc87690c9d510e1cc87109a871b0c35e8d42a75319649d4538f81f64e3a1cfc1b9073d07f601b81fca8831b1cb34535987065b1a9a1c3832b453a5e74b87c8a657162ca5a53258b0e5242001c1b1000538062578e00a4e70aac99544ad812212b20cdc2fd03353a563848e948033009400c47598dbe1d624c4c083131105b60e1816ca45303c4a404767a4521d9a6b5d5891ad541962649064a4e30dfcbe151478dea5d0a8a0c58b2c4943762c590dc9fbf0e04c024fdd8cb25c6a7ebc65b22813f5632d95c09d2f507cba047f58b064c9200cc01100311d6635e8e968e870e04bde4673a6865dda220c57d2ab1093e2c5963684931644b1e418581da5202036c0ed0309016e2b59146800f148402d80070882092c1279358800f1fd40038743049201b202cc059036a1d621cfc2d1073d110e272867308863bd26b2cfd51aca116c22b84531fad3f567ef8fd508c211747ee4fd5a4e2118c7ea4fdf9fbe49caa0ac2e104c142e62c2841f0a7242e2a00c8370b0a26dc32c869310614fce27886af2a0d4f863e3832e91af168446b45698d661aacb668569241118fe12e955130111116222863ea7bf0c048fa53db8b425872416c82d0f650fce17e83f32f794f6636995c727be563c1719128a7ab1214a0e848291af076c46b53d1a24259dc9dd5103a93e22cc2699102a76b047cb9853a98b1259ca8cec5fb23394e3e2628afaa5a717ec32c92d3136d4e36125920ca50316244504fdf9fbe4a02889c38122254e1e09298368a1b1434104536d9ba204945e9535ba54a034c2d98a5ca54b16c433d42a1812a163495282a0a46319e4918431f86fe610208ac115063d4d362a384e90a914d0e9a185352ef54d0e593852f165147e68fc86888a6314c4b828b4a8f33021c3cc530da90a40e2981c0f903f54ba6b309514a5af0b8413152d18bf63a0a95dc4f9092e12742a9930d25dd0fb61f68720a5571b0c9d152798456186a936c6f7061e2152421c8432339186e42986ff0fb61f0430d51018cb608b441b87b90c374c5430d50ef8bf21a34abc8650a17b4f44a5f50a38b06573a849c5330f653e862958fd898bb0e3c38845bfa5fa2eca1f9c23927aa08f218cd4030ca903fe26882e5039a1c6c8498fa1011a16fc1c181a3021a428c18c92fd07e6522c02180fe87e71344172871b212607347d085bf0706068c8518319217a02341f992fd0d721adc086938f02ba0f2c19c979700864ef407f84eb212a15347068c5d1ead42f684992fb0b7d428e2df82e5039a1c6c8498fa10706068c007810d026116fe17281cd0e36424c7d084d1078e05742df4fa1833e269c7d050938b22164c81e43198e36073417284d10f0a54a40469449134e287c2c8938e862f1ac418c83172dfd1a7e2fd86cb0d3d3e6618497749f231afc9c343ed87da0fac851871e98c7440487790931f2242f47cc90e498bf05940b581c70add317662e8c6b18be317420c8c6298bb317462f5221955604945a7521b81da02a2908c58b28ed474e30191c7af961892892c66b2249110625c85210881384625f849283fb11840fe938d1c2147160cf804903390686027804b0341186641986930c31470e1be828329f246c4b0251bf80924f82685ccf91a1546ee32e865919c546ce722865d19c9469e265879ea31716ac0ab505f8456417c194518986de0d728c3d7270c3546062da81cd0f9145f6141837d057545eebea94a8a2d345a48c791e90b96478a8b4d16922f6099c8ca85cb242d45ee7d685cb1fdd45a6a0a9210859f3de44ec92bd059d45363348764a2930bf434450678cde5102741c41f0859292e34992aa948f5a5c36086bf148e3a0c525981ea0bf55bc30e47ef8fde0dc2095c029002e04aa148c091099254f2146c29120ce4124146905e9e173c2c5b68b510a562d728a3c1c72e453c2e785973916953c2e29c8f0aa2572cdc59e85391685445eb898650a2270bf41f54fdf9aca117c7ef50638daa094c1a34db180c636c2400c65d1001410614c9401064540de27c9756a05b4b44b5b4fab86fe3eaa80fc287123a5172803d215065a4532802c215257a18fa801c65f30513ffe07287ae9ff70cc428c88569feb14bc7ec4fe5814e06627ecc4f3083e16242874faba9921fc482d96e680ef01dc9f686889f4b07342de4f9f850619526e3c6f52e0d2bee1729540937f4bec18145e58bca26fc1ca839915f52ece1c183ee8aa315445d942919b8e486c14891c69b8f0a5414791ba9b6f0714c05400181be00026d8c20d1b6d171e29985391b8d138623185c709c236c275ac047258112b626582d91b71122625684889cfb1c6c9f84e258c56258a70fc7172d9d387638e86a90c9d10fe318843e9c23037c0374e0f81ee01f2700c451288537ee27485f488db11b49664df981f24fd26eec2e327e536e602f80f501a536de9b295229b6706fc0f94db181c601c23d0c2cb0f4136bea6b98549b27) (ReplayFast.packedGroup 6 0x31c6da86fb0d161be40ef86810ba60b9c2698e1b1c1614cca5592f70fca165cb1383d0825b19ac09686a90d5a01cc0e980cd01a20ee4142952f00521fba0e9c00f04761bd450383e30e4616bc06980d5025a1b5c22580730d5252b465d8e190db2346435085c1018e36d45028a012ffe04f4a45974317b24a54a9f80ef18c2092c7988f271e0e3c8c7678f290976074c168809509bd0f8e007823b0dea01cc50383bb01a613b4340423b80e604b435494ad018e02fc18188ea825b01ccbad9817001e1bd40638db5140e01cc34b868b0cd6526cc0f8c6107120edc1dd8e191a32034c1259743065e0b9c99340c98c1623ca063c0730752526c00780c7019216b42d780730752564c1bd86ad2e3a0a1406981f125fd0326063807301921ab435487152412032e02d864e8193528403940c780e60ea43ce409bad9a1aac1d4872306f645142c7864b0add01ce37b8afc80cb0f846d940638a42026a030c3830fcd002e1fa800a801f003c44d405f8cb2149202ac21f2179007e1c1937e803b0f8ca72400f801e22da00dc49725ed003e039805509d24524007801d003608dca54401b8036017c27480c90bb6164c2c7875d018e4004007801f0862007411d801b025a032c249806500c228ec4b8908f219a432c86890cf212e402486a849f0aa1017e274805500ca018c02f801f001e007411b94130bee11fc1f194e50861222e37a93a290df436c7c28267218920b62a0932c8f07163c3834781a31e3eb413391948efb28dc0bb807e80ab01cc45b80550a8222323b3c37f2b291d8e1c484d480ab0d6402a473f87165ff494b473d833a494c0cc4725870a0ad2292c6f530490fee299882c83c30c1cb21417d8bf6417a093c65921710326032805f090502ce32c85fb3071015646088b7019205f444880730246049c092844f00c601842e087670a52239446386c10f6613cc43587e500aa165c1fd8725016660d489840b380de1cfc3c1888b00ca018429280b30972078489c88bb07a51c9606f80e127911496037873f0e7a1e0c9a983d3035a07821fdc06500c2017c7cb85211f91015629487b310d61f9442f88150d82222c2e0806300be1494293805507a60f440d480e503c21e043be873d0ec601bc4378ec11f6a3dfcb3a83fb0e49015644585c100c6018402f8055071206d445d83451f6a60d445385e30bc20e448c991f701be12bc9b447678b82113c4728767118d22ee031806107120cb41a288a68ecf018402f86c10a5e1ecc89d8fcd10d61f943b381a901be61240f0476780c6018402f93c907a60b9c1c487669123032400d800f112222ec46381310a5e43ea45dc0c911c9224629488e52b9a162445d488d80ca017cbb74191912244ea09dc549249d032609a813b0192031c4a583c90322277c4c3413b8de2252c09d417d911a27dc469941f13fa05f4007801d047a26444f289e113d2104494048d391a6018c02f85f712692236469898300ca018c446498380c2234c031916507120d144fc8982a2cb197c335817d078a27f24fcc8cb1269277e031806122c905f64ef89f911a61bc40be86ec91a7584cae188d2ac27170403955c386b2277c274805f0a82584aa67c1eb2f11467e35991a521770a1c1bb4f8da99e534a449c8931fd260fc941421b8c9e195416f821a91273e344498fe2a077586419286970d3a570a313c6eb0d52189a303c607041a18927e7c3b729353376baa8cdd0a5e3342000d26724b212e492c919f24c244fc0008fce82eb40ec0ba8173217540ee804817120752ffe6038bff0b4a304aaa1c08d2a8551ee38085eea34341ac0bb919e80f302dc03c5143a0ea4684a3d9142af87025480452878e3a0f2a6edd27d250e11449454dcfaef2376c2968dcea047020c0449022af7b1ad4bd3c567099210326a1c6c11a855e6604380830112415a8d6c6b5234b140427f802c98ff14bc29c8c7ea07346b48d28631232904460889038aef71c842f8938f0bdd5dde81c80510c4d5dd67cf84cb29595d5e025823cae8713b434257418cb23e626d6c6f30dee36b2b9cc659294d5cc610282c704f15ca630682810ca15c9e1be972585060ae2a3ec58b024a591a3f7c7ef06f138060b18ba18a02047204dce0128fa026a09fc1c506da04fa3f5c7eb17422f0a30ec5fb04561872b38d6711d555c761d4971b86f60dc294fd299253e5792a7ac6f329e9449e0d681b7224d49a62c68b36911b49a444691fcae0f134434256ff891e5bfab69d6d320110cf6bd3833cae0b1abc32756ff8b1e169c2b956e78786490ab6dc19903461644be856cfac320c9282ac08701064152a5ed4bd05622472b63c28303c5461e32d82eb044e461a31ec6ad0d6218f2664ccc91ca219746764cc98cb6196466456a98cb633ca84cc22b2d523dda232d0990b6d02e629692f1017211929afc9b70bf64d7a4dbc5fb136d51de36c85a90e4140d61c28aac924719acb2a4909924619644844a7b953e1964554459b9a2219646834361871e4e9a080c59d28ed00161c5830f2532553481a886110d606b408080050f9a1f943b1929706c20f443c08087057e05c453d80e51f4e166c0f05697a85e078cb39c4cb092559a61879643864a4e6e3e0886b273558f617283c6a74f0f4c9d3939ea97b52f4311563797a60ca2b12c27513b152f6a5e82350c51587615896feac27))) (q (q (ReplayFast.packedGroup 6 0x372a5f9d60917e51da63b48680a5af2aac0ed8b6aa58f1974a79529b838a58f2948d41905713bb635897150c493856c1491491c2a444a1a0c2d506810efe36c83bf1dd94a06a5f886b0fca21843e6838f217a5fd49dc5271823e419a933c589168147e62c48be89cbf14e472f51f789861a02833d0670ecd46e65b4853916991d8632c8760a35f36cc34051ad898a19fc2758e2307dd46962c68e2ea33f004c0535195af5e32128c9d6711d35087610e8652933b26744d3518f8d5e15ba634c5830b1231a28c0c0bb017e16ea8b2c0bb2df50fce1c083f2a28b19a4c14513f8db60b3a89dc3bf077a44c289cc9830d1144c627284eb01a543eebb9888298e331c42998c74a1df0ef406950db87660ed406950d5926a1a02868c5bd038e15d2867c2b52eae0ae2866c4e701a543163aa97dca173179c34050978d7a15ec2ce92f6a11f2d7c2998b6ea0cf52c483642a18cba0a8226fc58f09bd407e2c593449fb3162c2be8c089f9b4e54a8c93b88f67169427c852f0afa15543d94fc98b4e123c2b74fb584a60d2a7d6c3b70ecd3e761c489049f2f1bcc9a54f8d89e60494a4885109f0b076c7b7c5a107f53dae1be942896573fb4c038b2b274a48ea7b2c3072d7938162be84f52e6e1f723a7c74f1c09031e0638e089ec317cc9a685f09eb31674a634f4d842a17327a1c1ef17653cce13a90ee97af04947af4bd597ae2f52794c5d31e513cc63dc97ae81931b44335949b2caa073433590b52936032416e840c819719aca4d879d0d5a1aa40658372900722cc335879d1006527a795c5a90f393ca67948b3288cb27748c084649e532cbc793c25721522ae2791c6d91f9d3c6e335874c82ff05fc2ac4f07871250b21b4d49b0e3a0da406441799eea05e453a4063a4b241ac9339261227e018c92842f582aa0bd2781c3ad2c5a28ea77bd7d125423bb62d787209d9f4a844d34ec1838a5b9275dc6d129353a0e0928a9c97af2f742978bd6813716a404d4797844e4484175883f0f2e4a42007c00f233d388e00795429c3b003c8d64e1b801e469270cc00f29790cf6007833c9c2f003cb0e4e15801e4e3a709c00f26b50fb600783ec9c17003c8fc4319801e0c626dac00f203d0c5e00783168523003c14845bf801e16fa6d9c00f20cd34660079374915b003c4564afb801e2bea65dc00f2ae5318600791ae855b003c1564a5d801e29724dcc00f13712f6e0078f4297b3003c70942f5801e0bd251dc00f3025281e007981a940b003c9c84a01801e52e2466c00f119927f6007927093f3003c8dc43a5801e0e920f3c00f03cd27de00796dc93d3003cb71491d801e24724d5c00f1355279600793e493c3003ca9449df801e54d24c3c00f2651260e00793e292e3003ca43493f801e522a3c2c00f0f0924d6007944491cb003c9fc48df801e4bf2469c00f258d034e00780d2805b003c01648d1801e4a6a460c66b05062302463c66b295a0a0c35886a928b64b8402d871c892b125497b48c181921c7244dc65b113522ee2d49614916f107c59248a78aa252b244dc22d28f9211e40893068fdf003c1c185910cd642d438386a10d464a94a4d871d0c9e604c2b5830103d63bdca6789a71f3a1a12347c3830b221a3c38347c98cd61e7438e86ab0d521b642b8952102791a3e00795770b521a94350918b03cd19c633585a903a622343ce86ab0db204f4a90893282d305a42b9442d8b12107c093868d0d1e20f42164645a7524cea2d8c22b0bf60c1cb3295be896f121c7bc448b8c2e572a21fc6090c8910360079817291657821b4c2dd043a0da44cc40c9a8b6032409e43f5801e19ac34081df216a387432794450d52526a1b5c671257a48c21b4c6ab081a5e9c33d410386fa3e32005c6f300162cd206ac2832d263e7a055c0ab11a2012c31440c78a5e3852005c5d3001501ce1bf95168017002c301866b12b65342005c7ef1c1a150c005811f08523d64b58803f9c0e5d74711400b8fde031c03986f500161c14214803f0abe15742a18e0d2d723d947ac83f70cd63de4a2d8f6f28624a5425b8f611e56122c9f3843e807f1fbc706800b00e658544ee80c708521fbc37b86f50cd61c7470e85430d5254042b28eed1eb23dac7b7813d1ec23c0c25e929507ea040c0d98f2b087e4fa40a9400b8fde38343f7807306d2150c7768ebb0e0e52ec00587c906ce2762005c66b1ede42d406385b30b6201cc37994311ec212ec0058015005e00fca2d8f33027a15ac16586b108520de478186671eb20edc96b8103108e0fd449f8f2a807f003c25d805d0dee1bd4142836b06ce034c7818f4d01aa02140d8810305a258ec05a400b80e60dfc5ed866b1ede3aec01f86b10d521834a1b949b047e3d641db92d71e363cac115800a807f003c3358f6f09760174039837f17b642d409e8287050a0dac1b38429047e034c7818f4d1eb23c6c06a80850362040c168803f07ea088c9b54369818e01cc33587230e3a1aac350857106d21c1a448c00f234a237c01647ef818e1fbc446c58f0b521abc354856f0c8e074a3f7c0c700e61d962c785a90cd61c8c09e81d306ce569a3aec37f29c51c56991980f0712165c3ce45db8c0604f21f1ca9d07c62c422a8c00f2805137e00785a92aee5dec0e943e383b62cb211dc6790ec9074e2d4871c825b3a0caec8fd8818f1bd4335812d1c2e) (ReplayFast.packedGroup 6 0x430a792d3651e494b4e2c692d284a7094c1b9559d9b66194268acd152b3937deaf78df70ae123ce47984930e46033c519562785ca0b743284e8f8d821afc74756118d1a580a6ead6110b1616046674d8d9baa14bc29c8d8c8edf19ac0ef86812fc200ac70843698cd60da2084c1a7021205443b79730ac232e4c2be8b9699f316246c048f18cb21bfa26bccf909ae23c2afbc6590cb6330aacece530cba33ba752c6f30dea3a92aa1d1bb1c8554ee32c865b1959549e2c49610a317462c06943c986e20f241b881c506ed098e0688262a7834f0455654f3aa764f862608680a69719745f3411d82be047245bcb27116e2cba941d28307320e546ae528399ea0e3c683527b9c3615c26d0c15d0b2213fc24885749ac30344afb4d4faab22022284c85329e6555c3ed850899f336846f5838b1a9d0b3667c82cc9a171b2438793e1110933e6685839919f23582736c6f32df1376e37986f51cd9115e9cc934a88a7376c229927b08ae49d2684cd090cb2196c65e445388ba114c9414ed3aa4e550c73a4d0999a61974717446b88d634241c7839519ed32a637986f71da62f0e5e18d7b012a32a2aa1c419083a3942a93c41b083a38caa13c65b1a3548b62c18aa0a43f27243f5428fa43e48b41479072a7832db40ed8b20a74b38fc68f83951b7911f6226847ca6ab1bd437b8d96a5174f04751527d8dee369a91dd6ed0dc9488e73784191c91483e20d841d1979460e20d841d1c593ef6574824b16813eee7dd8fbca20b3dcc22d8a0a9f8702547e1508595320e645574fe790a2509c2314e999fce3a62001d23b2306488c937911f000642123bec77d040d3fb65619543158d3fa61258aaa908b126c42291049f033e041328f8288c73fb4231846108ba3fa2231cfdb08c649ea905c029085d46aeb6d83ee9fdb49f4945845f1fd926964d28aae9e9b19a47bc8f4d13b110fe334843ea00f49bc80391aa84a7094c1a24e159c2a55f2901d3552aa20faa7dccb5d16ca16945bd43f180660fc27dbcfb908a63eda7ddd20b1f761184901520b88c611747db5205a4164814228920ea51b28a49468aa3154a169455751fba74a549c1f746398c7254ea89ec1f114013856a7f8e149f7b3ef4902845f241d07d60fa8fbc865b491c89e832d23f507d69028455241500ce05e80cd03e900c6019803120113f9e7f3959cac3b0e6458140b9883202e2b0cc59129c9137e36c84deac2735cc2cc8d76ac132e4c2c68cbcabfb1b640e954b59fb2399c2c08bf489636004a5a87dc81c712c407155f58b162eb2af0cd330b123492697d76d1a5d33f667b8cfd19fe10b467a4a8b95164e8230cc6e310c2218c41b8618ab871a6428946458a5e191215dc08f01160aea5ebc30717ad452ea1f89832296034aadfc21f22ad56de74d8581181d569e2c48cc2ab2b16146b8559389f259923a7d3c90e9d04e61c98139066155ce1159648aa872af43228abaaa7f56dc58a54cfa23224b4342515384d2454a9f4c65d0b1210649f44e099e523822696c58b1a593c0e55495fd163922361d48f02885b14e42164765911a1d92811c381299d292e3458a4a827f1ab409f475d8b221d7206ac37d01a93fee0429022800f12e400341b18d8e3fea04bc1b1012d4aee2c59628a0c70d3483148cdab2623321eac58707a920062bf92ba89c3163440040e381c6138265dc08b197518fe16a863e9b6b023c6da4a4b8df2292aa9ac65b2e5d26e6a7789b897b35b845ec4bf3837625c25f7cbf30a722fbaa99cb010a5e2c0aa97c4192dee3f2c7405529ad4e5a6a09fc6b3027e24caa90c41d08362cdaa8cc535162d031e06385350a76398a4efc57b0b0e30221dcc3bb0772277a4d3c1ef0b2648bc08689a6a9c70dfc0d151f98b124d6a634cc6918ea161463248d1805610244684d2d8b122a7a545cd2d151634c2696c5390a6634b25fbcbf72ec647e2983c125260d531e183941ea97b1b043618d3ea3272dd45798395163924d649a871ca2a70b04178417382e6035a810d5f5232535462a393529a7b1b0c35f8d50951b4e54b248cfe951714bc69e49d193a22a2a501ca03151a40848a954b9acf238bc2bf8e66a71f360c2c48d78a34b4e3c8d254b1ae8a5d1a8d2d1a517e92fdebb18bf6a95739ec29c8eae9c030c7470054a19a56162469c54919ca6162473b548ba916348c2c48d30a91716142c18d1ca90f0d541f5547d817a02ec05f81eb079616faa22d44517f616245f654458b16163471a4bc99792162c2c48bc6a71f162c2c48be69447288c5744c7fa71e162c63f5437860e049420f96cea8531974a995291a5220ad2a0fc58b024a55aaa01c0ed057104fe2d4813f0e414fe607882b8a7d34a64b7753e78f6e1f0c97953e59efe30ea697cd2f0afe347294cc6950a1d11162228680908f607409288470f7d3ffe94c886b0fca4a7c25e95f12ed206b47ff53e383ca22ca9e4c53b16994a069408c9ca6ef012c02781a28cef4ddca5543bd877a19dc3a647398b0a1ce4a2052fb8b264bea9c8ce1b0add4e3e632858d170931fe2c48b8298e331fc63843d987b21c1a9bfc4e90ff54dd61f385f2839313b427381c8a6b714e4b375117aaa6445a9a9c7692c1d4cee267960ea6530974b8996a2a64f0f7434452ff84ba5c4c4a852fd817a0292970c6f71b1137566be85331b01171e2e38dd50a5e)) (q (ReplayFast.packedGroup 6 0x2f5c61a4971a4464e6c72740d5975a34cc4238d3e80db2efc6c193451b1d007e0368c2f12e2007c5f980d5187739cc61d8c4d18de35ec1158348989b473c63e842d191930ee32c8c6f1c9a35ec71a822b2f152fce00f806d12e254f48e78b8f18fa093c646401f985e1b7c5f997850d4607bc1c082fd033622cc00f88eb04fe0eac8a54bf380da57844b894a9288a2e2c5f98c6f17da35ec71a822b303a55bc6ff4bf397e630ec115933318fa211c6414c3b86123e647c88e09083e4dfc73d4bf3989a2f4c6c4822b083e56b25c5d4450cb22fb46bd8e35108e38fa4b8c06d29522dd206ac7b522fa4d0c04580a101aa0e94bba86b10aa20564a6948db943e164c7e4918a84fb52e49d1414f8b12053a036cc2f00da30ec13e95e105fa4e7c42f929d0dbe236c4b88e6530a2569429c95c51aea468c6334971833609fc9a194ff05fa52cc3518f0b0a8e23ac79f80d306aa0eac9f148db985e01b461d827d11b63994c288b3c91b730bc3a194a900da30ec03a82fd0d7a1b7c78588db1fd909f6617874300ea01b461d82fd273e217c94e94a90dbe46e45b495c504fa2d8c46dd4b30a8e3b1c79b826b1e3109f635e86df1fd9049e7cf9775092501b60368c2f29521b7c0cd874317160d5413e84e712e2049a13ec27d11b52e2eabe911325ba03b44d548db87463e6c45992dd17e5049e9cf88610f721af4ad288db024e60745c548dba34608acaa09141176901b69cf88610f7230bc0cd874300da236c97355a59ae2468c63252e7953e2bfcc0e8b3691b7236c4b8c659215231fca7448db985e066c3a1806d2952139e52293af161101b617e86df04fa139c1aa83a31f3622cc03681bb03e225c400992e72b4a059ca5d85a70d4a15ba273d57d222607a44b8838909ce236c1e255e1985e0bf43da42f5a0b616f206ac28301aa410c7b584cb05e9007e1aa801eab8b405cb2790969877066c17e838118763d0c1c482dd075656848a5859709ce44ca679c2fd282530ee0f786df2f7530bea548c3b19e6345487690a9185d39565259611274537fea8a86211caa10749bf8dfea39f19648544cf3987652a481995ef19e642a268dc6591a1255d40928b90987752a461d8b74887f4b3421f4c3ba95230ec56d939f10c21ee4a5495e1239e346ca7494b925f25ebc9c751cfa73e21843dc86bd0de646949d18d090cba2f9c11295c49877473ca5495ef18fa30bc6488c6f1876107cb83957faade55faaf7cc2b0de64e7c43095e12066308c6128589106157866358c770b1257ba8e7c6df2bc208ac8e755e1abc252a46aa967919dd382620f841b1c115786a54971320664e7c43087b92e2a1974a7496b72bc15c4e9cf88610f725c4c56d571d883e1882b8ad6b71a495c4e91190a8ae1b32748508ca6a90f0e0ca435707985e592c64856fdaaba52c2b7dd4a91ab1488eab98e4ea307460c91156f9948a08b443d56efaaba31faa13c08d012215ca6accd59284e33cab0cc3852c314e464fc9390adcb0e241738fc09f6b0c547da8372835f197c0d752998c0619548d381e29c074a6443086e10d16380a94cc80b25315a4eb498628adc713ccc19519f8dbe02721f6d19f07d926760f7859307062672878c10f2eed3b3e86b90f104d63e4a4d3c5bd28da5c1a1f6c1ef0b26269c76743ad875a1b641f656dd9a0e33d4aee8d2aadb71644bdb51cf86aa473a5ebc6c317ad5b3e092973730b95af607a82bcad630dec1d480caa67b5adc99e9650a27b07a489e56a383e236cab4dc6f718995a4ea6e804d22f908c61638230acff16342535679844a30a289ac68b22694a6694c8830aceb554cb7e567197da19745ce4fe18a763f2a727c6590cb632523d0cc9d0cba3492122c399273e217c3e188610f9a0f14ad084bd0d7a42841878fe1065e09d412289d90f4219747274c2bad5230aaaf7c6bd0de64e7c9d18861185659ec32c8c22abc738cc04a8cd688af0b9c22b4c2b9856197463551f3a3e64722a2dc5f725ca29a2a06c67324c9401633489d9200a3de279dc6690c121a0c0ff96410ff528c604f95e2851b030404780b70186031451892c105193cbeba180d2856f023c146c08b051a425415b4ecb80ea4fb415c48f38c1619ac479945a8e47131426187229b3f2e3463680951859364614d974d2b71230614195ef1181361e7978f3b04d23b2a62bcd9f1b0e14ac6c84c5583425032623c5850b0632f233ecc57189e31542168c50824f31046238127187d0ebe1d7867caabf1b0c187955e97172e2c5c48b85085a2e0ab37c24b1b3150261139602828f50240a381bd116557a6af48e74ac8709d478b40b3883e02ca9b2c6b10d5a4d9413f813c9007200c33583af076244c4a4f563d8cb6197471d563b8c0e097ab16c52b1a6d086612f8215043204f2adbcc71191632042958c7aa8a31bd437b8ca4982330445fc852b180539c61d8816493bf277cadb4e4b9ce2107c72551a98cf246a44ee970d04fe5142918c6d70c122774bde9230ac5359fc2894ba182be2e82b13d77d27a937de1728df6ac271aa435596271bed00fe769803ea6cb19ac9b2949a947b359c6ce81db177d284e37a86f71ac51dbe51e8a1320110da61fa83690ede57be354813ca8a316bc1e0544f8ca2194c3058492a37f584c6ba4049a9ba01248be447da89e46fc05f847ca6cb514438e50c3ada6) (q (ReplayFast.packedGroup 6 0x124a5492ab0dea1d9460441e1860e1bdc1a4838b256a4a244189513007a4de407287c50eb60cc206ac6f328220e540f088708163035432e8049003e52a426f80b109ce143418a8049295223cc3da94a523725b92286ccb5118e37ba273d4a9003e012418a84e7273e21ac3f288190dfa0124a548b9919ce3e1466f44e79bae32d46f38f9d294902c6a54804901aa137c00f86fd163a139c058850d0d82407c371886910d620bc3f285a796ea46e438a8e6e8a1b0124a548e89049e3972058cc0f1802305c36c866b29361c741c485970161139e9cf885f253a139c09f8a3d1b3a3dbc6c744e7981e300462e8bbe89bf137c06a41e1a53a1f0c0d841d98a661c5209fc86110d61ee43e687e509610356a5480490cf252f432e86fb01aa46e4372886110be21a4435929d105e1f9409f89250a1a397473796a50e2a39da09fd1b9297a1be46078bad18022fd4b52830709e6305c42a866b118e17e45df96430ca1035632e86790f621beca5480490dfa07645ba80d509ce04fc2d340d5a97a1b8c43587e510c21f3406a806d07160fe41e9817103c1076637d81d9048b0df428341d9a9520124a5e86e310d61f9442f87c310c21f3437d86fd14ae0f4cad083d103a207642cb80d500da455cc17870527620124a548f17048a502a06ac0d519fd1ec6a54804915511bee02494a91732342480f8cde8cf3007ca54804916391916379927c8a7f0c5440c450d9a66093c6a445078f6a139c3aa878289cf169ca6e86b1002e049a26fd4a900925bec37d84e7081a2dd213cc6c10c89088e5e38dbb1b7a23dc6e24179877e1b64500871d0e9a16b48774153883e144a090c7df0fc244d441840b18dfa1b04299873326624bda024c17901620124090953d0db23f3c0bc96330162211c09081792c6602c4024801f02a654f436c866b0e3a165c1118dbb1c5a076c1fd8e2884474d6cb1a41538cb658cc5e38be517da2ed45f085390db20c24335949b0dce572c38e838910c221a411582230b2e3f043e6882f0ba25084a16412182f258cc0588049003e52a435e939f29d221ac32d87e50a7e4e7c43587e510c21f343dc812102a612c46b8824f1aed05e60588049003e09e45e490ed1e6e1bec28394450a1a16042c58e2b1ae251dc26f83890a5205e2286c6fd176a2f8480995fd09be19e42948be90a1a3dd237dc3150b4d141e9cf886b0fca21843e687b90a0e162c2588d708a0f4e7c42f929d0d7a1bec5da8be106124ebc48585070e6109e60588049295209e43d883150b4e23cc7e490ed1c12049465e45a7a2fa5374a6994a50f6a313400981c502ce4004bba85a7091e463a479cf231a291ec63d888478c32211c70481251ae21bdc9d186c11c51211e5da8be10dee382428593a08f63196c3d888471716103636c83bf0cd642d42064847994234244238cbe8f6324245f68b910db20efc47942798162012400f94a90d7a53a49cf865b10d61f9413c853f862a14fc3d888191a3630aa40cd4a5266e1ed230bc1250652185ca6a47b19b760494aba8c4e8a7f007c5e38b91294a1ed41d8c389057f0b9c399427981624e7c43087b925cd054e6dd95df1ab904869cf886b0fca21843dc8bc7176a4ee4bd895dd23464e5407287b0816304840248f2301610486b778b82816319648548c7f02a6196485489710c32107c20d8415009238244938223045e0a2c62086f727461bfc9d087d5299a2e1409083b10a521b042e084df0a7e291c40c814d27021ca4a5380b104f1054e32c8153124e088c4b8828b170616342c482be921757741c78f32857f51145db890b121e1af4aee838f06c21ccc15f82792b420f140729381097a06b43a94b838cb242a432c8619083e53a463e49718cb242a487686591e6e186420f8c2482a7473c00f8bc902a523ce335840d877a103438e41538cb2186420f8c50809323cc0a98b83186a007c36f8351045642a478989711866012434690c698674d9467a923106123e446934b8391e6054c5c18c351a552e0e0a988f3273e21843dc957302a61a34aba48f3a39e054a11dc23b2351054e0a98b8288af455c61f43938d8620c43ef839508ae5da20a9c1530b1a2a4a0a9c6590726249c111822f21da007c36f83510c32382420f841506422e1461b86c325561b8c37a86f71d72217c3e1833302a6310463a8c73184a163ca5d4393803e0e4c619472d91e604f21c9c01f1702462c62841538d861b8c43587e510c21ee43ba948d2b66524c991872d0e560e4c1c8872f26c2054c9be93248d1b2e8c0928d1c8c331864346868b22a9462e2c68659286d1e6e072875a849b09343cd514b8de620ca89ec0cd05ba56727f6ce490cba339a7e4d0ed172123de09288f69a5b34b49348aa09f1b2cfc5a68419165d22dea9088b697334d2c5cc4f5f824a382279bd6090b12162c5c84e09ab221a2c34b8f5e9bff08b404a90489b9f00440694007836e001a65dc57d2995122636393da82ff16040bf43f787ee1222423c58b108d32362c58f8c80cb0b5c0324891a84e2242633c44f1b9d31360778cba8413483c10448e590f6196c522434186820d2a146c01105190ec663893a0803f007c1b4c3f503be19ac17e82f906021a0468c83b10e3e1e7435686a111ca16cc9048368986b08ac6144c2f8a7658d25f9d3951b192f5ea7f9829227a5eea5c1cb8318ca) (ReplayFast.packedGroup 6 0x44c2758d357041a4274a834e57a8ba180cbc84d1980fe48947f79217276648f2678d2371fc609a4906493f96f60e64586481baf522aca39ec8b306b1143635a92cf023222b2166c0910c060b342d9946d03fe24fa166c4bf28ba1e7c2b594a900a642dc30197a70b2e16cc04886b9019a07040e585ab2e1e113c23a84731a321a0c32f86690c965394929850d10361cf437586ad06f2401c1668ab5051e04bc7fe4ab599e204bc3be8ac915660e6455a4cf1a10a2a5a166c16f07060a3c166846b0a56135a147d0731fa60a3c06b4c6388d6135c2c1946a8e7b014c10f86dd259e22b4087873d1e16318c51495cf1efe2a5a286d4e5019a1ae418b96870d6a1b542868cf117664c346b5cf0b000533c6b43954f043e0e1c0cc811f200e3ccc90c8c5706520d243db929d1ad6395c32e8cf08a1b1ae418b86b50daa539410f8e17046622ccb0c9329023a047c80395b7146e3ccc81a83290f6e1efc94e88111ad614340ed8eb09e67511c8474d19a8ba52a402986030d7219fc383865113730aa4ae982368b671e7433584c928ba1a04341879f0b6626e20d1c8b307023462086c2db0d11010e0d1819f021a010a153cc21054e089465a4ed5acda334a737c2cf0db640123b4ce6f20423a4a23fc76908fd384627291ae926b5f5c11c47c9abee3fb2144c46328c63a620d0c1a11da9032e33590b507ea077ca5180fd097e032c144813d0d5224d4a4d428985a627942d987c90f3a16441dd95370091032e1fa94a3097e077c07e866b1c22513c0158017081e0b4c4f28289047e0eec024837f01953c6ea6986b11f3d3c2624385569d73222462e4eaf883e4aea751c22d28ad3a2e3048651054608e20d7c86110be207494e81ae81b7031c06d4e8786da5492692ce531a4a0e546e14e6fa0424a2a62dcfb10a363e52618cc3118b536461758d909c5b085484a4e299fd22a5a6f8c013241537ae54084929ba301d4b5e807c871b01f407b838c9b97197439c4dbdae1e0594a36857695732ae43be8a9c8fd71df43f540bd817a51526cec2d7262124b6a0a892d262128b62258449017e28b2693cb3516f210e45af476fa48a2b7a163c2eb0541081610282c70f3105d63b78a0b08a205d48b08175204a429a68dd5530c0a0dc2246c59d09193466a01929099cf162c9834b9d8d720f9a5cacb97172a16945ce40a995be2d0c09795cf01525f0c5564cd7a26246ba2b3c5670b6d096636d825899a354dcace4c7588225172639c6c10d7e3a2a628c6f30dea3a1a627c6f30dea3a8a626c20d222d311e60b81251ced1c4614194a507aa0e2444487109737335c0928b9a98771b6c4ec91dd0e8930d6aab869922a90eb61c083ac9867168436386f311f6523c43b4c2b9d5e076c60c4c258b0e48b25ecc6f32d35142620e850897af4024b69829521d12f2655d841f15792e66116822b15612e2e18a83a320c63e6a5c1c5890165295e2fd940e8d2714b43494a3d8de64b82440c6f3110120f687d94408d2b0c54a52469389e61b2cac345098a121a4c34a883d0c3d26ae62395a719a1267618a83b7294925c607e90cc9257196c96a443f887e3de2485c28111212426b7e8c6891ef1a9c3a341c989da44f40e448f38b12372a45dc0f91c4522c62399264912316440ad88909117197cb5f4847a346363241ac02b2b5d1f86bc183a48f631b7c89547658fba4ed4c2a400f82ba1644a6491c5001d137e26f89fc87db26741f692a087e7183c1f9875bb05a1bea1f9c60f01620e0c38a900b05fa1b7c00f948707120fcc3ad8df10eca197c33683c5074a30ea3b2d1150706402c17e949f2e52139411e90cf074a028402789ab23551d6ea3e82832f050fce88a838320160bf42c981ef12764ddc35286a3246a0fcc475802b2e520a0404f866f0632236c24947158c1e1bee11c801e8d1b196ca044679a4d618c48ff45a78cb608b4953450d9bd637449b6965e89cf0a0c1e444df850e2f620d7d017035e24aa058c60f016112362d08bfc872710747f0435383d25a8a198d5152ab220d2058c0b104771b0c7b28048816308ec0588d231746093c68e423b81620d4c024821f1852012410f89271c9e0cc469389d90476453413a96dc8663012410f833086a7012436f835313b23de4334823924e60e0417e8bd7293e09fc1f997431a32005c0f48e111166163c3c185ab272658e21a9c0b10092087c6148049043e349c198d65110c21a34ac541e18cd658fa06ac487125502c6024821f26e10126024806d29522cfa036d4a9003e0124036969101aa02c419894e902420d4c36086e310d220bc9d186f703c20e4c80f85a687271b647e78bbe83c352a4024806d01625a440f04353a9520124058801f00da5a4406a8331180204847449323071253a478d8e928663375c6f3853327f6504437b8def1e46359a06ac0d52952007c024806d2d2202c436f833106a607dc7818f08866322c42468e6e81ab52a40248b5880db0124a54806d0b1a2aa2036d4a9009203540588b590d824e8c37a86f703c22d8c02494a9117601b20f0d4e916e9035606a801f295201240f0858d01620cc4a54801f00924aac37a8b750ce22d8a198d4bd1aaa19c44458d4483c303542c694a9009219e405886f307262bca06ac67901aa52a402491a481ab0124a548bad060e3004a5e85c10162035460b81e1177e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ea053c389057e433a03cc01100f1000e3f287c10faa12c2000c0910006575c0008493017e033c8d7400180061a24aeb80a70b66024435c810b12ce15b42b2811d00022644300805318c24d5c33497e513b21734b118db48003047488e821f021615942b680a70b66259c17380030d72554400091492966283c4038523261a1a04b1994750cbe191c1a286230d6a104436e92bf0a5204541509248822b58cc45582cd2011000608e9551021615b405385b312ce575c00180910d7200040ad815d02ae059429197d30c065174bf397cf0d6a014c4fc8db9022a1b749ea86e90bca492208ac6b90d6a1b5408a4165846a08cc0164001823a042c2b286b928e6047408580012fba52140b24001823a042c2b2856d014e16cc4b3800301221ae4b1181610a46123c301945d2fce36e435a930502860004196c34f0daa0d62000d41d0001084637988ab1dcd064600587b91062592432e8dfd2d16345a08ec0030c4a191c34041118d521ac41a097a08217180c31286030c46575c05380030b66024435c810b00a61c1434082af023a132c32585710322256c35586b30a021fec6d8896302223b1419697dd02850446340865f27960abc382911d043e1044108811101a636e446f80f909060e1c2948199023e318a088c6ab223a087c20880bb2fba26fc40383e702221bb44e4846706862eac5de839918250d0eb19947906862f4cb38834888cf2fbc608434386860e645d3883d1749084635582112fba201c924421191be5d9c1a892488217575c05380030d72188c38385610ff6256c085832d0422000caeb8053014e45249ef86b926a6151c92486e92d750cb69ef87fb266a3542108c2110216256c9ef86b90e0e000caeb87fb0ac2545c0539633023a197c3118053082216cc19644018732363449f4379a11e2dea166c2cd17861bdc57092c716890cb68a4955113d2447410f82e7046e521498692cf0dba4d4c0a285290dd20a84455900928d60b365fd8cd9012a38d2150c2a12012288c196830707320c9c3df88110a2a36042d08d7c85431bcc43d82a1073254345da8bbd1b962ee2150c6f3059a19741bc873905422e9a1bcd4c51a610b3668f8d23107a3472085c0030422575c26587fb12b61ae4a8b80a72c66047432f862300a627a4208911d0b6602441668e1705fe260c1bc8141037a042c9a9834f0a52487c7fe815e86f307dc0e742cd80060844aeb87fb2aa21ae438385612a2e0b6488e862300a627a42d993052fba521402980910d7200b4967805105990d0e5dc8bb7107a2ef2166c2cd0daa5baa166c5e51ffa2a4c54c8a9521622a6a108c0030d0104762b597a70aba52a488e80a7000616cc04886b90d02382ca72865f0c8e0abc311864b08222764aa8811d03960844a598807068a148c35a86dd257e14a40979633051f27240af42118aba52a400193cb29ca0abc9b3811c832327dc1bc415f954e2a8c557883d1541047626480a70b6616f208bc58f0ad622ec2f940a780061a0432385b30996188c3cf86890c4a1fec4ad896301221ae43c193ed09061504aa882af00a64f2c05397a70b56237c11b81158d72009c96796eb0db9029e35c8783055e163c2f993752609000e301945d000613a4bc84003a8ba52a402984bf0f3e0b340488e5709d60a3c0538115000622b4448884f0d56180c18b811d22625f9c08b411d8282047208bc4eb022e389c0a08db30d05045e275860328ba52a4029815f226236ccace89512799000e05384bf28ba1e7c72b94a9059a13ac14781150daa1aac048860308e611d426985b3004e083410781e32b3a197c33f81572c6601440c8800303763c2c8034003a95251743018e57004e12fc3cf82cd09d60a3c05381150d560244107959d02ae01440f1867f0daa11cc08b95b70005045e04885b3059a395ca2e94a9097e1e7c275828f014e180c08a86d50d56083cace815708ea08340f1867f004e01444268117046611cc1038d190006517423a846719e2104426984870a2e08443d88cdd1b0e1382108cdad1c7a12a45cd4117a952517401380512c66083c0f1867f0cbe0834239847508ce134c08b8cf11a32000c5f785171805064636a8343038606f44e497a9022d0456a2e94a900a61ae40488603062e11cc37586b51c3a14042b6820f03c619fc9de8d6a814f0244a2e8401014e0644a2e94a900a6180c08a4117971a2e3c5c496c9170d045608b89f70229045e35c81170d69045610881148323395ca2e8473014e1baca5482cd097e1e7c275828f0c0611d402980910d721fac0c888ad1c363874700850d0ae22254a54870503c619fc15c8522912b192c40dd5390d050646a54820d041e078c33f8f0b06aa064440d47eb8c061ae408793bc851f014ca38941904662242053ce5709d6180ca2e847308ea119ca548053097e1e7c16685b301221aac758828f004e083c11981e32b3a029c32f867f02ae014444a81bb02c22ad4bd28ca90fd522563558157109a225403f97a519e2081c68c8ab10a2e000a558ca232c3a22aa44acbd90fd72aec5608ab1157e372c5644137826e4fd41f787eb18623ff45c08b8f112a2dfa147c6ab09d611d42278053097e1e7c04888ad112248a47998571109a07fc7b293f5051e19fcbf1428f82161c1434183ef0c9617947fe828e8fd71facbd24f65909e389a799c15f03fe) (ReplayFast.packedGroup 6 0xbbe1c48fb4840b11cca2e41a7aba20c2498e885d1f9a0e3c33087bb034e0bbc1024849871e0f12407c0012f551faebfd89908fb344c489c41038b22040a3ebc3952ac91f2ea8a883f0f820c8c34b861a8d332b6c1128ac28ccf164c02444ddb04e424a257c5a903a60b94390449fa1a216d204cc4af093e114404c40dd860e4f9c875409981ba137404c44cf9dde1c1a1fcd67722410afe112974e8213042463482bf2432089426783f929150afe0848c69044a042415f869918d20bac73296330dfa133ca4586d50b7e199c7e690b1293a39ca2dfc37f062a05743b38377071209d46c844cf82120afc34c8c6905d63994b1986fd2d6e56049d587bd0cce0e243d4837f02ba5cec1ba43f9857e1a6473281092c661b7c87687cb2962218443594a90f721f9410f8329272a047c8338666857f0afc08496330af25edc87694b0857f15e4b19838328464862084c109135615e4b1994fb24321f2c43087b907f2199c15f939487f33994b1992f907e646c4a584109ac6616fc4d592191cca04241fc8fad0ece39cc1c495a10b2e133a1fcc6670b7e1f2c1fc88608f97486437186e70d821ec48fc85851cb50fe63dc9219272a087ca548908821339942a786990b7e48644d5963302de15e4a4586c30dc6218442f87cd0f86040c333838b2abe4a5c1fc982f0212492a081c15d02051ce617387cb06bd1a66bf588f31b81199e3338cf91aed199e2c195948c870e1415e82b50142242a30bc1cb28d916fe4d596330af253ea2ded0d71f26099c87345ab862a534a2d3d29928b915ae81e90650ca5148e8e985da8a271bdc37f87d50692087c95a942d0a0f0b9c13a8724899f0a0c8e044bb8eaa24ea255c275043e4c7224dc2fd07024524c1484c5074a03c4b92439fa2624522193c3272c5e1efc30f83039022570a0f9c65d1065061635c92fa83071bccb47409383e6060c2f78593012604bc88f409381261b7c0c2867283e717d42f781850b26024c024942b03e6014c7f341f3830a17d42f7859301260124a158462830717bc2c9818501c73a0c593409383e6038c10f81850bde163c2c985790126183c01f818317d639141818e3283070614049860f007e038c10f85ef0b2615e4ae78659101e060c0a986992c5e187a0c1ce072cc226dc3348e788127038c10f81850bde163c2c98579073e573c071821f030a17bc2c985790bea074425d85ef030a12ac071821f0b2615e42fa81d1099e37f45ee812f06521efc3bc81830126127c24d90f927ae0002267c4ab08322d0a255c0e30bde163c2c98579099e39ac60581250956204cb1444cf81c606142f785930bea573c10f85930af2074425588132f1a12ee5fc8e0706521efc3bc81832bc608d4a158fe68957087c321439f807e30547508e75060713d4092945e81c706142f7858f0b2615e438285f503a252a40f9803f01c630547288ea11cea13d409285131436204c676877b16fa141c6d240e38bea17bc2c98185295207cc01f84290b1e0744071830304560d648e5430398f62e3464381251c0a13d448c8c4b012645f46cf40e38bde164c2fa81f1025e573c03e90cb2216441c8848f8b045608bc07141f38bea1a2437592bf0daa4fba0c2d413060617bc2c9839f030a11ec0f9812f00923f1417e84852582005c43995cf09550c0e2fa818503e6504c16c84851f8a0c0c0f48dcf258107ce267847a830b061405f933a830b504c2f785f50b260614097839f009251ec16c8fc52c1e0ffc43995cf097607cc06989e5210233cc90e8976897707a4255c35921fd0e7e2f7858f0e0a17d4a3d94131f8a0e7c02991a727da120c1ff886d05b2133c711806513d20e8ea9c942e873f504c9f68484873b1684a87944084a71ee498c41b597ae430a0c3c54f0b69044e94285150472007c1cf8a63050a3e6c1bd83a304a6192c18a9125073a061c942851504720a1c5c583cd0ede06d4089812f2b9e43620dacf150e0e15947dc91d482270d6c19581b502250e76b5a837b20b6259c46f8f2e836b0b4425e8ff90e165f02089c2d106b60cac78e87070aca044c89681b5073a1f6442584ab09764af48ef44ab85a20c543328e250a450e7e0c392850a2a2e2c05f856a830f298c129864b0c9a4a1428a8239224a0a141438275062a5ad47cd83a306f62e2c1e6832b25f2055416684ab11d6131c26484bf05ce007c8998ea50ede5a840c385ab073e47ac8f285a7232116ae8c291d523a2169e2e58ce90b4e3aa21cfc35b05a2148c42487d7073a0e7c0d5918c8a470b4433386650e1618ac8ef8d1b0c6246d20c3d54b030e3c4c50742cd8b7e07ae0f580d284a70c54b5a8f9b0746148c0aa82530cda36cc46f935884a70dec5318287062a3de468d83a304a6193c35482cc8a470dec1d185230a2a4a145c5856b8472007c054452386020fbc07d86888a2b4a14bd583a30001094e1d1837b062a094a286d74916f51386a57932a896307344f044a984ea4aa21f3d1b12d250d160fb90b286871b24197979310ad0b8e30086d32d8644a406882e325b2571a0eac1d518b90d0640587b914b20c662c58616859b0dec0ab42bf843e007a150d3d30427087ca5441658d720e0ca8b97d882af0c54b3a8fb4823b0e2434a404b86f60a0c17e819b2e4e433c88a88350096084c97583192eea45e208ac835024d042e3048f79259a)) (q (ReplayFast.packedGroup 6 0x288e32c858524f11cd641b822b1ef914162828abd0b122aea282ca23157a1414563852f157d141639a8ac317922af455d865920761cd45618abb0cb2288c2948a1715921bcc4388abd0a0a501c3758ac50daa17ecb328ab29447288c379873515862aec32c8abd179230d2511cac90ba62b1c39a8ac31576196455e8bc91c05282e08e83d28e6b036c39a8ac11446282c55f4a2382122af439a8ac1157e1bac50b84f30a561aa456493190c46202ca824735957e2b1c36095b728ba104439a8ac1157a0424279915c94371a649ca4a0b941614a408493191016517420892ef1579282e2e98ac8940f1f04c0e4a038d865bd2257d4ef095d12ceb5a84b290af0e1442b49f98cb63a8a0a9c58902a527a6061913c93cb56ecace49c981363bda064c09b01911e1e2be8786937f071474349bd8a764fa24dcc383235526ae2278fe6934b509c9c843378b165b3a09cc3372ce902663678138807700ec04c4987af364d6403e4977a71216a211ac315046a470a4a8cad12f9a2c4224dc2fd06fa0a0c24d831b219d126e24d94a4927f0a0c353925509cd24ce88a81669233076c0f6490b903652a21fac3cb0562180ca2e94a9043e229c58393950f6e4e2448583f50caa135cbe3490ba952087c158945d114e2c1c9ca87b7271200042d483c2914f180c7cf94f9115921e67568d4c8cdf092c1aa88a6879760a48a484c51c2a0bf4a7f8381017a47d470c945d08e60f2c459866f1b6646b49fa81e506aa04bc71386ea879702f417e91f529fe3864a2e8b4b229211cc2089829098a38541c0849b05ca28eca028b07079607141aa86eb1c4e047c0978e0530822d8205ed82922921314a7f80bd2e1e21e4459866b09360f2a47dc109185e2d2a453d113114350548fe43ad869a0eb20a6c14d261e539a446d0db0d291df68a688808e93386400982b10dd61adca54860328ba3874239929905461a22273c37d09cd1c8e1a888ca8d1f3c24a6846718c065e54207849301a202fc0678cd08b5319ac2ed94d104ea3c1c2d945019b26408c08f814b1b5d12be11a83e688d3446c22f910c87db087c02442fb8836196411595ab2ae50b8e334874901b21a0a0f4d40713224f6423483ff05c6563a0e9c2132c91026e04d867082d3573c0588a44813755dc2d4809b02d207a450381f13032034a0b4d81109da026c0e9888d1e55026e0e985a9137a026c2c780d1017e033c17d9811097e1c8c26283ed02d10bee06785a90136163c0f7848f02d1074e2d4809b0b1e1df434785010ade123c2c785a901361df434785010ade55dc1c087070d421c8425781d31c26281c32582fb27f26042280c6ab0a0239c4390477d8b1e24cc35292de8eaf3a8439ec22b190d1bc650088a68d27177c5b945eb8de65c222efc22b158d14d62c495972bb226da085c6690215147eb29832d0de10d4e08983f2867b08ac7ee42f1ab820ca2071c0e3244210e48f84267860e1a4a108c4192421077e62f89c8839f412482782671ef507262f0868883235904340409381261a020b5c6c52ac904de5e093d31831036e301890901b5045e2c681f281ff17ac2ef80930d09036e07f9413213a180c475844b29de1ae4a5486230d061a240ef84ed1b66036c97d835327fa236c08b87050b1e17741f798230eae07142f3816b026e4a3208bd4a90d721c1c08b899682d703fc34194ef0d120d4ca5486b925f64ff4a09860303fe188c84e98232a9e2ae209bc1c53046441428f40db81fe1a0ca77868909da36cc32f86030c461044a54821f03be07fca09909d11d6112c10887050af2164c2c785e70bd61774a4097c5080614d4aa7875702d604dcc1181910392073c7cf8373060a0c5406d8ffd24de2f547e9845b24d5036e17880db1d2a0cf47b98a0b08b62ca428b931f06450cf65ea8c67072a0cf45d742f194520bc45d88f7f18350bc61788bd12e562eba178ca53282222845ca865d2749073ea54873d2f2906460e783890ce628a44d2413783be1b7c37586ad0d761b54c11890b026e073c47d838907865dfcbc0877d14063dcc50595650062116c38782c105e20644441413789da077c0ff88eb03920dcc09b490b8dd61b540ef8a2911f72a5c54d972b155d05ae301862325da05ac7cf97aa8a6b03fc34482110bce504c95f940c867b14d45d342118c0652a435c8707022e26e432a411781fe180c31194132f2103fe30194ef0d720b9cbf388fb121658fca54862309d2109421381e1000219b48d3911d0712261c2c78783022e17cc1ed82af2f4e49fc07f833d261a08444e48a9f153634b454a865d2569242e72b88fa92135f24a5448fba952180c32a82a32f55228652994111142169481348db874e53f240dc81b03c52206bf2909c85670acc60e822d187121deb358c91044a33ba40bc76f1e251a665cc869889670e94b8d43f18e061a9c1bb43b982ba1644a5d96b901d21a9c3aa92a5049213541dc927f14621a120d5c38307e103ae36385a109e614ac37988fb2986220442d8e6d10ee06ac073881709660b44075852687db4a1c1f686ab11b523ce02080429177085408991dc8caf077432b97ee88ff0d5446542358c063e7c119823529f2124401641af89ea06ba205c68927da188cb8f840b08fd22566498c59292a312a42ec5a51bc1215e05082b8909f60c47e8484dafda3742425c6d32ecd) (ReplayFast.packedGroup 6 0x189a0f8c0db03ea07c4274960e83eb4afc1f497610a0a4cb435b845b03ea005c41a92c3212907d6bb081f5089a138c2f7445b84c2034438c42df842a446415a41f5899a21ca095c349067d035e09780752692010a051c6f52b2501fe03f8504812b55fcb25407fa80e14c45ad932d00fe025410f8aed047257ac3de883b16b2400c8ce409580fe028c06b8aa316722d643a18dff15ad01fe37586a90c4a4cb4095934f221e07d437586a901ae028c9ef93530c4601dc48493cd132604bc103807f10f62a8c04a8b38825707d437586ad01ae04bc051932d0702539417e8689028e53fc06d8e1930520ae4272859505be2e843ec40a381ae4cb4051825f08b60982051c0d70256028cb15412b81ae04ac914804d29321a22095c07503ea035c09589d7002e52648f88792825704ac23e472784560894662445d84562cfa22dc01525f9085e94a8217282a5c6a1f2c3e525710f8e4228fbc83eb4afc9968b2916b62bb4366824b0a620f8c39381f5145a4d4451d41f5a65a4afc5768b5b0d9a092c29883e30e4e2ca422d81f5139e383c22e472787122bb44969295042e2d7cb8d8399067d116e06b932d15da14c487587bd0fb62d6c12584110c3a2d64b1d97df165248540978f8308b64382298c0d723e1117687190e508ba437a06bd40701ae2d6a193c5890456196420f832688a708ac45c43df85125f7c5168452851321449a88462832f5b8444f4195906a21b44eb40d78c560e0c9968289089e1bac35486d10e4e16442c9919b25964f7c1ef82fd29fe051cc14865f080a425410f80d7031e065c0ca8e271766385c59c8b5916be0e2432c833081af0bf4996862b23360e0c2029095305253fc145859302de3fdc03f820f1b6607945d98a371b6e51fc1fa978f0b92035c7f7440580ea505c15e43df8e4e1bac368859118a215e435483df0c4a2d6434c8d590c350f7e0b2823885130a241ef8289002e01ec3158b29098226aa1efcb29002e01ec74c8429080a02f49a7862485130a2495f862b1652112439385930a620e0c996979b2fbe0104426898700fa273c03d97ed01ee0f7ca0a8015240a0664125951f208e3262144c62b1652294ca7b943d0511294e3158b29089210a474c4a3b89823eea0d5c3eb282a098488c81aa83eb07d47db846108b64802131c449089600ac1314a318732328a1f5d41522320faa4a8c125154524ae0928bac924f3a4c6c7838f1bad22e61128cde90df163459d484f8dfa249a41ec7dd160d20b62cc8c0c8f2721bc7c0826b04d2430216cc2d91b3917b684a85048bd30c1cb9683952ada09941a1440b8f824c521fcd395160d0f8e18392e321d50cfe2f4888115fe0fe458385850816197c2f6852907f22c1c1f18b0f0d02242c5818b0109a62c242d0833e88170fe458385850bda14a41f18b0f0f26134c26c800b16062c0441e8411083e2c2420586288f270fe4583858507c62c3c2f68529073a2c0a2f6c2a10dd61b545718b03280e2c2c1fc8b070a0a092c8cd92150a562c022f4cb090a0a0fe458383e3161e1bcc5118afe87f30a841fc85e9105a2b8cbb08b0b0a82141412580db09d22c248a48093159a589c03387928bd30a8428f83f995fe0fe42c48b0087f32bfc00580db1612106c1f18b0f0de60a84495804a87c7174c150433f8ba220ac4058fa115fd0c0e34886e285430a8458480db161a363458382a116122c0c849886110162c040848b0309e631d428742a1961a2c0c3608b012a661b94430880b1fea2bfa12bc5fb2ae608acab8423387f256e2025c00b00962b5c0858add29e610e4282860f045608e48f040ff8bd203fa025c6b712761414307800b009610a4a9086b7045608ccbcd91d924a220d4157832d28461bac85c8fa92d82224a119c00b0456183c02584292a4204bc34491d924a248cc88693fd2fda0cb41a78fdb0dd60cac13485ed22860cfc903404b8016141411586b707021e0c7f594ff0c1e4b7c02595210466095c59b97411601095e092811c8467183c53d8f9915310476115832920be0c0c3df400b8466095c59794a905422c440058b330a0a095c59780db165a087cbf6884f166a027435e93d3153a0f8c57e95b3274e0bac08e484f8542002c1ac8b330a0a2c4412b8b2f117219ac2ed8e970e9a5344aa98b31071254048fe884f0d7e09a439942a18466002c5998257165e44940898b3505422bf2119c00b06aa2b9c2828257165e180ca5481ff1e9a44a44658b308017095c597800b146208cc99a8ae70a0a02f4568902d0cba2c92119cb1104ae2cbc2e98b352952087ca2e895115a2294c11988a715f92546588850504ae2cbc2e98b352952087c06d82eb2d0a597457342579476095c568865b12a22c44005933515ce592c3e086ff0af2508c1c18a9d11362c9a51dc25715a2183c7948b3520662cca12bc9511622183c7948b3504ae2ccc1a98afd2346141212bc95116220e0430788b9284615e4025850515fa08ac12b834892a328a47938b33079a183c7948b35001629645688f3b0cb62cc42fd850512a24f4457e861b230e15e40bd8a3b284529665148f2716661adc3078f29166a002c5298afd229a52ec59885790bf62c9432c960294a70e3c7e69395263a0b9c3db8275253a276459893992a89047608e8ad094770dfc54e40bd81b64cd405e4a3181b637d2514c22b0a09))) (q (q (ReplayFast.packedGroup 6 0x6047a182e703de0e0c04080850112020c0438975129e089414c90410f461a74182930b06e65c6c26a815505a629bc4b889c30ab50c76a6687cf26020c744ba97af129d0c760c081ef116506060c088e7119e230c0448085291220943ea80150a523884208882309ea1bd4a6688af171622a445e958511ba188c46485f90fd106060c088d50d6e0c74a598896871b1644487431d91860214041812526561ddc406925d11910b362c38585120d06060c08929059a0be60ae85910706020404280890106021c50782490d4e3bf47808ecd099211f432580ef01e21a12166c2cd1506022404189d5299a1f443ff8a21147e0424a7542cd83025b6c494418183022a3c379808501060b3417c90dd147d0be64ba865d14410b360c08a8f0de628fc0428083265643743b99389299a27545108659095e2a0a0c0c085010623540c082cd13aa53343e987790fde24a49958a3e859b0dec1d4856914b60b34494815d0fe203a41ba864b0e3d0b360428083147e0494989932a830306043a882cd266a22a2166c897059a22bca6687cf26025adc44e42cd8da2021404496cd2c8a157c2ae812f1186049485242bb845a567a0c0c6b72966225c2c3808501060b340c082bb0eed0b3609288c28577203498080150a52020487583250d3a14444c783ad12c90a262c894fa84f327b44ff809b13e1048632c865b198d02661f980990b8e042409096d721da5b644308289057632b413c8cae8577207405883f3057636ec68384f309ba0b346ae926d0c2a18441a442cd820609346df42bb903a02c41f9865904f245646af8103049a3722144c12101320fcc6e0827916950936b8882cd2525048604c83f3162d026608480b121da093432c86191caa048420f821f0c2a2d2c17c86f50d161a5c371885f10d21f0c417828927ee382408f82bb192e25844b29755199a333c04c906d03a219dc1fd85d907ae0e442cf84db0f5d0aee34581030576376a144c6590c32107c854828885f304249558a8a85131bdc620424d851209343d886e710c2202c084860f1a3a347c67e92ef22b20c24245424d8f621b9c430885f0f8621a4417886b0fca0a2412680b1070a1f343dc96492ae6087c22b424d8f7243b46618c95197a32843618f17049a60bcab9878885130a243d886e710c21ee487688c7192a55cc61142bb85060dfc3da917d10320aec17380ef01420c7439986f107125e1a144c7b10dce21ac3f2885f253a21844058109016243b417c828902060e347268d2b1c6a38fc723830725de122c8a3438d82121ec4373886110d61f94876885f253a0be414494e90162040c1c286e710d61f94430838d2b9630a41828d1d1a3e1ecc690438d8de6350c1f9821f0c261ed440c82e7060a1cccbb48855274a13cc68e428981620e146a187cd0f720fcc1c69283078a56840f683d10cbe165c0e880e505ce5ca414491bf27a657748d192c8871b34ac6bd95bf2c910be66658cc3192a5a9465f42cd8296121c78d41af870a040c6df859d035e1ac465d424d8f9a0e2cc178a6d252e195c12683d085130e142c8864326ee2242140c9f706ed09be1a48b0c80cf019c16642638fba0cfa11ec23d03eb00ac3068281039d068e17e81a2839f1944b39865482ef31645c681db1915051eae790b2817314e473440a58bf61a32033c1e5176500e67728706805f0d5400ad407002a01d403380a502121414996802f142e4f7c9518eb5282e00e43a18d590d3201fc05c826f23ce476486b824b278902e657a8b79009a2b7203fcaf316ea2b6c026c6f3205900e675a81f4805f005470783df0015005600a86eb29ee1aa44848623005e5bc405e8236805f005437586a90c46104448494f7043e1ab450b80a50212141403f92bf265a10949ef935309ca00bc01c93cd09660cfc9ca87bf0f7220449778b4b26322d4a01cd2bf265a01fc28280a5002a285ca7b86eb0d52188c21293df26a600bc269919b02120f2cc14865f073a2de457c824b242900be0178145028e5212017c4e50c4616e4484919b005e00e417e93cd131900e667885170a36453c7d288b3101d00be1f493ff19e2145c28d914e802b141403f92bf265a0f3405c842912220514bcb8195002a00ac01283ff04be120c84a83e905f20bf434c87812f462cac51a81cf007205da00ad2bf017210a403f81950dd61aa44889797265a051428283cd08620054008802f009a097c3a181cf212a0fa417c86990f022cac0bb896328a505de2278483146a44c40bb81a53096316a05cc2630172130414440b9a65a4afc13185050dd61aa40ca89d70902101c05c90950cfe193a131c48508c6002a0f8d0110a3641e207fcbff0b4220b205cc6b7280e116a052c061280e04bc07f850500fe4cb405c854b259a112c13193510892130405f8017014a07c40058fbb049650941f140b981fe01fc99680b903e32fdc910800b16822bd45a78307083214b4ab540b981fe141403f932d03e2134c0058d2d071a10e4b7880b904be4e321c6c0ff1c1e0a2674c800a81732ba405c8aea83e303fc0f897df0512002a0f8c0ff001635941c6935d00fa5e6c382858f0bea0fbc73e974281ff285c0f880ff0b1e5d8427185dd27e23ad49608017286611ea271c4e9012511f61d2837281ff4afc0f8847d07d203fa23ec1f11bf65d842ee962683e307c49cb41f5a82e) (ReplayFast.packedGroup 6 0x12d40c48ffb22ee0ce49e7807522da459c1288fa28313043c35b805b062a1b545408115031e05b632685032d15043e087805b062a1b5408a802706fe1adc0ac96b90b6a0564042808902da37ac786917e82db056400980bf20d23f920abc6d502ad043e013805b031e0a1c0f88859050a1b541bf86b7021e3fec0c59422821f047c042808903125c5c9e3807522ea3e8c8b3810f04d6180c0b641f180b6063c18a86d5022a1adc540864d2d16043c281418f804e04540c7934f2d2e08e20c7c05b06fe0c54013811506ee1b5435b8083010e034481f97991bd6132c0f1869882db020c04389311faa252208ac31f00b705b402d8027010a021c19f811529ce0e3c3e687df07a2227417588a2822b0214043811512f505b6013895d13620214043816c831b1f34a66416dab3e089449b4115987a2552068c18f2845016e49186d129360344013805b022a1c6c043808522e6194404280870c121834470896322de18c4302916a822b5ba436886b70c964c440e685671331016e06886d1004e1adc02d864b2caa4c448c4899880b703440b6805b0da21adc041808728725954c1081c507822934828833514e1034601386b701a2045475d8027010a0224043917105ba19ac10e416d8d6e04560c6967c81a31b4435b80890106021c82b8ffb01a250e4988835d0c92086a068c6d10106022404390571ff61adc4cc82dd038a46243358a32804f1adc0448083010e0aac1448115004e034482b8ffb02da50e4b2a97d1137e046c70f416d8556020c04480d10512009c786907e81a3009c08a828905561adc04181f101a2033cb7484cb098e0f1c12e83b902da5494526864d0d6a1b5436983f111c24a541ff82d283e3009c08a828905561adc0f8898904ba0ae43689439137e37aa15cc9890106021c94d9053010e020c4c4816d201a417495e90550a420e4212ec2ab1312009c08a83852caa09749df82b884bb020c155808720c2009cb2a905d022a0a2412e905283e3009c08a82890556020c325965503e21b5436983c311c2258c94a83b905a605b41b643b9804e595408a82890556021404190292056097480e41f18c9607c21b6c3ff07e107c60139655022a0a2415586b701064af42498deb00520db40b697d107e20e441ff81f1080e0ee44f84407a3b60eb4414933887ff0e44041825d20fa148480a43f1810641c4837900f0a42293c52f859d14910db60139655022a0a241558085010640a4815825d203a535c80d425d8e160e4453f859914e5009e14482ab010a020c0438027038e07347fd90190c964c442da402785120454155972325961adc7fd92a12a4a0d7401386b50b6e020c04480d109a21334304825d11c1045614482ab0d6e101c1f886d12dd237ac141811506da26221f8c40707fe0a2415586b70106021c1f884251b6e0a0c4c4905d137e10c46f597270daa5daa218c2ab0106021c25f906920b240c42e588d4884b0aac1448407022b45f48d88f6b0c8e04521f8c0850106021c4b383f0880f0aac0418089010e0a0c82b425da0ee097482543ff85120aac8be81f5236251fa1f8c28320310ee653f838f160d0e464f58a5f071e2702155c28907220aac0848085010e0f7c1dc8a152e7227121dcc08501121bd41dc948887bf02140438a0d2e7226ea1dcc8250faa208ca6696ab13690aae1c8808501120aac4e68a65299a1f4c411836fa91228e2155c36f0556176a1c8c36f070a0ee4460436f86de0e14042808930820f7c1f891b1072228644f18a15222216744118887255a16ac4c5439187fe196453c89f529a60c541c843ff87fe042404280890106101c5308b4b2912107ca7844078112020c2038a2f083e129c3ff8432880f021404480832222167441088230ffe221c253841f13ce4ab4a698315131d0ffe0428a7914ca28e42ce8dc687e3458c0848085011229cc5128a4329124c2c438865923622a221efc3853082021404483df13b629cc5219489104a1f54a6643df870a61048b1810907be0eb41f88a1510e2196453297b505570aaca5443f1810a022488888250faa0fc41fdd4cd13610fc60428089222220943ea808707c7539c45743df810a022404389f114c22c1c5a595db29cd0f2e0e682ac875b02140439389075a27b453994e713890eb69c4930b010a022404391110ab253044ed4391810a268451c954914c90dbe0c794fa8303096c0c042d3a09a42243189078812715049cb84e91c16024a0c0c7e706fe020c04388a3115e53343e887a91fae036c46e4133844a24f2030c1810266230c00a8529030a018444b41858b16058c3bb9301101a0494a0d4163810a020c9954133826625d40c08083010e058c1bd89d5299a1f443d48fd706dd058e099897502c606144948181010a0224041878314de0e4451f41638106021c35c8a3f15060b4c3d58fd68267061449481810106021c1c08a3f05a61f4ca6689d505060eb43c183f11da2058c09981251dc50eb649480850112020c5378391a91220943bd932a85a70614494808501061de49954185830a0604bc286a305a60e242c981ef0706020417e88eb07222754a6c8501023e27a476080d287230a0c3f0436f81b62a0a0c2c185129d0c767eb96890f4d06164ba8181030a2a0c16985930706089c04280870e0e08e4788959f1df60dbc4ea42d3830207bc459831d13aa)) (q (ReplayFast.packedGroup 6 0x36c4fa80b113c619642c68049043e0214043959f29d226c479189fe80c3009c0308861015a14cc4f540ad8dce009a030c02702de012410f89e30106021c3d287b90f9a018412a895c80c3009c024821f13c602041fd9649130a08d49b889f4804f018401388b4812719744f140278126009c4514093913a02b404988a8815b239c36a88e7021e1bac29481851185024e1838083010e0bac1129040804f024c01380ad01a2245c2be890e81a316042c58a2e815b0214044810b0eee1dcc980930b271203440568093004e245c51794cd024a2714875899d1335042e013889702c6230a068d4890ab213e451540ad91da02b40688093021e29842c0806113e202140858b07071e5cd4527410b815a0344049808514c2022408592af149d042e05680d1021e024c530858122c6208c42d95d514f2196450c40d181b6043c049916301a229940498a15021628ba068c10f0126458c068814d14aa042c461414d8b020184042808901064abc41087ff029a27d4a7589e6829b021404484f90b02021c0a697352a620e2432f8f6b067d034606888250ef60214041932b141903460428089255e2842057cd61289d02b6013889700c2024c0428089010602b453989ff03b605fc27c8a5e815b024c042808922c6018405694930ee64c2c88887790fc6161c1d681db145e0494ae48a0b133502b62c3809300c2021404489ed2222209441187d510b653344d8828313c619642d389f4812701840428083021e02bc04989e726560494a854093821e03444738093015e02b435b8061010a0224a4981db0eee1de498087e32c9261741eb83d3043e0b9c1c4943913760df4a5d82bd0abe15740fc915e81a30344049c09311d902be049816d00c227fc08780af14fe524c3bb8a43101a049492e8a5e815f02b404989db06fa02bc473416d815a239c35b809b03022c1c4cf837d02da52ea0c0c10f015a01840c089b11376524c0928777101a49744e04181821e239c35b806106fa52ec0b68985131e524c0928777101a49744ca416dad72157cb0a410f804e225a056c027015a225a068c09b11a902b605680850106034404d810f1695034604980850106043c52140ad81a25804a49409380c2009c0498901010a020c4f380ad1362043e27094cc821702240418659083e599c3ff967e815b024c03089e313ce009c48086f3010a020c25789f50cb24372049c0930de6239c0428087015a161ca4987730ef64a749c494e7021e23c4085816d1399042e04980ad095e042a0b6c6f30d6e52ec8a688e10d8a04543588315295a197c37f95e50cb2268208ac2830229043e35b89b5050652ec8a688e10d8a043c3588115a9a652942b283892af2194a087d4ad1f3e197c2b095e52d16262a056c0ad004e241c25789210cb2024c16688e70d6e022404194bb071a107c25387fd00b62452056c027012623f405689150faa3ae2085c085010e524c3b9938907c5034603088b48127239c35b802700c202140418093120227c42c794bb136253343e987792656279a049c6f311ce009c049837d095e02bc50c8a790cb2246c2c680890106214c3ff84a7083e2d2a057c58f2845024e37988e7004e02bc47e8b070b1e020406d8093139a26cc08589b525a62382057c085010e539c3e79301015e036c46a40af91ba3ddc4a3828b11ce02042c78093009502b60138061010a021c47e94e71201016e2959318804f0214044802701a21e8c985805b015a29ba02dc02700b6026c54780d10de61ea405780db14423324b338a3e81a3009c057897500b601844fd808301b62a0c47f894e815f0344081802714420344044808314de02bc2bf88210ffe46c45418659094e107c51f40d1804e2754510802714b6018401389fb00b653343e98823015e29bc04d8a8f0f9e20349c486f70102021404386c7276e165c0ad8a3f0b125bdc4388a090cb2386454140af804e021404480ac80b7009c53e80af14de034441287d500b653344ea405b804e29f40578a6f0af61bd402d897501a2208c42d91b11506196451040d1810a4f0c52d40af804e016c4ba80af02062752057c027015e29f202dc02714fa0344537806113f6016c4d480850112020c043810f13aa3c8c547894f22220bac11297ac821f0214043810e81a3009c042808701a22754087d59f044a253a068c02700c227ec02d89a914fa3eb43b38a21151e0e2432e85850de65a344a7405b804e29f402d8975004e043c4ea806113f6040c53780d111822a3a087c027015f0214043959f1442087c2c294a70cb252a4541405b80c2009c4fd805b13aa0e2c858894e80b7009c53e805b0b0a288202dc027010a0224510865d00b629bc37a885b104602b6a448a3e80b70dfc0308027065602142c8815d00b60d5c77f405b804e288432e828b060e07cc98d9301023e592cb808c550c522a0a013c0610302174c02d88b5004e02b453f896d133e0e541838d6f128d02b601388b5022a016c0569163010a02242bd80af01a225ec5128a430cba4ac2056c96b133602b41838d6f128503461ca8085011244449ce980c815f02144d6899f12ae263c4c5859d0cba371a056c99b072a29ca02dc11500b61adc36a8315031e043c0568a8102d902b60c78027015a0224041893529521a6482240ad80b602b41bf80d0815b063c02d8315065602b405780850112) (q (ReplayFast.packedGroup 6 0x445c282835911962bda041c0930542000c5a18b650a4a4c0441c80850a0a020cb108b72810b02bc5bd86c500065d7c5b286f50dfe1eb45a1852526022b7c07680db16da14142868f59044a5b141758087010a0c34185827b053503b656f8b4300062d94292883916e627e420f8b50815f000c5b2809305425d7c37a8f2311822bdc56f902d158d024e001975f1686024c5b986590bbe0d22049c21300065d7c5a183cd11c64e541a487b70cba4e2456f877d03ea16a45bb92ff0a0a0d645bd86c5034e47f2001c00316f6026c5b68b430b0a03b415080af16e60f342578adf0cba024c18a835701121644087409396a2000c5bd809b16da0f3478585470126000c5bd80ed0542026c1e68fad0c5e2bdc1ab811f1e82544a087c6b90e0e176cc1583670b65042e4bb87b681db000c5bd809b16da2d44076888f16b903b6ae78b4300062dec04d81090dee02bc5b980ed15be197437f87d50b5103b6057961916e502be0018b7b01362db43078b430b0a19645a8841f2076047cae780af0bbe09ba057c591079a3eb41bf815d02060d5c3b78c552e02472a049caad03ee04bca1d400380060a8437983cd11d22d0c04980db16da16140578adf0cba1bfc3f280d127824eec56340d186fe05746d086031212471c14040af80060a84257809380060a845a186f316e619640498adf02062ab42c68833101a3abc5a8409396e6000c15086f3079a23a4116809306460ca4b248305023e2bdcae7815d20da1354317875d01da5bfc86d4093968619643e0943516a1000e5638b43071e0c246b78adf079a0d64001865916e6036c30180890c4a12acbda4089825e07dc9e0814680070e3c1848d6f15be000c2c48b5080070e3c37986ff0a26000c55640878d8a1bcc4388e6d2616197c34740858de60b1a040c2270cb60bac3f287ad2e7a0f4414d951d067d01862d18661288d009e013806110c21b8c360939f14be009c03088612ca20344470406d81b62c1a030c06d0102009c0448061133a4e7c04386e280c305b410f806d01121ed404280270092040c04988c100c20b9c057865f131e1f5c521408981021f3401386e30d8253344e040858112021440e948900da1ff43e680270092042c0bf816280db05b4036813312c901b610f94a90112021440e9489043e1ff43e68027021e01b40bf858912e60534532865d06fe16440ae88311d6e1c1a0b6c0810f72009c1818322810f1b0452f408387ce087c1918305095e470a040c081141a02040438089010a2074a4487cd0eea020c50a94cd265626d4081890682c728540818180810f043ca54895f043e1e940308083010e0a641758938821f28743d28083010e3f5c4af408190d61f943fe87a50112020c043810f02da16240408163295225cc32e829d094a20c417384d30de6555454441638112021440e94890f9a1ee43d2877500c2020c10f816312d65924a66932b0652255c4ac927111e902060448085103a05b4a4487cd0216087c040410b804e52a40248a6502060532040c7cd0f721dd40409649299a042c4d091b112fd02060b68089010a2074a4487cd0eea020ca66932b010229940a681031241020601386df0102061611a82a082db1f343dc87a5010228e4a54821f02c62594b2494cd131e08d44dd41638106021c12a410f90be4a7443187fd0f9a1e9403080270106021c32c817f021e02c404c898f02c64a5caf287091376197c0578965053e089c49e40af80c20f341418f6b020602ba087c7fd02fe19644318027021e290c0b190ed02120f7c4ce8964821f009c3fe817f0cb221ac3f287cd00c20214041808729ce26ec08794e90b1a243c081906712ca047c7ea410f8cb2218c08741639486026c087c525145d03460408e968127009c36186c11329018601380610126007cb2888e1228a27643348609047222ec222862281270184430809301a21f343ba816302da043c3e687fd02fe0606a6689b482ff0224041865929d905b61a9802682c70214041814d14724cac17c892081a3218440e8027010a0224068811307e60dbc532414da99a2732068c81d0f9a0214044814d299a03420a6c7cd021f53344dd40ab81b61652049c0930a2a02ac25788610d72283c2bc94a9043e20743dc8085011259244cd95e70ab102ae30181650d72283c0428083010e02acbd5840f021e073c2b29018821f5eaca548287290a22b4a2e410b810a020c47c932b131d02b606d96b081271ae4430881d0eea02140448083015a042c06d8b07224a276c88889c52966024a085c18d10c1024e04989ba81a352244e240ad8f9a53343dc81d312fd024e99588fc80c3009c042808900c2240404985c10b26036c4fa80ad130a278c085895d256603443aa89e713fe09e4aaa958509d25de2085c083010e0c72068c7090126036c4fa80ad13c6196403089010b26021404392b3127e279c24c89b0815b024c06d89f500c224042c98027010202b44ff9033273e2574430838525661f3447b86a30eaa0fec4759727294a027c86d40ad8126036c4fa8085010e3c8c20689b105762572049c093042602b44fa409393e201844808027010a021c04989f5013243b44ae959f13620c547918103294a27fc4f683892b69024e01389f100c2240404280872b3e26c48d8895d13ce042429c80932da102b6115893680c3009c0b7806113e2) (ReplayFast.packedGroup 6 0x5c0c23986892a725ed2169c0db05a50a2636596e284f753bc1664173a0123e4c8558173217d07c613d91d7051106de0db81f085f30a8c1e442df88861b4ca0394830c8105de341871f21aa1c7205ec1771129019e9ca9636805f00bc99a94ff00ce0be2017c02f017a0b7a17dc53d0a6e39aa017d1491c2a5174239802e85f3385417d834d05f2000a17dc0bd06a90be689285150dbe0274024821f02f221843dc808485bf0d5470a42dda44204bc85f429d843e2d6c16e8d131a024e543db87c1253a21ac06d8d4b18ba424c14e8d5685bb087c5ad82dd1ad24e543db87c1253a21ac06d8de92886424c14e8df285bb2d6c10f96490f6e1ee494e93890fbe0b7494b838b04ea0f4c06d86030bb61944bda865f2bca30aa16ec21f2c921edc94e82dd16ee036c1fa96a52e6636aa16ed6490f8221ac849806c85a7597418b86d50e910b3630194f9050650bc70b895a8427579495684bd072a0c1c3f287c10e6e0f441e9964925e603940d68212858f042415542bb962a37cc6ec8de913462f3a15cc37f09bd0aae1168188853f18247bc8669280e18ec23687fa853b5ccc5bb429b8a52285c1a895b723fa2ddc43c824b053358b46a0428984f6034c500868305ae1c7a0c8c1910d050a0688e80ef28e218a213dc67523ee19ea13cca1b054106160c2827909aa094213cc2790226061412883b700320dfc1d983b51ef219a49bf9131091e1a1c7d29305001d09e60c2817910d61f94430880b0f721bec11c804906fe3eb400c8767071209ec65b827920ce29d408f81d1065221dc43f8597001d09ee11c80490ece0e240bc886b0fca21848808b2f04f6370cadc8c6a84f705e4430880b137a197476a8dcd0b7e31da13cccad195e32c4b7b8caa84df35c44928bb4830b1faca54817910c21ee410f93950dbe53bc0c2425d82f2218441894e90dea2d9a0bcc17904ab095406d86e30d824e7c7498c832152196471f417982f2095637186bf0d821b9c12a90b51d2e397c63942558dce4e7c8474179a16a05e427694a284a308e40244241a2922814c144235989631248768c1e81d71ae48784027804e03aa113c0271ffd0876013936880b3009c02c4007804e001a10dc02726d5084e013824083f3009c7d341f1804e4dca0e9c0270e550036013800c839f009c39440b5804e02d20e3c0270ea5071601387f8834f009c3c6403b80765ea20cfc85d1bdd06768978b0682a7107c1158659064e1a6c34e861f2bb2054a0c7c6591c79063688782de8317197c7cb41898cb6186a0c0c1c5038e50e20bfc5d316cd05b619486fd0f7a1f6cb10414d96ce02e42e980028217456ca9540cb9d3a5ab46f240ad815a058a05cc369019602e4794810b1ad902e60a680b91b2e058e335890a817307840a6816302da087ca5480491c863a6cb53836b1d3e1afc3358a670dee1b8c9d1886110d646ec3e687e5070a455c6a286d90e9a44ec05c416d829a4e543db938902da16a474d416da72a1f0443587b72712053484985a91d01058e6f0810ba952087c0859394829b058c6df86591426358c4f7814d2d3a3a5c9d186bf1bc5058e0b189c71aea3a5c6cc9617083e35fa0b1c309029a026436c83bd216a526c3968389227609d439c9554829b291c37188610f724e5410f804909d2555425d96988173526caaa838905ce1ccc7e086bf0171032e460814d01b6032a0a6cf230dbe42d474b823906a20864024814d2d32026478997fe829b351474f88cb1909051e37188610f724e545dd812b1afd05064998f9a82675814552412b824a0ca45239384825306f45ed41058252041443a81f28077152c03e80f301ee4984020906b24b2273cbef90ff24a2468401d410f9f7e3f8c3188ff281db0494447925d1a0655ec40940af9d4e32241258d488153219419440878cb238aa041c383074e055446d819d033e551c8214003810e2dcc057808316da2d0c2c28003067e024e32c83488007024c56f8b43010e2dcc0418b6d0b0a000c59096b102262dec57b86f32d1207ca049cb43010e2dcc32c80af01062db42c280930255021e0018b2111d2021c05480678c060bf447581ff073e452470a8e1930521ae496f83812952242407693df189a0d541d581411166019c0008ec5235a0f942bb80aa8153000c590808727be059405440ed93b245149e6408780062c840438b771ef219a4440958f213a17340899356810f002c0578b430106021c04e8aad16a2383410840878c56000c590866b224a021c57b40af843e52a434940938a0a000c590914d02262ddc3378af6810b4e5419f408380062c8406d8b731686020c5b2858f010a2ddc32c85050456588441f87c1272a0a841bd8113141e2bdc1aa8f132406232a042c65901b627649bf8505001608ac20d8f9905420a0c0898a0f04720d54789408381b62dcc5a1865900062c842a780830226141419f822b272a1ef43ed9621227e2dda041c08316f61bcc06d8af70d920c1c0428b77012613a4a67847f0a09024e5a18b7300165a0c9af40878a0a0d548cb88ca810b2bdc5a180db16e64dfc28282fb0015020e00183691641000e04982a100065d7c5a18b650dea020c4ec8f790cd2453413a92bd15be197437f87ad010a2dcca9a8ac6810b264495b8ef48107024c1508b4300060f344748b770106196432e8b7315be180c1f3823503ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3b600a86b705fa0e04b5740e991f6303a05cc3ed272902ce18d90ba800b001433590b502ed02b629d8d5a8147375487694b480ef02c45d6901f1a7d00fec17873f04623c5a002c03f00ee001404d86d90dae1c2405680a30a7614bc0a68b5b0dea15f405c80e921da02cc65f40e98a5e337c69f963d255502e601f8077014614bc05680050db21a840c7893b0162300469f8d8f024a59a2051c0ad007e001436c86bb0d42028c0c7893b0162012410f909f1519028e056803f000a026c36c80a301d202e47bf87a081d31b64002809b007e028c7bf8e4f0171028e056803f00ee001404d86d90dae1aec350821f00925ffc074809b01464d546ac949681471b9442f822d28a2525c32c8e4f0c26048465f80a3198103a6a5c85890afa08b466040b9ada23dfc697403f800a036c00281e10da2001404d975f0dae1aa4335864f12c61b6409e929501d255845bb80771e5200fc214843924023d4c97892770c5a2024b3280b90a6a34a2074c6d1000a026cab086d716ee1b646a08e9102e6320205ccd5304ce3a42056c0db000901de00280db000a026c36886d90dae01dc5bb95611a6e39d40b98c7a80ef001404d86d90d761a8405c86e510c2218c3dc80771a66399c7179649015a149203bc6d90d7602e43728861000a1b5c35080b100ee164c9598f291a1244041048cd481731b6400286a1017202c42c992b300ee43b465b40b980ee1d3a056c21f1a12199c959804880ef0784002c0ad01da046400286bb0dca21843dc86d9162a026403b8d332c92087c72e881d16961aa4024866b027a193c13a84871e2e4a4c6c180e91ccd001636c80ed013202b4084800500ee046427986d92c1634fc7448dd7049e3dfc60080e903d1001608480ad01da1b6404c80050d76077c49286e510c21ee440580770172081407481e91519081602494e1175902e6721952f017107a610f80490db21aa409e82750d761b9443086d10d42545c1c281e9194e089411a41e99e2e1e848ac41df8db20464b9f86d902321a843dc880b0a22049403b8de1179a164407492b3054e2a32002c07709ea1b6408c86bb0d521b94430886310162074287851103be07a427a8125000907a66e18dd70b32125494940058db21aa4335864f090e15642a992930b2e34fc002876d0f3a0c1cbac41df8a9e04647248d491bce149409e87c904ea230478b8b06831f1aa435694a50e2e52b20b0c66b0a465b1c0b140ed81da058c07688c70a4503b63688109015a058473a80ed118e1b4472886d91aa60c1c6478e910ede33b46648c8d2d6e305498080e90a4a3a82076c6d10db23a4475480ed1b4a39440c7876f19920d220c7c6d1182a3a4475486d90dae1a8481a95171d4216647508c8f1aa62a145bb87f51e520864401872282c305840c786d118f632040568c6d0da21b5c5bb812d8bf604b20c7c6d10dae2ddc0b9818f09e6095c32c8e32831f1b4436b8b77031e095a0b9c5b10df2095a0b0c6d10dae2ddc2fd80ad0db234dc6a0812d1a5102b636c86a9015a026409e91b90c4a188c0b185232ba6229a056c6d12b6e1b640b082990dae2ddc10c88cb06a202b4b5895e918ae1bdc511912a82c31b440b08ea90db21b5c8cd8523005e0a6a0b0cb4b0da23a3427986d91a9a1b5c5bb8e0d089e1c2472581610dea053436886d91a9a2d2c37b8b0701d20cdc23341618b62322a08cc75b005e148c3ad410ba5ea1b9a075d115003d02ae1d488cd2a56042c5ed40778a46231c0b1401d81564cd436a86eb023201dc291801d01b656648b282050d125f7446940ab80ee148c00e80db2b32459405586810f0a203a055c17305a6081400a401d84924cd40f4919b055e01dc14086b9015659145ce85052f6e04bca549485003a1bb48fe86ab07b638a400081de815701dc7768249055e0c0438280eb2952448c46f825901560a3c1d2816106e50a3e12c80ab0492005403b852301d652a4a4293bd055e448c14080db021214a4180945d2f56206c20880010aca197c57d83dd051d0966124807702c903ae12480eb055e0c0406280cf1c2103ae12482af01b603ac1ee970284930b4c1578077049218fc30382591322563c213823684930b4c03b824904b2264430082de84930b4c36a86eb0a5201dc77682af2fba036c981852305ce1ae4a54948502860d2c1c482d72a5a546c0c8865f0c06517435a8f2508225e5c08484f104920aec16e816b162a353c28742dd929a22ac85f42bb85764b5c16e42d3855e01dcbee85232ed6203a07fc0ff17fe123460242af855e00544e942b187860004bca42af8d1208140b9c0772fe1046603b8eed0d7251748bd946481d7203c03bc603056200bc35c86250c46242413d80770e0a0abc0758173011a0b4c4d28e1b023215bc70e86d12c260002169c68905a618920b9c0eb0c4a01dc15786230d121c1413d8909056205cc169d2b7132d05cea13927a81d700d43128077055e1a24311802f24b501de31289090c460ac401780db05160b4c181831d0daa1bac075807703ee151422784730d12526418f808d1f1205ca18fc6b9062e387218ec27b005e1894b9983c300020c74017862304f60b4c181831f2ece11cc4d7431f9212189406d86b90806256c976842b12fa1b446de831d87461a22181c2d301b61654a1142d3a362189406d802f2ace188c169834f257e) (ReplayFast.packedGroup 6 0x21a441788610f9a04645b3903313be365c6048e8104ba0c249d793d30a66566c0b8829306c9035e99a808d81ae02340798c0b1a8e3a84735918b1c8903deb2c814c81e7035c08c80b1189e35146048e671fb20c1c09295cd049e44dc29d8e9b001633cc01140e9816208ec6a240d781ae023406d969f1a8e00bc67291b30a463a948168c8681af004406d802f0092165450788a50ce1023600a808d001614a406b8d3b17fa3964183801d283e107474040d7802a035c046852916922a945778307003a32345b1822d0095035e06b817e81c300745b140d796c21414379801d16c6023e5118b3a811b00542a0808d0b2a57ca046c0150a8214145aa8b6102662d24ac680a9044a326a041c0110e0d01461cc830f0f9e1f5443187c7111252fc0d88e80808f0df434a8283024e0ed41d980292895010e6e28bed1232393201cc3b51265008eaa191bb0cb63302010cc930d8a036c61694a90c065eac4848109000231b49e683890cba062c0f1401182ee004435c87030042011411c9235041e3b2a010c04300220084011804700a2047c01c8f450d6e573c78580110d6e01d4917835880a300e400880210d721c0c35b8f190ede01d415e404780221c0438180d700421c0c02382bd00721ae435b81688087010c01c801100421c0435c87030d6e5fb402088f3057a573c097816880874d7400840399e8a004401c80f300421ae438186b7080a1bec1ac4039800a197c01c859700a2511c02188aa80a3010c09787010e06133a01cc0390087004438087030085011e03a8010807300e40088047025e04c423c846f00a23dc47b68f630a2e484a038d4c51695014600286b90d6e3bac63880cf2aea423a023c039000a004438086b9001602b40388f8f1ed23d9c04185cf1eae2d2c0238df1085e01440158eeb134a049407f4083815a1ae47b385cf169610740744071802203dc26284ee8073004438085f305b617c2011c4790d110046350807129361a9c0388039026213a404180230d4251b40e5834b002101c60418039026213ac26186a3039a27844f24011807213a404184c30022008435387030d6e51b417a93ff1f4a072c1f780711e923bcc046934d1e95023608486b90d6e146c90980cf2256026432c955b18ad01c635c86b71302026455b402380421a0c01186692aa5008e041865f0b2e0084381808f056a3c7c35c86b70ede001409440119d9200e4098926300423ce401b87010106133401c813109d613a401086830046113c070808d002201c2011c71b05ca0f2a008c741021604c400880210fe61a0a008cf2d006e00e422780210d72454c14581430046004411f82b682871cbc07082c105e60f3435386a106960084341803909d6020c0a1878f0efe3bc40e08db282871adc1a88f3c8253511c43b410b80421a2404181cb0072008438086a10d4a13ac27481f1134d00e60a480391d8e020c01081c91f1d00e609880050106042c01c84cd0e021a9496685e1093d042e00580830b2e1ae435b84292b6204a422f84551da63d742f081090216460a094c00b0d7210a4ad880830d6e050c2f085428107064c041818f00731ae4214800b00723db2046c26904d63cb49f58f1e810704c435b934d026204a47b684e9090202340418f1e82ef0084341414982ee04c2094c13102520524931838900421a0c32f84e90d721adc7b68f711df2033c8958519083e398400283c5211d05267a7813124c604c40c781291ee206e4350872109d2113c02b80210d721adc01b8f6d1df23ce428c80cf22560384161841f00de398c5a5873b0b460712094c02102621a0c27581c3029204a47b8414986760524a0241298d421c847a78131031e13a40ef8f6d004204c434184e909d6070c0c787010d4e1c0c35b8f0f1e7206f4962812906f207ecac18a911e6a10041e68ddd05923cb20efd2631eda1c0438185c903fa2d2c0b78125025e133a0e1c13102ee04c435b934d1e7d064e09886b72699063e09886b702ee4d3476341778d6e3c2c274867282873d447aa84591d8504c60108688812f24ac699408f80421ae4381820d219e08e2046c0530d724b6a01cc4611eb5008601086b70ce615247b6402180721c0c35397510186030405b808b004200440478023011a434cba586ef065605dc1f483dd24564b940a181311dd23b6c75e8ed72012025c76c41778022023c011808b21a65d2c35c9563003e05da067d1b92bd1020e35c86b72b6e1e2c11591b91d21010e03a8042807300e40c9818e8073077c00286b7089e1c0438186a5218a00e47a2835507ba05e478788670f2a020c09784cf019e070c0e58f050ae23dc40b88f6101fd033e35b835506560b9c35086a71df20d2c40f824304e21412041c6b706aa05e4433879510c21ee4787832b218a0f7417387010d421a9c3818083019e5c640e18ef90696090c2828263103e09c2067d0c50d7203aa01cc0cf019a1a8435383e907c237e40f283470071077e35b800283270c043a5418f8d465f9c66b4183819e02fc70841778d721adc11c881680731c0435c87030d6e04bc01c41698ede3b7a01cc1690071056668a8830827b20c437f88830425041e37f87c11062220c3e286c50bf6064caf290eb072a536c95693790306041c33186610a3a07e204fc09f01421a5418a90db29a65dd40ac855082430d840e8838f0ec9)) (q (ReplayFast.packedGroup 6 0x2d46cb80511d3e42846424051811a008c02a800901460a2cbec80b51a8a365c1878de1072a276413a805106bd02d600880550046011c046800901460a2cbec8de11a8a0e54bff8104814f0c1c1ca89050b8614e4ae691bd2be24a7c43f812303ba12f40db40a38022008c04680550012011c053893b014637846a28e9b072a03fa051c0a3014e015400480472362180cbda95d306a21df467d8c45222e59bc8fe40a3814e028c05a41059d3603fe4828e80816b008c0468055001237846868c530efa42846f140a780465f6467140a3871e023435e804727a65774399821f0a0d008e008808d0012011c04c893b2ffe03fc876808c801302340bc886b0fca217c94e8867107621843e6832b0d7a0154023816f0146008c0538cb312d232941b093b910924eb40d682c501ca12f405a81c70f321dac004820b02a25fca053c08d02f2028c01197d92066029a011c011008e028c046817910c21bccbff81092fb2008c41840a790c21ee402a8ce31bc2365cbd793950612041a051c011014602340bc8055008e041449d80a71bc2358c58a8ddf085a06ba053c105014602340bc88610de6042c0538d75029e35fa053c1f5008e0e1404686bd0506029c34a410b8022011c1c2893b011a399c74d8d9703ea14e414186952dca433a082c0a3011a05e443587e510be4a74433883b10c21f343dc832b0d7a011c0b7810506c24ee442493ad01ca06b417382c5097a02d413a97f70e4904160088047011a01546f08b151276377c2168dbe816b0e3cbce83630d360c4c18881510ee24d8441381a7016a199402e8636814702340bc8861008e52a410f91b110161ee49ca95e701b604240468b071afe517429c950481274e7c43587e510be4a7443087cd300257741b093ad277221240d982cb01ca12f43cc4055811a01541a9811916ce007c10f93d31609015602a94a9005e5efa02ac011008e0154bc286fb0119015604686fb00aa365c533849a80ab3a6c046811916ce399c00f853900a902360468ea10e7a028c0498e9d2ebe39140468ea10cb239ac17d850881270044049893b008d03de32c86f3281e102c47840a3aebe0534722808d1d42196405194f51a8d028e722808d1d421964baf814d0692366c3798093008e0e14baf8e45011a3a8432c828303ea044c34a90cf2cae3792049d75f1c8a0234750865914d6011c0b78ce5045a024c6a383491b363c8c75288992c8e1a6c185830d281e105420f842103a61d7c0824093811a3a84672822d2ebe391432c96490f8203dc0468ea119ca08b4b2487bd0ffe1f6c0498e9d2ebe391432c841b09b226dc25184b716ed024e67280a31b360234750822d2ebe024c72240e180225ffa051c0112ffe011a046d7d9008e46c4bec80471b3600bc0b08de52f6a52a42558b66810f0dfc18a90db06e212d4142815501a5011e043800301c2021c0018aa50ba62d9c0518aef008e196c116886f29e9011e0468087008e000c28f804a81d30aac2fd93d102f6461a051c087008e000c36a85d316ce1bcc5528b491136594c025408f883a002a043c0e9021605e40028b67022e04fc047886b0fca021ca5a884f0146540c10f853e810f03a4002825d022e023c024821f0256021c7334117811e03a40bc8861000a2d9c3798c0917e2053c5f1410b82f22184405808d17962c546738dd281d3011c06d80e8820f21ac3f288610f9a5ec49dc88052f3903ce00894ba811f036c023c0f316ce1bcc023801d16c22d8c047850481e7174c02340d7820e04f2023c08d008e377c6f2808d1796093c58a40cb800a2d9a023c0471d3a301c5a5901f1cfd011e0238c0b03b6032c0b08b671cd604949478e848197011c75080d71b36032c67280f3118e2d9a079cc0b01e6351c46b8e8481e70c543888e848197011cb4f8c0b011a196c07997b3019503ce116865b0d2e3a9419184650f7a2ddc3ed9514808f035c02380f3000a2d9c074817910be4a740858c0921da2e5c34a950917f9042e0bc886b0fca21a4417858703b64c8c1c4869529be3a048768cda81e703a40bc886b0fca21a44178bbb1b2a076c6c5853303b2566c5b3404781ae011c5dd824f1afd011e0b08b670d7a1bcc301808d0212012410f80f317c62fc485185390cba3dfc5cb8047175103ce0b08b670de6180c12780f304f65834813963081e7023412e8047204d035e18480f3043e4e543dc87df01ae4e543dc87df0f8221ac3db929d06b605e4074816316ce42f4bd885c9275903ce02480f3272a1ee43ef830901af302c0ed95a30f762d9c1c4838b01ae526a079c0490eae302c079816116cd03ce0ed81d51d09035e36c8d46811b03cc085808d01ae000c0bc8863180e04645b386f30252338408b8e40821704a406b8003011a04645b380db0226042c0bc88610f7240cc8ca8d968253023409881291f36035c00180491fbe06ec06d81408263035c0018049043e04645b386bd028d04a609480d700060464786412981ae000c08c8b672006511a093c3890cbe440a079c0f3011a035c001817910c204645b386f3024e16840178e810ec238da093c0f3011a035c001817910d220bc08c8b672b42511c1c4865f1166527c0e884d32ea6175a079c08d01ae000c08980f329de19c402440f381ae000c08c8b6701e6042e67180ff994a468c61340f38b82023406b800302f2) (q (ReplayFast.packedGroup 6 0x5bb40a785290bde59442cb8b7913a24c820a7c179247505260a481092d52052404c817910c243b4a7488311caa1bd410f800900923eb4570414981c20466058817910c244040588049043e292c0bc88610c1e32e479b811927522b4a08ccd092741044618c858b1ebd03c61fb909681df1964b8e40d1a95253bc15880d12fb1035e00486f504f90356002800902f2218c292825d297215f4aae8c6481931abc08840ab821234445ef8dc3285232d204dc419001501e62a080148083087c00f8002805713e4a2095311106052c40e80d51e35009650b8541001602ac0788041112600940208a1701ae150406493830056005c204894b0da208dc2f6863902324c42012c04101e2035c0558a170a82002c4498079004a4e0a03cc2d901ae16bc2d680d301de01040788a170bc602ac2a0800b0192224ca189383005600a400b95ed029e06640a482372d65010606b85ad0b5e285c2a0807900820b646dc4041942e150402080f101ae178c2d680ab0016032404d97ed02ce058c03d89cf0026005c0a78493033205d443d88451721059e50b85410a95058e0b1816708a241ec8f08295246d059e9199075052a47620b1d23923c60a548414149847204bc0a496f923c63ecc22f91d881af035c36887210156252c993976681af595436887210156285c2a0800b01ae03c4bdc889281e3285c2a0815081af1b44b60894b066a035a055c0ab025e058c4a58133069d02ae05580f102c70efc3688a170bc2595433f801d13ba079cab1828c81e31b4450b85e12caa13140559767143e2974078922e8157252c0558f8902c502ae50b86d10bc2595433f982102ce02ac13141678136285c4a5852900121efc408908b118a058e50b85e12caa1314c1086d10e42179c06484ed284604ec0b180d2815702acb0a976682c70eec1c34151803a10a20a7c09b0da2060480089c929c6059a0a6c2a5010505262348f92828f073c3f6401180224aca088c0110221050e00894b2828300443c1413d8022545a09dc01107b104ce00892fa80e70044039406580220192098c011127504ae00883da8253004475f4119802242ba08bc0110fed042e0088746820b004440340ff80224d1a072c01104ed035e00894688197004496f40c780224b3a05ec0110d6902d684993090499014e0bc88610f72014ca54821f17e5029eb318ed480a7001436f95b7211e211c067403b89ae0672011c0510c061b7c002800b01b602b4a54803b00a610acbc894d1285e3de432f89132dda4d3c10f94ef013a036c01782cd05460d44011403ba8ba0142011c03b00450146021800b00a21b7c21480a70a76107405a40a78022010c04c80b1014e24ec05e40a78086031c9cf885f0f8621843dc80a701321704058816f072a1af4b2490eb045e536c399879b03d9031e0218005014e02c406386e710c221ac43187cd0fca032c69c8e3521da4dc432c852519b2087c00483850206455c6c440cba7522d1205ec0051a7240cc64b40b586ae04ea053c0430016014405a95192dae029a05ac011008602c449d8098814f1b84a9d8861106e1ee4b90841b1842188201fccef2b72324201ec005156e028c430885f10d61ee43e687c30fca2a34aff803d064200fc6aa928119fd00fe1e983d101ca00143618a032dbe0ccc0d482c104ca00fc6c18da7014e4a7c43f84bd0439010e028800b2792001405a80430516028c43587e510be1f0c94e88610f722bcc46c9193163a4ab4b2496df2ed20b0413282268087001405a86bd0de6028c43087b9008605bc43587e510be4a7457988d923262d3456d8b1d255a59241e88da92a9a06b414b82ed05d212f4851821c816b00145ba4043948a010c87595f52b99028ea5f890c8113355443b8c2880a31bec1f9800b01120144024821f014614f46148d488147012410f811907e6028c7bf8d548147012410f83f3297e21843dc80a32282592469940a38092087c7bf8bac811b0fcc6a48c0f267e2d2a028c3f300a204645ba405181120fcc36f83552bf252fc42f929d0dbe002c214854d249e01448c1408980225e14008838107e6046400587070f06199c004821f01121af40468bf52de62f9a046c01107021c1c333821f07e6002c0468c291a65023629d91408113305c73b8e530a760842028c01107060bf4ae295170011010e8758d32804730c405e8da927c9008600e80110c062424a5493cd269e5eac010802300e652a4b2681e30cbe51743018909085631340b080db000204241c48047131a0f143ac906b1e8e4e8c93084a10085011ea2e868908ea5ea428240238042180c48494a9279a078c32f945d269e10acbd5816101b600041c497db078a1a2484788b08043180c48494a928ba4d3c21597ab189a05845bb802300020084bed868908ea5ea2011c01100e6036c044400980a22c640048015004615140088b3b0046011c046800b15de2d242828b552dee204c3e096b72f0a2b62011c02301462d8c227814d16aa002400a8529169213cc37995271675028e0288b18811b014400493351631020637980d680ab027c8be4051801205fc028805515b22cec32e86f3008e08b428282eb1f9a5a1419f8aef06fe0c540409435169101561458b3b15b20024023825b16c25b540658b4900a2107c51480f680a32d8c011c01d0013032c04680090046028c14597d91a8a) (ReplayFast.packedGroup 6 0x44c0228651050a0642022c02106fe01040288113021608e4b2d83150072197c336808700860e2426a91810ed2511c43b91e8808705e443587e500720f1401fc03f1bdd01068cf802180820084024821f0c0653bc06d8623059a04242088043008a59449e98861160e1ee440580590646014c01e869d29a2143c32f96bf1af90116021804129de0084166804901b60584006821f008a014c09b93d3124a3612022c02f0539010e010804129de0b340b080db0092087c00680670f8221ac0bc96512dda52ac3724041800a00e40208043047634fa021c0390082010c01080470702003474780770282012411e8045011a14a40ca408d8092087c01c8f7f012e57ea03bc021008e010401c86df019e2b2c051808d10d21684b5f8905105e049a020c17910c21ee401c804702261b7c03b8bbf00824e5203bc17910c2202c3dc8113007201dc05c8d8280ef00e4673981d1b1d011e01c8047016201dc5ba40b182f221844058039016203445df8ce71b1d03460bc80b110c21ee401c87dd303a311c5e6817910c21ee4010828b0a0a00e448f8bbf018f4e54110809280ef011c010869507120df418a828302f221ac3f2885f253a00e40068e8f078a568432f9729219e0b9c1e88dd7033e04540414047807208ec03b8d32807b00041c483c50cbe242a010c2510092036c0108505007a0894084804702f2218443187b9272a0c8c6c6869703e60402023d4ef0ce25e54301800d189a52140b086df00461b743118001123a0ac40638561027604ac0234059ac924e5417840218a0a00f41128059004205e4430886b10c61ee43f283230d2e036c08481f301b604240b08505044656e41c4880e8043016436f83510c06003401180490c4652146da802125310166a77851500464f7c0c197ab074a000201ec049043e00340b0969510c21ee443d8328801b00e4068800d00864dfc02c80d10472034401c8059000a003436f80cf003e01240b789d90cd239bc10a87450c7a1aac7d58645007a02aa058c0391cee2c540588bf4801b003418a8c3b00b303444ec80e70cd2020c84e8e8b00921644737400d801a1b6c068805926fe10fc11c80e10091016636d8609017a3de4bd394b709e205e408480ef030a30ea006c00d0db60b3c02c89d881cf0aa41c2804880b304c40a082a90091003630486db017a13c40bc80d10072001408491b901de0164073800d2c4a03c2073c37d1f3e0a0c094400d8c121b6c05e84f102f2218440587b910be034431585050072039c35e85a11cba29446c78e3b0a22143c114983302464f4c20982030019039e00280d10072191440587b90c5614145438e771ca6369c74985110a1e0c2411486c102464e542098855044200362ff800c80b303440bc86090db602f42788005021200e48dc80ef10d220bc430880b0c563de42b694d30c8a2764334827501e21744269949f2742016473b8e53093a143a02cc869105e17542e880e710be205494e80390d7a56249a082d112821994493882700b2149a078c039000a05e443087cd0f721b7c7558b0707f20c24bce80411bcd03be430881d007200243b484b70aa5035693284772f510346304958f13b224243be93cc816304fc6c140ad8ec6002204cc0392f5e32d202fc16101a100e608c8039013204c40584039823202b409880d5015a05e4430805f043e1ee49b89395007235c206ac0ad00be046409880d480730464307837d062a00e206ac17910c220dc10f80ef149604643dc860f06824e541918bb5060a0df401cc69529a6050401c40ad82f2218441b805f043e035440587b9000a046405680ef01e237146e08111272a041c5e340f180be087c0bc8861106e02b4077800510161ee408c80f1144e04449ca832317da35ec348809f0d2a0ec4b9340f180be02b408480f10d7a017c10f817910c220dc05680ef023221ac3f28869105e202c3dc811f02220c8c9ee958b12062f94186830b0846105c2858695229a195c1c48be90e660f141e98061058a075c10d411f82f221843dc83f90a7204060bc88610f724e5413740f182f2218410f87b90dbe03c49ca82a081e30c5408c838502f2218441b80ef10d61f943dc83232b161a7408f9067001240dc2aa859d1c7102b606a817910c2017c10f8a4b02322c545a5876102f221843dc886b000a38d49ca83231ae20c1434a828307120f54ada8be10206002202fc0d502f22184405800502320124a1f80f10016053c0048393162a017c0568b4b024238d408081631ae104860bc940110c1017e06a817910c2202c078800b029e00241c98b15000a046402483850f9a1ee4431866701c2017c71a81211ae103c608c80490262053c0784107835e3572078c005089e0464024943f02f221843dc88630012017c0b180f118de3ddc6bd40f182f2218c06a805f10d61f94434882f10c2041c6b88c3f160e3574aa095a90e6a195c078410781aa05e443087b90c1e4e548d18309020e19f20b1c11900aa01220a7c119009204f61c2813c81ab007c08c838102f221843dc860f043e053c0b1865902ce050406a416782f221843dc821f029e058c52587611695058e1a993951ae1053e10f817910c24f7420f835302f221843dc939515fd05260a1800882331c5408c814f0f72052430786df04f1053e0a4860f10c2220c0bc8051013213a49bf8593000a)))) (q (q (ReplayFast.packedGroup 6 0x284550800121d61efc40887b70f860c1c09780150dd24cd429489cb0a2213c42798b871772081c12180e5022e0cbc1d78399180902865d28b9f1756223c5d3409f81fe47ea04ec055096902664978000810f4d44260923f010e490a045c08b23da2dba045c5a5011502467e391c904d6489a045c59d16ad01cea03800080db00740004069830e497a033c0cd265d009e244802680c30144008402383b6008a029c11b00e5013e2889569107900b634c91cc8033022c87a400d809e03ca004c055000a01440048091016e030406180c5003201b409982ac801303840288005001a0024033806d00d21344b82400d86fe0a141bb83750d62519a004c05100a60dfc0598009238a27f44fb802d06ee00348b284b0801300249ff806c80130184028837f001203e407d80bb06fe027404c9448813b0dd404cc64b0d0d00260698291037e0e84004406183ca07aa029c05300c201a2036c05500a201b201cc0391f19022e7c3808b21ed003e099800f009204cc06d96f904722914214803923b1003e03c800e812f1bcc155406f889e01ba049c44f0879002e21b800a811b1144005408b88aa002a044c4590015021e22f800a80d701ac00540778872002a039c54f0a0500262b8800880db15cc00440698aea0022033c48f00110186248800880bf158c00440598aba002202ac15d0011014e27f800880a31644004404f8b1e0022017c02f093501260768000808f03140c14045a05e2232021c6cd262d0106045809e807f45440cb403d800a39da01dc10902bd009e2c180268073183c45b4023824a4a3a010c02105b60052010ce0f08f2274a00fc6d505b61baa00dc2390b79000e01280018002000a007c0012b9d00360ad80088003003400d94a9043e003c9e9806d001a006ca54821f27a60004007803d1afa222ca68400d8002006ca54821f000a003c6c493950f8221ac00282548003006c06d801f02f2218440587b90002006c301800d004252a4626821f29de001400785050dbe04241fc8539013a00bc311831727e65ed405e82a3065a035200fc01b000200bc0118505000a0034000801b0c060084a548c4d0dbe0d44bda82a304ea087c00781310c4600ec29c80d4803700840008385001e006ca7f82fd0286007c07581f5047a433c050804f04fe26e40f2824080370104004801b008a010c2ce80392a521af400780050c8a003428296952b6a4e8ca23886110ce217c16887b9102a011c6b38ded13e6370c9e993af073608a40308221007e249a023c00f007256d41c78b08808b0004098802080870004145800f007229dc5838de72bba4f4c10080928037000402080090072003c0028645004200347598e530d7e5944098857f10c23aac9d1881d0ed200242bf80050072003475986bf1cee14e400d87868083008409e8000807f161429984fd25ee125c24e84db043613ec2fe843b07f9000601f8001000a00e40448041007e003c00685050072010c0228da306120e646b786fb1bd901160218041267a1412021c03f0002003c01c8cff05664f4a020c03f00020014007800d0a0a00e4677970d19d500fe01081650002017c0104001800a003c010817910c21ee4405803f0c061894bec816501b6188c8e386550ca2000410f85910212104432f83891bee0f14278908f0a1e5e7a01fc005001e00e4322817910c6141437d803f0082329c9c781f2808300140bc8861001e00e432286fb00861ee428280410131010e01c949102b101060bc886b0fca21843dc850500725cf44b780c6807f394c6bc8cc5057e370a007c005001e00848d896ca8053085412f94152119003e014800f001a141436f803f0df608e41a880412aa629a2020c029007e1bec36f800f00420d4411c800d0a0a010435986ad022e29a2020c37f06e20f241bb8d6105ca0574a27403f80521bec0108019001e00a4bee976b007e0a14be98db9126a036417386df00720dfc085800d1a7a14141a891f32d2a3494039886b01ae313c3f28d150cba02acbb48c9c807f003c01497dd2ed65f4c06c802106fe042c006850500721b7c1b8837504720d44358815d23fa194432a89e50b7602bc33f84ad01f245a2014c00f008200841bf800d00721b7c141818d026200a417b82fd05fe0f241a881030d6247f400497751f3e52b44f280af0f3e4af432f867f02aa02d423d83750a520e246d48e9280530a0c3da8857020608f2007c02106fe042c0bc8861103a00841bf965b062a044c006850500721b7c02280432aa60a1c014859102ba13540d08389007e165c448800f26f651847d7402980720034010817910c2207402280290086554c18a81130dbe1da401f8389096a0554b75403f82f221ac3f28039007d00a60bc886b0fca00e4089802106fe596c009802905721da41c4803fab4200fa021c17910d61f94430881d0072044c18a802106fe14141bb8371029605741c480090086197c32984872912334cadc8b14808b0dfcb2d831502060a0c04f94d30012581cb93814b130619b432984872a5252242ab8e770b3a2d2a020c02106fe05bc2828039001601040288179062a596c4338795008a0a2c081828300aa027c34a821f2e4e0b9c136827300d601a4098856b0ed248949c59086808b01040288315001a00841bf80470d52183468d8fb5008a0104028811307660642023c04100a2) (ReplayFast.packedGroup 6 0x30dc0ea8cf70de60074699976700361ab43888c96801b0004012802118fa00040078033004a008469c8b47162a00fc235801d109600f473d81730f2e13e40068cd8807f000400780251a7200fc021884b1cf500fe00087c50f7255cc00e803c80430004010801d169900860108033009a003c000884b007d01360078b150042013463f8080809b1964632403f801e2c541ca95730f6e1f0c0218b4e804300040078b15006630dc00e884b1a6634d401d8c97007e0084024c6591a3900fe000801d1a661bf42bc909901e633da01dc6f301d100ce282800100662d2c6969765000200740128b4d16a6025c02540338076003c0008b1505ce076c69686d5006620ac37585292c36176201dc00f162a076c1eb87df0067003c58a81db0b8207dc01d87b900da00cca37403b825e1bcc0558edc80672d340078b47162a08ac7bb832906462394a918305000a1c445a9402f801e04bc52083448043003c58a86f3010249e461b401bacf65c2a00ac00f07122c545e28695186d003e00080150a5201ec1a68505009201e4084800f00360c1c00e8021005e48441918b4b004e1ef43dc87db2632397430e82e316b500be0178aa100020074002801b060e003c0248079021200bc282801500f61ba42948aa715462aa4557803b09e61b3c37985a10cbe561c0b98ff10bf210d4555401b80360086000821f001e0074010807c8037000403d834d005e5094007804900f2042400a852928d62baa007c00100360bf400e8033014e003a019c001007e006c17e801d0a0a00cc229800e807f000400d82fd003a012403c85c5001d00ce000801b05fa0074002804900f20424017850500f60d3403f86f300665094472902d10f500ce000801b05fa007403d834d01525634159401b80020054086801a804f00145a9401b8002012403c8109005e141403d834d002a14a400d804d004e2d2c002801d006650945a388ab148a094cab94033800201ec0248027003a001401f834d042a00bc03c80af025e141404f83ef0346028c053921b219206d40584027800200fc03d802f009201e4057803309e2042400a8529004e01c4027403f800201ec017804900f202bc01986b3069a085410b837711a2014c02f803e804f0004046804900f204240178095024a548c002801d14f6009c5574095811a223c19f408d800201ec017804900f202bc01986b309e20d3410a8095013e0dc400e808c813f01ec017812f0a0a4dbc7674095805e2542046c001009200bc03c810900f6005429480a10a22204c50380b6806700040248079005e005403d834d0dd2027c01980e480ff00bc455887701510136000807b069a036200dc001009201e4084802f025e141400a852900fe01345a58005003a0bf400d88e5115617ac5a3404d800201ec0248079021200bc0978505069a001400e82fd0036239443d9425009a56f203fc001009201e4084802f025e141400a8529040e01c4002801d0d0622ac52286890cbe134c1ce8b47083e049454f4049800201fc00a80490a8901fe000801d0a0a01fc00780a701361c9a007c239005e04bc79090d7001e2914163887a80ff000403d8239005e04bc1a6807d21ae5094522809510f501f6000802f00f60d3400a85290566029ca638944805f04cc000801d000a01f4084850500f60d3403f8aeb118a2d345a9822b0cb21bcc1a4902d067e00bc56a407f80020074002807d02120054294808d0f7a1efc3dc87db102201fc06580511f96107c5b48b7500b62d6203fc0010212141403d834d002a14a434c8d5900fe054c20f961e811b000400e800500fa0424282807b069a02346ac807f016a0522046c001003a0e0c805808c8043000417e807b22920084282834d1c5a066a046c00105fa01ec8a480210a0a0d34171802f23360cfcbfb909480fb042459e807d0002007403d834d15d2141422e88bf272a5adc19f849b15a501f60008005168a005429487b926322ce203dc001266a0264059807b24421e44007942500fa232a03dc07b0a0901f604c81aa80f7000403d807d09e6026400280b3002a14a405c81090a222024409929d102a1f04131837b17160fac8fe8e2930ba272c57a8af915e251042d08631309d01f605c8001000a2d4c059807b025e2d2c2d090fd00ce4cd404c8b4f15d60984465407b968e02cc4a880010a0a02cc097801d1c2a08e422990c6802f5f7c16d807d00f643d487c80bf002e023422390f68177023c08e40b98166003c09790fe816f35cc6c78153188502d600080150a520cf2059c0011c2a4cd4059892f003a0e0c00a854503de164c11c83eb0a0a23cc2fb40b3800224bc00e8005070600542948079266a042470a80b31ab202d405c80bb016e2de46198b6a8177000408480150a522d2c6198b5281730004084801d000a00542948b7518662da205bc001002a14a409640b582122b5c5a38b5f16b62d64379822d083e295a059c005168a0004084892f003a1bcc59b8b411ab22ce459f8ae909e6495c43840899f0e022487b40b1992e28c466c40af8e0a00fa051c001069a0fa40199129040d00fe000801502760414b2295f30a8a00040519335007e04bc28282071d9e443c11c9485041a24744c840a380024cd405140ab800a22aa051d4252a461e4443d830f000a22ac36483992f4a090c1978f310f8902860008109266a)) (q (ReplayFast.packedGroup 6 0x1b14384804f18ca1964015966300c215fc7cb8081002900ae02780ab00021b14b9595d1186e310418a865900021f2c198857f0159009e00d8026805304c4010c1090f95006e002801b168a141411585890059006e282860f0052006c010837f1ab2588441c914b0af2020a010c01b00021b14282822b067e0214ae887bd2d0201a200dc0010d8a1414115801b067e0214ae887bd012e1f6c968401b80520084070831500021bcc5c18b3d0d2a534c1c4801a80531bcc014812517062a7a010c00500520494010802b17621bcc5c18ba280570014010802b0a0a08ac69594a1005b19643e5402b8de62e0c00086c50a0a08ac01080af2ba233d4070810915e21f2c72780610056347a014c5050042001411592e9005a08acac585fb0df2196c0be80bb0652105c21187b70f7e1f04408802916be17ec27982890d3e14441828529007e02c43548c9f1a0a07fc06640299106210436280010e1a18cc017802909e65442017c30d09ee1cc2016c22b02d900a6441884100021c34319863509720174123814701250096000824b072a579468588850d36210a001c37d0005006e0a580550882167441188870e2500660068bfa8023001c008400f801a2eda000c505001602c401f86610cc618ac384865f0d021a0c00080fd001e00cc029804708e600a4022972905ee4ca4016867900ca028c0d2865f021e015c0189039006e037c0e2873b00dd003e005865f0d02000431593e1006a003c0878fef00361c2c7e9400f8cbe18ac9f0805700d6006432f868300da08e434c800f05aa00ba00cc025001600d432f862b27c21a0c17380b1007e14a403686610cc60a2cb94932910fa1c2c33c83d1003201943ef9039224e202c2a285c10096087401c9387169900ce4b180470c9e182c2264031a4ea18c49034025804a1412017d1b70c624782012c62b004a53cc055802500da00bc03b8429013649d2012c025016202d4036808b0de602545118096805b197c34186810c561c241c4870b10fa185c0c380c90c9e194402c814c8053197c3418709001e031416a80670cf21c2c43e402580421bcc32f806d2c7e01e406080af00be17ec11585852c050086195800a80070354001401f8272000a00dc3390005006619d8002802f02c40054011801a2e4a005c01b0005001e003812f0a0a0894005810900da027c14582391dc242b4061865b2c8d002e001801b00a6000c00d801700161414175800700da004200bc0331541004611283290f7a1f6c0088aa9011e23ba008c22506521ef43d4858b1f8602ec59f400b800e02ac282808d0b16004404580130176002a009c01f000500462828225015200ba005c06d0129001e063804924421e44002806d11562914379803b04664f4405285fb15420e5c612918717064d8a001c02500da000c0a29115002602644bc945b0a09000e04c80070006002c03d83070a0a01f402888cb04961c2401480bf0685002e282801115d6002c5a74011802e2d6c576800b8022002c01840178006005c2f48030802f0064379802109e614a40368af32a4e2ba2001c0030022001c00b802d01161414578800b16d500b6282802d15e1005e008801700621412028c07f00fa086446540318022001c00c802d800a2de446594152232443c01480bf012100660028af8802f16840178b5b0a0a2bb4005c24b072a002c8fe4011800e001401082db00ea426c00180172f3603d42388681019e0a2c0088051030e018a00bc10d0041002ea0a9119221e0242003c099000604bc87f8007013e4884a128071049647f410c941504c222ac06891990172029a003c12f013e1e4405e90b28007026406b80210166000c0038a2d0896032c0438fc6800f00840508007284a488406b80b301c64904450824b0f21001e01080a1025e02cc00b8021014204bc06b90f3000602dc06990b30166032c22590f72122022400c8f87005a037c69385e1245243f40188521005e2d6c57680dd0016001a06bc0a1025e000c87f80d1915650941ca80c68143038400180bf0006028492440a780ce0b84923409b811e026c053401f81a202d2000c01f0001003e007819081ab055c00040d3801e5132025c04b00010346007832c819f003ca2c40cd801e139a065c00f1ac1031e007953e818b003ca9640c3801e3c0a060c00f0b3500d601a8000817f003c2f240bd801e0f3a05cc00f12a502de0079770816b594c00040b38a820002058c6d5000102be0078d068157003c58a40a7801e370a051c00f078d028600783c2813f003c0fb4097801e2c4a04ac00f163902360078a9a8117003c58d407f801e2c8a03ec00f163d01ee0078ae480f3003c6884069801e2b3a02fc00f1a1d014ebb2800080930a7c000401d800200740248d32809f00345c2404d80021bcc61b801d1a66288c68e4043801a2e9201fc6eb000100f6000852923dd00be0078b16805b0004007804d239a00b401f8005003a4afc09a85050a82010c115803d00aa3c0c0178aa8809b00040078005003a1bb409a82390d5a010c1be93cb05f21a22016c04d0002007411c802c809b013ca69804c809f000435686ec809b001400081350087003c2f296e6807f000400e803f0072493201fc151000100f60458068804b04d40004021a57e000200dc00f069d00365a38033001a009c5a58109001e000458a88d703b6) (q (ReplayFast.packedGroup 4 0x242e0810916b6016c3b08b40800701b4001400980da2d3400080ab000a00242948073007e39ec5ad80b1001631e2004c0010012003432c80491c61002600286f30dea28f40048018801b00145a985c1021220c45a385c102124c62005c52b0b4217a4026400780da01240008b4f000a0004003808f16f228a4379800b0096042407b8b40801700049338188800f00045b84003800201245b84001802201b400280170006001c0078aa916ea1b14000813102122da401f8529169a01842ce8b59167e39b4400839c8007000c002806d001e2dd2001c16f001a04942c58007001e000c3dc880b30ba0ca419287dd043e1a74288803d00da05bc0068cff1a7e008c1228d488007000436288830e1e0e3c003862b00160e24001833e800f003c0368adb000e003c00a800500da2dd200ac50500da002c008800f002a0e3c1c4800f0d322b6c19f82eb06fe0c5404e837109522cfa00ac00102d60bac56d401180da0254007c60f003602ac01386c50002005411595d1001e342419f802101c20042007c01b0156009c00086c5002a08acae880250c5600740068043001e2f84058837d003e19641778330803b006c055802700021b1400a822b2ba200940148659003a35c434a80412e4e0e24173816a805300541158028802b006c05580270002) (ReplayFast.packedGroup 0 0x248001000e004c5b580050002000c0248b788007012400080030de6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32459 : (runProg 6 (evenMask 217) (s32459,get4 s32459 0) p32459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h52 h64 h76 h84 h90 h102 h106 h107 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32459 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z6894,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4481,Z7605,(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5023 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R (R Z5663 u106 106) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z194,Z3881,Z7026,Z194⟩,⟨(R u117 Z1056 117),Z4672,Z7823,(R u117 Z1056 117)⟩,⟨(R Z1868 u116 116),(R (R Z5163 u84 84) u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z5790 u107 107),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4071,Z7141,(R u1 Z389 1)⟩,⟨(R u120 Z1228 120),(R (R (R Z4816 u12 12) u76 76) u106 106),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2128 121),Z5426,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z6270,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z677 u30 30),Z4316,(R (R Z7390 u52 52) u116 116),(R Z677 u30 30)⟩,⟨(R u126 Z1541 126),(R Z4908 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2358 62),(R Z5544 u106 106),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3471,Z6734,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,Z6925,(R u65 Z28 65)⟩,⟨(R u26 Z866 26),(R Z4547 u102 102),(R (R Z7671 u52 52) u116 116),(R u26 Z866 26)⟩,⟨Z1731,(R Z5060 u84 84),Z1731,Z1731⟩,⟨(R (R Z2586 u52 52) u58 58),Z5691,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩⟩,⟨⟨Z290,(R (R Z3982 u12 12) u76 76),Z7060,Z290⟩,⟨(R Z1102 u30 30),(R (R (R Z4741 u12 12) u76 76) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1940,(R Z5224 u102 102),Z1940,Z1940⟩,⟨(R u121 Z2949 121),Z5826,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u26 Z446 26),Z4099,(R (R Z7170 u52 52) u116 116),(R u26 Z446 26)⟩,⟨(R u26 Z1296 26),(R (R Z4836 u12 12) u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2207,(R Z5456 u102 102),Z2207,Z2207⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z6395 u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z703,Z4347,(R (R Z7466 u52 52) u116 116),Z703⟩,⟨Z1579,Z4953,Z1579,Z1579⟩,⟨Z2407,Z5571,Z2407,Z2407⟩,⟨Z3525,Z6764,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,Z6948,(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4584 u106 106),(R Z7734 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1791,(R (R Z5105 u84 84) u106 106),Z1791,Z1791⟩,⟨(R Z2663 u116 116),(R Z5725 u102 102),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4010 u12 12) u76 76) u106 106),Z7082,(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R Z5260 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R Z5991 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z531,(R Z4158 u84 84),Z7258,Z531⟩,⟨Z1376,(R (R (R Z4854 u12 12) u76 76) u102 102),Z1376,Z1376⟩,⟨Z2285,(R Z5479 u107 107),Z2285,Z2285⟩,⟨Z3357,(R Z6555 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z740 71),(R Z4387 u107 107),Z7515,(R u71 Z740 71)⟩,⟨Z1600,Z4974,Z1600,Z1600⟩,⟨Z2454,(R Z5601 u102 102),Z2454,Z2454⟩,⟨Z3570,(R (R Z6827 u52 52) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,Z6981,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),Z4623,(R (R (R Z7761 u28 28) u52 52) u116 116),(R Z968 u84 84)⟩,⟨Z1833,(R Z5130 u84 84),Z1833,Z1833⟩,⟨Z2842,(R (R Z5759 u106 106) u107 107),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4031 u12 12) u76 76),Z7100,(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R (R Z4783 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u56 56),Z5285,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6115,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z641,(R Z4213 u106 106),Z7302,Z641⟩,⟨(R Z1470 u30 30),(R (R Z4876 u12 12) u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2326,(R Z5512 u107 107),Z2326,Z2326⟩,⟨Z3422,Z6639,Z3422,Z3422⟩⟩,⟨⟨(R Z780 u12 12),(R Z4426 u102 102),(R (R Z7550 u52 52) u116 116),(R Z780 u12 12)⟩,⟨Z1640,(R (R Z5002 u102 102) u106 106),Z1640,Z1640⟩,⟨Z2485,Z5626,Z2485,Z2485⟩,⟨Z3616,Z6866,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R (R Z6899 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z4507,Z7613,(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),Z5030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5671 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,Z7035,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,Z4691,(R (R Z7830 u52 52) u116 116),Z1070⟩,⟨(R Z1894 u53 53),(R Z5172 u84 84),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z5796 u107 107),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4080 u102 102),Z7148,(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z4820 u12 12) u76 76),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2145,(R Z5433 u106 106),Z2145,Z2145⟩,⟨Z3211,(R Z6311 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z683,(R Z4326 u102 102),Z7404,Z683⟩,⟨Z1553,(R Z4914 u84 84),Z1553,Z1553⟩,⟨(R u62 Z2365 62),(R Z5550 u106 106),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3500,Z6739,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z6929,(R u65 Z32 65)⟩,⟨(R u26 Z878 26),(R (R Z4554 u106 106) u107 107),(R Z7693 u28 28),(R u26 Z878 26)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5066 u84 84),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R (R Z5708 u102 102) u106 106) u107 107),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z3991 u12 12) u76 76),Z7064,(R Z297 u102 102)⟩,⟨Z1107,(R (R Z4745 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1950,Z5234,Z1950,Z1950⟩,⟨(R u121 Z2955 121),Z5841,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4115,Z7202,(R Z462 u12 12)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2242,(R Z5462 u102 102),Z2242,Z2242⟩,⟨Z3319,Z6431,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),Z4363,Z7483,(R u7 Z710 7)⟩,⟨Z1583,Z4958,Z1583,Z1583⟩,⟨Z2430,Z5579,Z2430,Z2430⟩,⟨Z3531,Z6788,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3822,(R (R Z6957 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z922,(R Z4591 u107 107),(R (R (R Z7739 u28 28) u52 52) u116 116),Z922⟩,⟨(R Z1815 u107 107),(R Z5109 u84 84),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2758 117),(R Z5732 u102 102),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4015 u12 12) u76 76) u107 107),Z7086,(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4767 u12 12) u76 76) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5266 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),(R (R Z6022 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4167 u84 84),(R (R Z7285 u52 52) u116 116),(R Z545 u107 107)⟩,⟨Z1392,(R (R (R Z4860 u12 12) u76 76) u106 106),Z1392,Z1392⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5488,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3375,Z6574,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),Z4394,(R Z7522 u28 28),(R u71 Z748 71)⟩,⟨Z1604,(R Z4981 u106 106),Z1604,Z1604⟩,⟨Z2461,(R Z5609 u106 106),Z2461,Z2461⟩,⟨Z3579,(R Z6841 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z157,Z3863,(R Z6993 u28 28),Z157⟩,⟨Z976,Z4630,(R (R (R Z7768 u28 28) u52 52) u116 116),Z976⟩,⟨Z1846,(R (R Z5141 u84 84) u102 102),Z1846,Z1846⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z5763 u106 106),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4044 u12 12) u76 76),Z7107,(R u7 Z344 7)⟩,⟨Z1184,(R (R (R Z4802 u12 12) u76 76) u102 102),Z1184,Z1184⟩,⟨(R u120 Z2073 120),Z5296,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3107,Z6134,Z3107,Z3107⟩⟩,⟨⟨Z649,Z4221,Z7316,Z649⟩,⟨Z1476,(R (R Z4883 u12 12) u76 76),Z1476,Z1476⟩,⟨Z2334,Z5516,Z2334,Z2334⟩,⟨Z3441,Z6690,Z3441,Z3441⟩⟩,⟨⟨Z794,(R Z4434 u107 107),(R (R Z7564 u52 52) u116 116),Z794⟩,⟨Z1649,(R Z5007 u102 102),Z1649,Z1649⟩,⟨Z2493,Z5633,Z2493,Z2493⟩,⟨Z3627,(R (R Z6876 u52 52) u116 116),Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z6914,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z4519 u102 102) u107 107),(R (R Z7625 u52 52) u116 116),(R u65 Z845 65)⟩,⟨Z1712,Z5040,Z1712,Z1712⟩,⟨Z2566,(R Z5675 u107 107),Z2566,Z2566⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3935 u106 106),(R Z7043 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z4732,Z1082,Z1082⟩,⟨(R u117 Z1914 117),(R Z5182 u84 84),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2941 57),(R Z5805 u107 107),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4084 u106 106),Z7154,(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),(R (R Z4826 u12 12) u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2159 u58 58),Z5437,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3234 u64 64),Z6354,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z690,(R Z4332 u106 106),Z7410,Z690⟩,⟨Z1558,(R Z4926 u102 102),Z1558,Z1558⟩,⟨(R u126 Z2384 126),(R Z5557 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3508,Z6744,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z6934,(R u1 Z36 1)⟩,⟨Z887,(R Z4560 u106 106),Z7708,Z887⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5088 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2632,(R (R Z5712 u102 102) u106 106),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z3996 u12 12) u76 76),Z7070,(R u7 Z312 7)⟩,⟨Z1114,(R (R (R Z4751 u12 12) u76 76) u84 84),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5238 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z5852,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4123 u84 84),(R Z7217 u28 28),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1364 u28 28),(R (R Z4844 u12 12) u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,(R Z5466 u106 106),Z2247,Z2247⟩,⟨Z3327,Z6447,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),Z4371,Z7494,(R u7 Z719 7)⟩,⟨Z1589,Z4965,Z1589,Z1589⟩,⟨Z2441,(R Z5588 u106 106),Z2441,Z2441⟩,⟨Z3546,Z6799,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z6972 u28 28),(R u65 Z70 65)⟩,⟨Z938,(R Z4597 u107 107),(R (R (R Z7746 u28 28) u52 52) u116 116),Z938⟩,⟨Z1819,(R (R Z5117 u84 84) u106 106),Z1819,Z1819⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z5741 u102 102),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4020 u12 12) u76 76),Z7090,(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R (R Z4772 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z5270 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3045 121),Z6054,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z621,(R Z4184 u84 84),Z7293,Z621⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z4866 u12 12) u76 76) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,Z5494,Z2310,Z2310⟩,⟨Z3382,Z6602,Z3382,Z3382⟩⟩,⟨⟨Z758,Z4402,Z7534,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z4989,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),(R Z5616 u106 106),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3594,(R Z6847 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z164,Z3873,Z7006,Z164⟩,⟨(R (R Z995 u28 28) u52 52),Z4644,Z7798,(R (R Z995 u28 28) u52 52)⟩,⟨Z1853,(R (R (R Z5148 u84 84) u106 106) u107 107),Z1853,Z1853⟩,⟨(R u120 Z2856 120),(R Z5772 u106 106),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4050 u84 84),(R (R Z7126 u52 52) u116 116),(R u71 Z364 71)⟩,⟨(R Z1205 u56 56),(R (R Z4806 u12 12) u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2083,Z5312,Z2083,Z2083⟩,⟨(R (R Z3123 u116 116) u128 128),Z6174,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z653,Z4230,Z7337,Z653⟩,⟨(R Z1495 u125 125),(R (R Z4889 u12 12) u76 76),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),(R (R Z5532 u102 102) u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,(R (R Z6702 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z804,Z4443,(R (R Z7586 u52 52) u116 116),Z804⟩,⟨(R Z1657 u128 128),(R Z5013 u106 106),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2503 u128 128),Z5645,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3647,Z6882,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,Z6920,(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R Z4527 u102 102),Z7639,(R u65 Z853 65)⟩,⟨Z1723,Z5050,Z1723,Z1723⟩,⟨(R (R Z2581 u52 52) u58 58),Z5682,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩⟩,⟨⟨Z269,(R (R Z3976 u12 12) u76 76),Z7055,Z269⟩,⟨(R Z1097 u30 30),(R (R Z4737 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1928,(R Z5213 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R Z5816 u107 107),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4092,Z7163,(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z4830 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z5446,Z2196,Z2196⟩,⟨Z3256,Z6386,Z3256,Z3256⟩⟩,⟨⟨Z699,Z4338,(R Z7444 u28 28),Z699⟩,⟨Z1566,Z4931,Z1566,Z1566⟩,⟨Z2402,Z5561,Z2402,Z2402⟩,⟨Z3519,Z6757,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,Z6939,(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4567 u106 106),(R (R Z7725 u52 52) u116 116),(R (R Z912 u84 84) u90 90)⟩,⟨Z1773,(R Z5096 u84 84),Z1773,Z1773⟩,⟨Z2658,(R (R Z5718 u102 102) u107 107),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4004 u12 12) u76 76),Z7075,(R u71 Z319 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1995 7),(R Z5249 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5915 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z512,(R (R Z4147 u84 84) u102 102),(R Z7250 u28 28),Z512⟩,⟨Z1372,(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),Z1372,Z1372⟩,⟨Z2254,(R Z5472 u106 106),Z2254,Z2254⟩,⟨Z3341,(R (R Z6526 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),(R Z4382 u106 106),Z7508,(R u7 Z725 7)⟩,⟨Z1594,(R Z4970 u107 107),Z1594,Z1594⟩,⟨(R Z2450 u107 107),Z5597,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3564,Z6811,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,Z6977,(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z4614 u107 107),(R (R (R Z7752 u28 28) u52 52) u116 116),Z958⟩,⟨Z1825,(R Z5125 u84 84),Z1825,Z1825⟩,⟨(R u62 Z2789 62),(R (R Z5753 u106 106) u107 107),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4025 u12 12) u76 76),Z7094,(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z4776 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z5276 u106 106),Z2041,Z2041⟩,⟨(R u121 Z3057 121),Z6106,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z631,Z4199,Z7298,Z631⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z4870 u12 12) u76 76) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2320,Z5508,Z2320,Z2320⟩,⟨Z3388,Z6615,Z3388,Z3388⟩⟩,⟨⟨Z772,Z4418,(R (R Z7544 u52 52) u116 116),Z772⟩,⟨Z1633,Z4994,Z1633,Z1633⟩,⟨(R Z2480 u64 64),(R Z5620 u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3612,Z6859,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3877,Z7019,(R Z190 u84 84)⟩,⟨(R Z1046 u53 53),Z4651,Z7808,(R Z1046 u53 53)⟩,⟨Z1862,(R (R Z5152 u84 84) u106 106),Z1862,Z1862⟩,⟨(R u117 Z2862 117),(R Z5781 u106 106),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4063,(R Z7132 u28 28),(R u71 Z368 71)⟩,⟨(R u120 Z1217 120),(R (R Z4812 u12 12) u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2095 57),(R Z5422 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3181 62),(R (R Z6226 u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z665,Z4250,(R Z7359 u28 28),Z665⟩,⟨(R Z1499 u125 125),(R (R Z4897 u12 12) u76 76),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2348,(R Z5536 u102 102),Z2348,Z2348⟩,⟨Z3456,Z6728,Z3456,Z3456⟩⟩,⟨⟨Z808,Z4462,(R Z7593 u28 28),Z808⟩,⟨(R u1 Z1672 1),(R Z5019 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R (R Z5654 u102 102) u107 107),Z2507,Z2507⟩,⟨Z3661,Z6889,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z6895,(R u1 Z6 1)⟩,⟨(R u1 Z821 1),Z4482,Z7607,(R u1 Z821 1)⟩,⟨(R u65 Z1694 65),(R Z5027 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5665 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R (R Z7029 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),Z4687,(R (R Z7825 u52 52) u116 116),(R u117 Z1058 117)⟩,⟨(R Z1869 u116 116),(R (R Z5164 u84 84) u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z5791 u107 107),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4077 u102 102),Z7145,(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R (R (R Z4817 u12 12) u76 76) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5429,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3206 126),Z6279,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z678 u30 30),Z4318,(R (R Z7393 u52 52) u116 116),(R Z678 u30 30)⟩,⟨(R u126 Z1542 126),(R (R Z4910 u84 84) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2360 62),(R Z5545 u106 106),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3472,Z6735,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,Z6926,(R u65 Z29 65)⟩,⟨(R u26 Z873 26),(R Z4548 u102 102),(R (R Z7683 u52 52) u116 116),(R u26 Z873 26)⟩,⟨Z1732,(R (R Z5062 u84 84) u102 102),Z1732,Z1732⟩,⟨(R (R Z2607 u116 116) u118 118),Z5696,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z294,(R (R Z3983 u12 12) u76 76),Z7061,Z294⟩,⟨Z1103,(R (R (R Z4742 u12 12) u76 76) u107 107),Z1103,Z1103⟩,⟨Z1945,(R Z5225 u106 106),Z1945,Z1945⟩,⟨(R u121 Z2951 121),Z5827,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4100,Z7173,(R u26 Z450 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z4837 u12 12) u76 76),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2209,(R Z5457 u102 102),Z2209,Z2209⟩,⟨(R (R Z3261 u125 125) u128 128),Z6415,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z704,Z4348,Z7470,Z704⟩,⟨Z1580,(R Z4955 u102 102),Z1580,Z1580⟩,⟨Z2409,Z5572,Z2409,Z2409⟩,⟨Z3527,Z6773,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,(R Z6949 u28 28),(R u65 Z63 65)⟩,⟨Z917,(R Z4587 u106 106),(R Z7736 u28 28),Z917⟩,⟨Z1797,(R (R Z5106 u84 84) u107 107),Z1797,Z1797⟩,⟨(R Z2664 u116 116),(R Z5726 u102 102),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4011 u12 12) u76 76) u106 106),Z7083,(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5261 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),Z5998,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4159 u84 84),(R (R Z7270 u52 52) u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨Z1377,(R (R (R Z4857 u12 12) u76 76) u102 102),Z1377,Z1377⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5480 u107 107),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3359,(R Z6559 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R Z4388 u107 107),Z7516,(R u71 Z742 71)⟩,⟨Z1601,Z4978,Z1601,Z1601⟩,⟨Z2455,(R Z5602 u102 102),Z2455,Z2455⟩,⟨Z3572,(R Z6829 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,Z6985,(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z4624,(R Z7763 u28 28),Z969⟩,⟨Z1836,(R Z5132 u84 84),Z1836,Z1836⟩,⟨Z2843,(R (R Z5760 u106 106) u107 107),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4041 u12 12) u76 76),Z7102,(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R (R Z4799 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z5286,Z2061,Z2061⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6122,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z644,(R Z4214 u106 106),Z7303,Z644⟩,⟨(R Z1471 u30 30),(R (R Z4877 u12 12) u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2328,Z5513,Z2328,Z2328⟩,⟨Z3425,(R (R Z6646 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z783 u12 12),(R Z4427 u102 102),(R (R Z7559 u52 52) u116 116),(R Z783 u12 12)⟩,⟨Z1643,(R Z5004 u102 102),Z1643,Z1643⟩,⟨Z2487,Z5627,Z2487,Z2487⟩,⟨Z3618,(R (R Z6867 u52 52) u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,Z6901,(R u1 Z16 1)⟩,⟨(R u1 Z828 1),(R (R Z4514 u102 102) u106 106),Z7614,(R u1 Z828 1)⟩,⟨(R u65 Z1701 65),Z5034,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5672 u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3895 u12 12) u76 76),Z7037,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z4702,(R (R Z7844 u52 52) u116 116),Z1076⟩,⟨(R Z1897 u53 53),(R Z5176 u84 84),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2938 57),(R Z5797 u107 107),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4081 u106 106),Z7149,(R u65 Z415 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z4821 u12 12) u76 76),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2151,(R Z5434 u107 107),Z2151,Z2151⟩,⟨Z3231,Z6334,Z3231,Z3231⟩⟩,⟨⟨Z685,(R Z4327 u102 102),Z7407,Z685⟩,⟨Z1554,(R Z4915 u84 84),Z1554,Z1554⟩,⟨(R u62 Z2367 62),(R Z5551 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3501,Z6740,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,Z6931,(R u65 Z33 65)⟩,⟨(R u26 Z879 26),(R (R Z4555 u106 106) u107 107),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u26 Z879 26)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5067 u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2613,(R (R Z5709 u102 102) u106 106),Z2613,Z2613⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z3992 u12 12) u76 76),(R (R Z7066 u52 52) u116 116),(R Z298 u102 102)⟩,⟨Z1108,(R (R Z4746 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1977,Z5235,Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z5842,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4116,Z7211,(R (R Z487 u76 76) u90 90)⟩,⟨Z1341,(R (R Z4841 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2243,(R Z5463 u102 102),Z2243,Z2243⟩,⟨Z3323,Z6435,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),Z4364,(R (R Z7484 u52 52) u116 116),(R u7 Z713 7)⟩,⟨Z1585,Z4959,Z1585,Z1585⟩,⟨Z2431,Z5580,Z2431,Z2431⟩,⟨Z3533,Z6789,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,Z6965,(R u65 Z67 65)⟩,⟨Z926,(R Z4592 u107 107),(R Z7740 u28 28),Z926⟩,⟨(R Z1816 u107 107),(R Z5113 u84 84),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2761 117),(R Z5736 u102 102),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4016 u12 12) u76 76) u107 107),Z7087,(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z4769 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5267 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),(R (R Z6023 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,(R Z4168 u84 84),Z7287,Z599⟩,⟨Z1393,(R (R (R Z4861 u12 12) u76 76) u106 106),Z1393,Z1393⟩,⟨(R (R Z2293 u76 76) u107 107),Z5489,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3376,Z6586,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),Z4396,(R Z7523 u28 28),(R u71 Z749 71)⟩,⟨Z1605,Z4983,Z1605,Z1605⟩,⟨Z2463,(R Z5610 u106 106),Z2463,Z2463⟩,⟨Z3589,(R Z6843 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z160,Z3864,(R (R (R Z6999 u28 28) u52 52) u116 116),Z160⟩,⟨Z982,Z4641,(R (R Z7780 u52 52) u116 116),Z982⟩,⟨Z1848,(R (R Z5142 u84 84) u102 102),Z1848,Z1848⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z5766 u106 106),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4046 u12 12) u76 76),Z7119,(R u71 Z361 71)⟩,⟨Z1193,(R (R (R Z4803 u12 12) u76 76) u106 106),Z1193,Z1193⟩,⟨(R u120 Z2075 120),Z5298,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6154,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z650,Z4223,Z7320,Z650⟩,⟨Z1481,(R (R Z4884 u12 12) u76 76),Z1481,Z1481⟩,⟨Z2336,Z5519,Z2336,Z2336⟩,⟨Z3443,Z6691,Z3443,Z3443⟩⟩,⟨⟨Z798,(R Z4435 u107 107),Z7565,Z798⟩,⟨(R Z1654 u128 128),(R Z5010 u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2495,Z5637,Z2495,Z2495⟩,⟨Z3642,Z6878,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R (R Z6915 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z4522 u102 102),Z7627,(R u65 Z847 65)⟩,⟨Z1717,Z5041,Z1717,Z1717⟩,⟨Z2567,(R Z5678 u107 107),Z2567,Z2567⟩⟩,⟨⟨Z247,(R Z3939 u107 107),Z7049,Z247⟩,⟨Z1083,(R (R (R Z4733 u12 12) u76 76) u84 84),Z1083,Z1083⟩,⟨(R Z1919 u102 102),(R Z5192 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2942 57),(R Z5806 u107 107),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4086 u107 107),Z7155,(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z4827 u12 12) u76 76) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2161 u58 58),Z5438,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3235 u64 64),(R Z6362 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z691,(R Z4334 u107 107),(R Z7413 u28 28),Z691⟩,⟨Z1559,(R Z4927 u106 106),Z1559,Z1559⟩,⟨(R u126 Z2390 126),(R Z5558 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3509,(R (R Z6746 u52 52) u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R Z6936 u28 28),(R u1 Z37 1)⟩,⟨Z897,(R Z4562 u106 106),(R (R Z7710 u52 52) u116 116),Z897⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5089 u84 84),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2634 u52 52),(R (R Z5715 u102 102) u106 106),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3998 u12 12) u76 76),(R Z7072 u28 28),(R u7 Z315 7)⟩,⟨Z1119,(R (R (R Z4753 u12 12) u76 76) u84 84),Z1119,Z1119⟩,⟨(R u7 Z1987 7),Z5239,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z5856,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4124 u84 84),Z7220,(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1365 u28 28),(R (R Z4847 u12 12) u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2248,(R Z5467 u106 106),Z2248,Z2248⟩,⟨Z3333,Z6479,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),Z4375,Z7497,(R u7 Z720 7)⟩,⟨Z1590,Z4966,Z1590,Z1590⟩,⟨Z2443,(R Z5589 u107 107),Z2443,Z2443⟩,⟨Z3547,(R (R Z6804 u52 52) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,Z6973,(R u65 Z71 65)⟩,⟨Z940,(R Z4598 u107 107),(R Z7749 u28 28),Z940⟩,⟨Z1820,(R Z5119 u84 84),Z1820,Z1820⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z5742 u102 102),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4022 u12 12) u76 76),Z7091,(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4773 u12 12) u76 76) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5271 u106 106),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6067,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z625,(R Z4186 u84 84),Z7294,Z625⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z4867 u12 12) u76 76) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2316,Z5497,Z2316,Z2316⟩,⟨Z3384,Z6603,Z3384,Z3384⟩⟩,⟨⟨Z761,Z4414,Z7535,Z761⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z4990,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2476,(R Z5617 u107 107),Z2476,Z2476⟩,⟨Z3595,(R (R Z6854 u52 52) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3874,(R (R Z7007 u52 52) u116 116),(R Z166 u12 12)⟩,⟨(R (R Z996 u28 28) u52 52),Z4647,Z7799,(R (R Z996 u28 28) u52 52)⟩,⟨Z1855,(R (R Z5149 u84 84) u106 106),Z1855,Z1855⟩,⟨(R u120 Z2857 120),(R Z5773 u106 106),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4054,(R Z7128 u28 28),(R u71 Z365 71)⟩,⟨(R Z1207 u56 56),(R (R Z4807 u12 12) u76 76),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2086 57),Z5419,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6198,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z654,Z4231,Z7342,Z654⟩,⟨(R Z1496 u125 125),(R (R Z4892 u12 12) u76 76),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),(R (R Z5533 u102 102) u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3451,Z6713,Z3451,Z3451⟩⟩,⟨⟨(R Z805 u76 76),Z4445,(R Z7588 u28 28),(R Z805 u76 76)⟩,⟨(R Z1658 u128 128),(R Z5014 u106 106),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2504 u128 128),Z5646,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3649,(R (R Z6883 u52 52) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z6922 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4528 u102 102),(R (R Z7641 u52 52) u116 116),(R u65 Z854 65)⟩,⟨Z1724,Z5056,Z1724,Z1724⟩,⟨(R (R Z2582 u52 52) u58 58),Z5685,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩⟩,⟨⟨Z270,(R (R (R Z3978 u12 12) u76 76) u84 84),Z7056,Z270⟩,⟨(R Z1098 u30 30),(R (R Z4738 u12 12) u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,Z5214,Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z5817,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4095,(R (R Z7165 u52 52) u116 116),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z4831 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z5453,Z2198,Z2198⟩,⟨Z3257,Z6387,Z3257,Z3257⟩⟩,⟨⟨Z700,Z4339,(R Z7446 u28 28),Z700⟩,⟨Z1569,Z4935,Z1569,Z1569⟩,⟨Z2403,Z5564,Z2403,Z2403⟩,⟨Z3521,Z6760,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z6941,(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R Z4568 u106 106),(R (R Z7728 u52 52) u116 116),(R Z913 u84 84)⟩,⟨Z1779,(R Z5101 u84 84),Z1779,Z1779⟩,⟨(R Z2660 u116 116),(R (R Z5719 u102 102) u107 107),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4006 u12 12) u76 76) u102 102),Z7077,(R u71 Z320 71)⟩,⟨(R Z1127 u118 118),(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1996 7),Z5250,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z5939,Z3018,Z3018⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4150 u84 84) u106 106),(R Z7253 u28 28),(R Z514 u12 12)⟩,⟨Z1373,(R (R (R Z4851 u12 12) u76 76) u102 102),Z1373,Z1373⟩,⟨Z2256,(R Z5473 u107 107),Z2256,Z2256⟩,⟨Z3351,(R (R Z6527 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z733 71),(R Z4383 u106 106),(R (R Z7510 u52 52) u116 116),(R u71 Z733 71)⟩,⟨Z1595,Z4971,Z1595,Z1595⟩,⟨Z2451,(R (R Z5598 u102 102) u106 106),Z2451,Z2451⟩,⟨Z3566,Z6813,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,Z6978,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R Z4615 u107 107),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z964 u84 84)⟩,⟨Z1827,(R Z5126 u84 84),Z1827,Z1827⟩,⟨(R u62 Z2790 62),(R (R Z5754 u106 106) u107 107),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4026 u12 12) u76 76),Z7096,(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R Z4778 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2045,(R Z5277 u107 107),Z2045,Z2045⟩,⟨(R u121 Z3059 121),Z6110,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z632,Z4200,Z7299,Z632⟩,⟨Z1447,(R (R (R Z4871 u12 12) u76 76) u107 107),Z1447,Z1447⟩,⟨Z2321,Z5509,Z2321,Z2321⟩,⟨Z3413,(R (R Z6622 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z774,Z4419,Z7547,Z774⟩,⟨Z1634,Z4996,Z1634,Z1634⟩,⟨Z2481,(R Z5623 u107 107),Z2481,Z2481⟩,⟨Z3613,(R (R Z6861 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3878,(R (R Z7020 u52 52) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1049 u53 53),Z4652,(R (R Z7810 u52 52) u116 116),(R Z1049 u53 53)⟩,⟨(R Z1865 u116 116),(R (R Z5155 u84 84) u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2865 117),(R Z5782 u106 106),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4064,(R Z7133 u28 28),(R u71 Z369 71)⟩,⟨Z1222,(R (R Z4813 u12 12) u76 76),Z1222,Z1222⟩,⟨(R u57 Z2097 57),Z5423,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 Z3182 62),Z6238,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z667,Z4251,(R (R Z7368 u52 52) u116 116),Z667⟩,⟨(R u126 Z1530 126),(R (R Z4903 u12 12) u76 76),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2351 62),(R Z5541 u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,(R (R Z6729 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z809 u76 76),Z4463,(R Z7594 u28 28),(R Z809 u76 76)⟩,⟨(R u1 Z1675 1),(R Z5020 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),(R Z5656 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z6891 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z6896,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4483,Z7608,(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5028 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z5666 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R (R Z7032 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1064 117),Z4688,Z7827,(R u117 Z1064 117)⟩,⟨(R Z1870 u116 116),(R Z5166 u84 84),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z5794 u107 107),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4078 u102 102),Z7146,(R u1 Z395 1)⟩,⟨Z1235,(R (R Z4818 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2140,Z5430,Z2140,Z2140⟩,⟨(R u126 Z3209 126),(R (R Z6286 u52 52) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z680,Z4319,Z7402,Z680⟩,⟨(R u126 Z1546 126),(R (R Z4911 u84 84) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2362 62),(R Z5546 u106 106),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3491,Z6737,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,Z6927,(R u65 Z30 65)⟩,⟨(R u26 Z875 26),(R Z4551 u102 102),(R (R Z7685 u52 52) u116 116),(R u26 Z875 26)⟩,⟨Z1741,(R (R Z5063 u84 84) u106 106),Z1741,Z1741⟩,⟨(R (R Z2608 u116 116) u118 118),Z5697,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z3984 u12 12) u76 76),Z7062,(R Z295 u102 102)⟩,⟨Z1104,(R (R Z4743 u12 12) u76 76),Z1104,Z1104⟩,⟨Z1948,Z5227,Z1948,Z1948⟩,⟨(R u121 Z2952 121),Z5837,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4102,Z7181,(R u26 Z459 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z4838 u12 12) u76 76) u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,(R Z5458 u102 102),Z2210,Z2210⟩,⟨Z3317,Z6422,Z3317,Z3317⟩⟩,⟨⟨Z705,Z4350,(R (R Z7472 u52 52) u116 116),Z705⟩,⟨Z1581,(R Z4956 u106 106),Z1581,Z1581⟩,⟨Z2413,Z5575,Z2413,Z2413⟩,⟨Z3528,(R (R Z6777 u52 52) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,Z6953,(R u65 Z64 65)⟩,⟨Z919,(R Z4588 u106 106),(R Z7737 u28 28),Z919⟩,⟨(R Z1813 u107 107),(R Z5107 u84 84),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,(R Z5730 u102 102),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4012 u12 12) u76 76) u106 106),Z7084,(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5262 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),Z6002,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4162 u84 84),Z7275,(R (R Z543 u76 76) u107 107)⟩,⟨Z1388,(R (R (R Z4858 u12 12) u76 76) u102 102),Z1388,Z1388⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5482,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3372,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),Z4391,Z7518,(R u71 Z745 71)⟩,⟨Z1602,Z4979,Z1602,Z1602⟩,⟨Z2458,(R Z5607 u102 102),Z2458,Z2458⟩,⟨Z3574,(R (R Z6837 u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,Z6988,(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,Z4627,(R (R (R Z7764 u28 28) u52 52) u116 116),Z971⟩,⟨(R Z1839 u52 52),(R (R (R Z5138 u84 84) u102 102) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z5761 u106 106),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4042 u12 12) u76 76),Z7103,(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R (R Z4800 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2062 120),Z5290,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6130 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z646,(R Z4215 u106 106),Z7309,Z646⟩,⟨(R Z1472 u30 30),(R (R Z4881 u12 12) u76 76),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2330,Z5514,Z2330,Z2330⟩,⟨Z3427,Z6659,Z3427,Z3427⟩⟩,⟨⟨Z787,(R Z4430 u106 106),Z7560,Z787⟩,⟨Z1644,(R Z5005 u102 102),Z1644,Z1644⟩,⟨Z2489,Z5630,Z2489,Z2489⟩,⟨Z3619,Z6874,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z6905,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z4515 u102 102) u106 106),(R (R Z7616 u52 52) u116 116),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5035,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5673 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3899,Z7038,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z4730,(R (R Z7849 u52 52) u116 116),Z1077⟩,⟨(R u117 Z1909 117),(R Z5177 u84 84),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2939 57),(R Z5800 u107 107),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4082 u106 106),(R (R Z7150 u52 52) u116 116),(R u65 Z418 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z4824 u12 12) u76 76),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2154,Z5435,Z2154,Z2154⟩,⟨(R Z3232 u64 64),Z6338,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z686,(R Z4330 u106 106),Z7408,Z686⟩,⟨Z1555,(R Z4919 u84 84),Z1555,Z1555⟩,⟨(R u62 Z2368 62),(R Z5552 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3503,Z6741,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z6932,(R u65 Z34 65)⟩,⟨(R u26 Z882 26),(R Z4558 u106 106),(R (R Z7703 u52 52) u116 116),(R u26 Z882 26)⟩,⟨(R Z1761 u102 102),(R Z5071 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2626,(R (R Z5710 u102 102) u106 106),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3994 u12 12) u76 76),Z7068,(R u7 Z302 7)⟩,⟨Z1110,(R (R Z4749 u12 12) u76 76),Z1110,Z1110⟩,⟨(R u7 Z1981 7),(R Z5236 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z5845,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4118,Z7212,(R (R Z488 u76 76) u106 106)⟩,⟨Z1358,(R (R Z4842 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2244,(R (R Z5464 u106 106) u107 107),Z2244,Z2244⟩,⟨Z3325,(R (R Z6442 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),Z4367,(R (R Z7488 u52 52) u116 116),(R u7 Z714 7)⟩,⟨Z1586,Z4960,Z1586,Z1586⟩,⟨Z2435,Z5586,Z2435,Z2435⟩,⟨Z3534,(R (R Z6791 u52 52) u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,Z6968,(R u65 Z68 65)⟩,⟨Z932,(R Z4594 u107 107),(R Z7743 u28 28),Z932⟩,⟨(R Z1817 u107 107),(R Z5114 u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2764 117),(R Z5737 u102 102),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4018 u12 12) u76 76),Z7088,(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R Z4770 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R (R Z5268 u106 106) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z6038,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,(R Z4182 u84 84),(R (R Z7288 u52 52) u116 116),Z609⟩,⟨Z1427,(R (R (R Z4862 u12 12) u76 76) u106 106),Z1427,Z1427⟩,⟨(R (R Z2294 u76 76) u106 106),Z5492,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3378,Z6587,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),Z4399,(R Z7526 u28 28),(R u71 Z751 71)⟩,⟨Z1606,Z4985,Z1606,Z1606⟩,⟨Z2467,(R Z5611 u106 106),Z2467,Z2467⟩,⟨Z3591,(R Z6844 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3866,Z7001,(R Z162 u12 12)⟩,⟨(R (R Z992 u28 28) u52 52),Z4642,(R (R Z7789 u52 52) u116 116),(R (R Z992 u28 28) u52 52)⟩,⟨Z1849,(R (R Z5146 u84 84) u102 102),Z1849,Z1849⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z5767 u106 106),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4047 u12 12) u76 76),Z7121,(R u71 Z362 71)⟩,⟨Z1196,(R (R (R Z4804 u12 12) u76 76) u107 107),Z1196,Z1196⟩,⟨(R u120 Z2076 120),Z5301,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6155,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z651,Z4227,Z7326,Z651⟩,⟨Z1485,(R (R Z4887 u12 12) u76 76),Z1485,Z1485⟩,⟨Z2339,Z5524,Z2339,Z2339⟩,⟨Z3445,(R (R Z6694 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z799,Z4439,(R Z7578 u28 28),Z799⟩,⟨(R Z1655 u128 128),(R Z5011 u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2498,Z5638,Z2498,Z2498⟩,⟨Z3644,(R (R Z6879 u52 52) u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,Z6916,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z4523 u102 102),(R (R Z7628 u52 52) u116 116),(R u65 Z849 65)⟩,⟨Z1718,Z5045,Z1718,Z1718⟩,⟨Z2570,(R Z5679 u107 107),Z2570,Z2570⟩⟩,⟨⟨Z267,(R (R Z3974 u12 12) u76 76),Z7050,Z267⟩,⟨Z1088,(R (R Z4734 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1925,(R Z5211 u102 102),Z1925,Z1925⟩,⟨(R u57 Z2943 57),(R Z5809 u107 107),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4087 u107 107),(R (R Z7156 u52 52) u116 116),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z4828 u12 12) u76 76) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2162 u58 58),Z5441,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3254,Z6366,Z3254,Z3254⟩⟩,⟨⟨Z693,(R Z4335 u107 107),(R (R Z7421 u52 52) u116 116),Z693⟩,⟨Z1560,(R Z4928 u107 107),Z1560,Z1560⟩,⟨(R (R Z2396 u102 102) u106 106),Z5559,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3512,Z6750,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,Z6937,(R u1 Z38 1)⟩,⟨Z909,(R Z4564 u106 106),Z7714,Z909⟩,⟨Z1765,(R (R Z5091 u84 84) u102 102),Z1765,Z1765⟩,⟨(R Z2635 u52 52),(R (R Z5716 u102 102) u106 106),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3999 u12 12) u76 76),Z7073,(R u7 Z317 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z4754 u12 12) u76 76) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1990 7),Z5241,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z5868,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4138 u84 84),(R (R Z7246 u52 52) u116 116),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1368,(R (R Z4848 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2250,(R Z5468 u106 106),Z2250,Z2250⟩,⟨Z3337,(R (R Z6486 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),(R Z4379 u102 102),Z7498,(R u7 Z722 7)⟩,⟨Z1591,(R Z4968 u102 102),Z1591,Z1591⟩,⟨(R Z2448 u107 107),Z5590,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3550,(R Z6808 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3835,Z6975,Z88⟩,⟨Z942,(R Z4599 u107 107),(R Z7750 u28 28),Z942⟩,⟨Z1822,(R Z5120 u84 84),Z1822,Z1822⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z5746 u102 102),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,(R (R Z4023 u12 12) u76 76),Z7092,Z334⟩,⟨(R u71 Z1161 71),(R (R (R Z4774 u12 12) u76 76) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2032,(R Z5272 u106 106),Z2032,Z2032⟩,⟨(R u121 Z3048 121),Z6074,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z628,(R Z4187 u84 84),Z7295,Z628⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2318,Z5498,Z2318,Z2318⟩,⟨Z3385,Z6610,Z3385,Z3385⟩⟩,⟨⟨Z762,Z4415,Z7536,Z762⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z4992 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2477 u64 64),(R Z5618 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3596,Z6856,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3875,(R (R Z7014 u52 52) u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1023,Z4648,(R (R Z7801 u52 52) u116 116),Z1023⟩,⟨Z1857,(R (R Z5150 u84 84) u106 106),Z1857,Z1857⟩,⟨(R u120 Z2859 120),(R Z5777 u106 106),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4055,(R Z7129 u28 28),(R u71 Z366 71)⟩,⟨Z1210,(R (R Z4808 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z5420 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6202,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z657,Z4247,Z7347,Z657⟩,⟨(R Z1497 u125 125),(R (R Z4893 u12 12) u76 76),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),(R Z5534 u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3452,Z6715,Z3452,Z3452⟩⟩,⟨⟨(R Z806 u76 76),Z4447,(R Z7590 u28 28),(R Z806 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5015 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u128 128),Z5652,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3651,Z6884,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z6923,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z4531 u102 102),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u65 Z856 65)⟩,⟨Z1726,(R Z5058 u84 84),Z1726,Z1726⟩,⟨(R (R Z2584 u52 52) u58 58),Z5686,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z271,(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7058 u28 28),Z271⟩,⟨(R Z1100 u30 30),(R (R Z4739 u12 12) u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1936,Z5216,Z1936,Z1936⟩,⟨(R u57 Z2947 57),Z5821,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,Z4096,Z7167,Z436⟩,⟨(R u121 Z1280 121),(R (R Z4832 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,(R (R Z5454 u102 102) u106 106),Z2202,Z2202⟩,⟨(R (R Z3258 u125 125) u128 128),Z6390,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z701,Z4340,(R Z7449 u28 28),Z701⟩,⟨Z1574,Z4936,Z1574,Z1574⟩,⟨Z2404,Z5566,Z2404,Z2404⟩,⟨Z3522,Z6761,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,Z6942,(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4570 u106 106),(R (R Z7730 u52 52) u116 116),(R (R Z914 u84 84) u90 90)⟩,⟨Z1787,(R Z5102 u84 84),Z1787,Z1787⟩,⟨(R Z2661 u116 116),(R (R Z5723 u102 102) u107 107),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4007 u12 12) u76 76) u102 102),Z7078,(R u71 Z321 71)⟩,⟨(R Z1128 u118 118),(R (R (R (R Z4758 u12 12) u76 76) u84 84) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z5258 u102 102) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),Z5958,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4151 u84 84) u106 106),(R Z7254 u28 28),(R Z515 u12 12)⟩,⟨Z1374,(R (R (R Z4852 u12 12) u76 76) u102 102),Z1374,Z1374⟩,⟨Z2259,(R Z5474 u107 107),Z2259,Z2259⟩,⟨Z3353,(R Z6534 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),(R Z4384 u106 106),(R Z7512 u28 28),(R u71 Z736 71)⟩,⟨Z1597,Z4972,Z1597,Z1597⟩,⟨(R Z2452 u107 107),(R (R Z5599 u102 102) u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3568,Z6814,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z6979,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z4618 u107 107),(R Z7759 u28 28),(R Z966 u84 84)⟩,⟨Z1829,(R (R Z5127 u84 84) u102 102),Z1829,Z1829⟩,⟨(R u62 Z2792 62),(R (R Z5755 u106 106) u107 107),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4027 u12 12) u76 76),Z7098,(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R (R Z4779 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),(R Z5278 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3069 u107 107),Z6111,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z635,Z4203,Z7300,Z635⟩,⟨Z1461,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1461,Z1461⟩,⟨Z2323,(R Z5510 u102 102),Z2323,Z2323⟩,⟨Z3415,Z6634,Z3415,Z3415⟩⟩,⟨⟨Z778,Z4420,Z7548,Z778⟩,⟨Z1637,Z5000,Z1637,Z1637⟩,⟨Z2482,(R Z5624 u107 107),Z2482,Z2482⟩,⟨Z3614,Z6864,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3879,Z7021,(R (R Z192 u76 76) u84 84)⟩,⟨Z1051,Z4667,(R (R Z7813 u52 52) u116 116),Z1051⟩,⟨Z1866,(R (R Z5156 u84 84) u106 106),Z1866,Z1866⟩,⟨Z2869,(R Z5788 u106 106),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z370 71),Z4067,(R Z7134 u28 28),(R u71 Z370 71)⟩,⟨(R u120 Z1223 120),(R (R Z4814 u12 12) u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2099 57),Z5424,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z3191 62),Z6246,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z675 u30 30),Z4314,(R (R Z7381 u52 52) u116 116),(R Z675 u30 30)⟩,⟨(R u126 Z1535 126),(R Z4904 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2354 62),(R (R Z5542 u106 106) u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,Z6732,Z3469,Z3469⟩⟩,⟨⟨(R Z810 u76 76),Z4466,(R (R (R Z7595 u28 28) u52 52) u116 116),(R Z810 u76 76)⟩,⟨Z1680,(R Z5021 u107 107),Z1680,Z1680⟩,⟨(R u57 Z2521 57),(R Z5661 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3672,Z6892,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3696,Z6897,(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z4484,(R (R Z7610 u52 52) u116 116),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z5029,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z5670 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R (R Z7034 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1067 117),Z4689,(R (R Z7828 u52 52) u116 116),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5170 u84 84),Z1871,Z1871⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z5795 u107 107),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4079 u102 102),Z7147,(R u1 Z396 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z4819 u12 12) u76 76),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2143,(R Z5432 u102 102),Z2143,Z2143⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6299,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z682,Z4322,Z7403,Z682⟩,⟨(R Z1547 u90 90),(R (R Z4912 u84 84) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2364 62),(R Z5549 u106 106),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3498,(R Z6738 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z6928,(R u65 Z31 65)⟩,⟨Z877,(R Z4552 u102 102),(R Z7688 u28 28),Z877⟩,⟨Z1754,(R Z5065 u84 84),Z1754,Z1754⟩,⟨(R Z2611 u118 118),Z5707,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z3990 u12 12) u76 76),Z7063,(R Z296 u102 102)⟩,⟨Z1105,(R (R Z4744 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1949,Z5229,Z1949,Z1949⟩,⟨(R u121 Z2953 121),Z5838,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u26 Z460 26),Z4114,(R (R Z7200 u52 52) u116 116),(R u26 Z460 26)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z4839 u12 12) u76 76) u106 106),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2212,(R Z5459 u102 102),Z2212,Z2212⟩,⟨Z3318,Z6423,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z707 7),Z4362,(R (R Z7481 u52 52) u116 116),(R u7 Z707 7)⟩,⟨Z1582,(R Z4957 u107 107),Z1582,Z1582⟩,⟨Z2429,Z5576,Z2429,Z2429⟩,⟨Z3530,Z6786,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,Z6955,(R u65 Z65 65)⟩,⟨Z921,(R Z4590 u107 107),(R Z7738 u28 28),Z921⟩,⟨Z1814,(R Z5108 u84 84),Z1814,Z1814⟩,⟨(R u117 Z2757 117),(R Z5731 u102 102),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7085 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5263 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3030 57),Z6014,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4163 u84 84),(R (R Z7276 u52 52) u116 116),(R (R Z544 u76 76) u107 107)⟩,⟨Z1390,(R (R (R (R Z4859 u12 12) u76 76) u106 106) u107 107),Z1390,Z1390⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5486,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3373,(R (R (R Z6563 u28 28) u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),Z4392,(R (R Z7520 u52 52) u116 116),(R u71 Z746 71)⟩,⟨Z1603,(R Z4980 u102 102),Z1603,Z1603⟩,⟨Z2459,(R (R Z5608 u106 106) u107 107),Z2459,Z2459⟩,⟨Z3575,(R Z6839 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R (R Z6990 u52 52) u116 116),Z141⟩,⟨Z973,Z4628,(R (R (R Z7766 u28 28) u52 52) u116 116),Z973⟩,⟨Z1845,(R (R Z5140 u84 84) u102 102),Z1845,Z1845⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z5762 u106 106),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4043 u12 12) u76 76),(R (R Z7105 u52 52) u116 116),(R u7 Z343 7)⟩,⟨Z1182,(R (R Z4801 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u120 Z2064 120),Z5292,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6131 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z647,(R Z4218 u107 107),Z7314,Z647⟩,⟨Z1475,(R (R Z4882 u12 12) u76 76),Z1475,Z1475⟩,⟨Z2332,Z5515,Z2332,Z2332⟩,⟨Z3428,Z6674,Z3428,Z3428⟩⟩,⟨⟨Z788,(R Z4431 u106 106),(R (R Z7562 u52 52) u116 116),Z788⟩,⟨Z1646,(R Z5006 u102 102),Z1646,Z1646⟩,⟨Z2491,Z5632,Z2491,Z2491⟩,⟨Z3620,Z6875,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,Z6908,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R Z4516 u102 102) u106 106),Z7623,(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5036,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z5674 u107 107),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3919,Z7039,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z4731,(R (R Z7852 u52 52) u116 116),Z1079⟩,⟨(R u117 Z1911 117),(R Z5181 u84 84),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2940 57),(R Z5802 u107 107),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4083 u106 106),Z7153,(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z4825 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u58 58),Z5436,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3233 u64 64),(R (R Z6342 u52 52) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z687,(R Z4331 u106 106),(R (R Z7409 u52 52) u116 116),Z687⟩,⟨Z1557,(R Z4920 u84 84),Z1557,Z1557⟩,⟨(R u126 Z2377 126),(R Z5553 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z6743,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z6933,Z35⟩,⟨(R u26 Z884 26),(R Z4559 u106 106),Z7705,(R u26 Z884 26)⟩,⟨(R Z1762 u106 106),(R Z5072 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2629,(R (R Z5711 u102 102) u106 106),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3995 u12 12) u76 76),Z7069,(R u7 Z309 7)⟩,⟨Z1113,(R (R Z4750 u12 12) u76 76),Z1113,Z1113⟩,⟨(R u7 Z1984 7),(R Z5237 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z5846,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4120,(R (R Z7213 u52 52) u116 116),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1363 u28 28),(R (R Z4843 u12 12) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,(R Z5465 u106 106),Z2245,Z2245⟩,⟨Z3326,(R (R Z6443 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),Z4370,(R Z7491 u28 28),(R u7 Z716 7)⟩,⟨Z1588,Z4964,Z1588,Z1588⟩,⟨Z2437,(R Z5587 u102 102),Z2437,Z2437⟩,⟨Z3545,(R Z6796 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R (R Z6969 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z935,(R Z4595 u107 107),(R Z7744 u28 28),Z935⟩,⟨Z1818,(R (R Z5116 u84 84) u102 102),Z1818,Z1818⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z5738 u102 102),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4019 u12 12) u76 76),Z7089,(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z4771 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5269 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),Z6051,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,(R Z4183 u84 84),(R (R Z7290 u52 52) u116 116),Z620⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z4863 u12 12) u76 76) u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2295,Z5493,Z2295,Z2295⟩,⟨Z3380,(R (R Z6594 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z754,Z4400,(R (R (R Z7529 u28 28) u52 52) u116 116),Z754⟩,⟨Z1614,Z4986,Z1614,Z1614⟩,⟨Z2472,(R Z5615 u106 106),Z2472,Z2472⟩,⟨Z3593,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,Z7002,(R Z163 u12 12)⟩,⟨(R (R Z994 u28 28) u52 52),Z4643,(R (R Z7792 u52 52) u116 116),(R (R Z994 u28 28) u52 52)⟩,⟨Z1851,(R (R Z5147 u84 84) u102 102),Z1851,Z1851⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z5768 u106 106),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4048 u12 12) u76 76),Z7124,(R u71 Z363 71)⟩,⟨Z1199,(R (R Z4805 u12 12) u76 76),Z1199,Z1199⟩,⟨(R Z2078 u102 102),Z5302,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z3120 u128 128),(R (R Z6162 u52 52) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z652,Z4229,Z7336,Z652⟩,⟨Z1487,(R (R Z4888 u12 12) u76 76),Z1487,Z1487⟩,⟨(R Z2342 u125 125),Z5531,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,Z6699,Z3446,Z3446⟩⟩,⟨⟨Z800,Z4440,Z7581,Z800⟩,⟨(R Z1656 u128 128),(R (R Z5012 u106 106) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2501 u128 128),Z5642,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3645,(R (R Z6881 u52 52) u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z6919,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z4524 u102 102),(R (R Z7630 u52 52) u116 116),(R u65 Z851 65)⟩,⟨Z1720,Z5046,Z1720,Z1720⟩,⟨Z2579,Z5680,Z2579,Z2579⟩⟩,⟨⟨Z268,(R (R Z3975 u12 12) u76 76),Z7054,Z268⟩,⟨Z1089,(R (R Z4736 u12 12) u76 76),Z1089,Z1089⟩,⟨Z1927,(R Z5212 u106 106),Z1927,Z1927⟩,⟨(R u57 Z2944 57),(R Z5810 u107 107),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4091,Z7158,(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R Z5443 u102 102),Z2194,Z2194⟩,⟨Z3255,Z6374,Z3255,Z3255⟩⟩,⟨⟨Z696,(R Z4336 u107 107),(R (R Z7442 u52 52) u116 116),Z696⟩,⟨Z1563,Z4929,Z1563,Z1563⟩,⟨Z2401,Z5560,Z2401,Z2401⟩,⟨Z3515,(R Z6754 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,Z6938,(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4566 u106 106),(R (R Z7716 u52 52) u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨Z1768,(R (R Z5092 u84 84) u106 106),Z1768,Z1768⟩,⟨(R Z2637 u52 52),(R (R Z5717 u102 102) u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4002 u12 12) u76 76),Z7074,(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),(R Z5248 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5891,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,(R Z4139 u84 84),(R Z7248 u28 28),Z493⟩,⟨Z1369,(R (R (R (R Z4849 u12 12) u76 76) u102 102) u106 106),Z1369,Z1369⟩,⟨Z2253,(R Z5471 u106 106),Z2253,Z2253⟩,⟨Z3339,Z6518,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),(R Z4380 u102 102),(R (R Z7499 u52 52) u116 116),(R u7 Z723 7)⟩,⟨Z1592,(R Z4969 u106 106),Z1592,Z1592⟩,⟨(R Z2449 u107 107),Z5592,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3563,Z6810,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,Z6976,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z4602 u107 107),(R Z7751 u28 28),Z943⟩,⟨Z1823,(R Z5121 u84 84),Z1823,Z1823⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z5752 u102 102),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4024 u12 12) u76 76),(R (R Z7093 u52 52) u116 116),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,(R Z5275 u106 106),Z2035,Z2035⟩,⟨(R u121 Z3055 121),Z6102,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z629,Z4195,(R Z7297 u28 28),Z629⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z4869 u12 12) u76 76) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2319,Z5502,Z2319,Z2319⟩,⟨Z3386,Z6614,Z3386,Z3386⟩⟩,⟨⟨Z768,Z4416,(R (R Z7537 u52 52) u116 116),Z768⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z4993 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),(R Z5619 u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3610,Z6858,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3876,Z7016,(R Z189 u76 76)⟩,⟨Z1044,Z4649,Z7802,Z1044⟩,⟨Z1859,(R (R Z5151 u84 84) u106 106),Z1859,Z1859⟩,⟨(R u120 Z2860 120),(R Z5778 u106 106),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4062,(R Z7130 u28 28),(R u71 Z367 71)⟩,⟨(R u120 Z1212 120),(R (R Z4811 u12 12) u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2093 57),(R Z5421 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6206,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z663,Z4248,(R Z7356 u28 28),Z663⟩,⟨(R Z1498 u125 125),(R (R Z4896 u12 12) u76 76),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2347 u125 125),(R Z5535 u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3454,Z6716,Z3454,Z3454⟩⟩,⟨⟨(R Z807 u76 76),Z4450,(R Z7592 u28 28),(R Z807 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5016 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u128 128),(R (R Z5653 u102 102) u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3653,Z6888,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,Z6924,(R u65 Z27 65)⟩,⟨Z864,(R Z4532 u102 102),(R (R Z7658 u52 52) u116 116),Z864⟩,⟨Z1729,(R Z5059 u84 84),Z1729,Z1729⟩,⟨(R Z2585 u58 58),Z5687,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z287,(R (R (R Z3980 u12 12) u76 76) u84 84),Z7059,Z287⟩,⟨(R Z1101 u30 30),(R (R (R Z4740 u12 12) u76 76) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,Z5221,Z1937,Z1937⟩,⟨(R (R u57 Z2948 57) u58 58),Z5823,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z440,Z4097,(R (R Z7168 u52 52) u116 116),Z440⟩,⟨(R Z1282 u90 90),(R (R Z4833 u12 12) u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,(R (R Z5455 u102 102) u107 107),Z2204,Z2204⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z6394 u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z702,Z4343,(R (R (R Z7451 u28 28) u52 52) u116 116),Z702⟩,⟨Z1578,Z4952,Z1578,Z1578⟩,⟨Z2406,Z5570,Z2406,Z2406⟩,⟨Z3524,(R (R Z6762 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,Z6947,(R u1 Z44 1)⟩,⟨(R Z915 u90 90),(R Z4583 u106 106),(R Z7733 u28 28),(R Z915 u90 90)⟩,⟨Z1788,(R (R Z5104 u84 84) u102 102),Z1788,Z1788⟩,⟨(R Z2662 u116 116),(R (R Z5724 u102 102) u107 107),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4008 u12 12) u76 76) u102 102),(R (R Z7080 u52 52) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R (R Z5259 u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z5971,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,(R (R Z4154 u84 84) u107 107),(R (R (R Z7255 u28 28) u52 52) u116 116),Z519⟩,⟨Z1375,(R (R (R Z4853 u12 12) u76 76) u102 102),Z1375,Z1375⟩,⟨(R Z2264 u12 12),(R Z5475 u107 107),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3355,(R Z6554 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),(R Z4386 u107 107),Z7514,(R u71 Z739 71)⟩,⟨Z1598,Z4973,Z1598,Z1598⟩,⟨(R Z2453 u107 107),(R Z5600 u102 102),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3569,(R (R Z6816 u52 52) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R (R Z6980 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),(R Z4619 u107 107),(R Z7760 u28 28),(R Z967 u84 84)⟩,⟨Z1831,(R (R Z5128 u84 84) u106 106),Z1831,Z1831⟩,⟨Z2825,(R (R Z5756 u106 106) u107 107),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4030 u12 12) u76 76),Z7099,(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R (R Z4782 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u56 56),(R Z5279 u107 107),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3071,Z6114,Z3071,Z3071⟩⟩,⟨⟨Z638,(R Z4211 u102 102),Z7301,Z638⟩,⟨(R Z1469 u30 30),(R (R (R Z4875 u12 12) u76 76) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2325,(R Z5511 u106 106),Z2325,Z2325⟩,⟨Z3417,Z6638,Z3417,Z3417⟩⟩,⟨⟨(R Z779 u12 12),Z4422,Z7549,(R Z779 u12 12)⟩,⟨Z1638,Z5001,Z1638,Z1638⟩,⟨Z2484,Z5625,Z2484,Z2484⟩,⟨Z3615,Z6865,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3880,Z7024,(R (R Z193 u76 76) u84 84)⟩,⟨(R u117 Z1053 117),Z4671,(R (R Z7815 u52 52) u116 116),(R u117 Z1053 117)⟩,⟨(R Z1867 u116 116),(R (R Z5158 u84 84) u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2914 120),(R Z5789 u107 107),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z386,Z4068,(R (R (R Z7135 u28 28) u52 52) u116 116),Z386⟩,⟨(R u120 Z1224 120),(R (R (R Z4815 u12 12) u76 76) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),Z5425,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6255 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z676 u30 30),Z4315,Z7385,(R Z676 u30 30)⟩,⟨(R u126 Z1536 126),(R Z4906 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2356 62),(R Z5543 u106 106),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3470,Z6733,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),Z4467,(R (R Z7603 u52 52) u116 116),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5022 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2530 u53 53),(R Z5662 u102 102),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3675,Z6893,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32459 ok32459)
