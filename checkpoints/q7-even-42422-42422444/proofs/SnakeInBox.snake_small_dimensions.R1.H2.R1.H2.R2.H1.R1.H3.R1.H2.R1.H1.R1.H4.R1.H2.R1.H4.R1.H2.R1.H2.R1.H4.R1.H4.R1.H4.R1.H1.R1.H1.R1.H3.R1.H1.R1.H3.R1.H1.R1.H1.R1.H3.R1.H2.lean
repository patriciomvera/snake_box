import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29872 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144046255204073483) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 9371981919621785370682) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921925) (lf 138001998348358) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105565) (lf 118759604682840) (lf 2105565) (lf 2105565))) (node (node (lf 112711552966797) (lf 1026926278626246684) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 139654621462654) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568621060294) (lf 7231817306008113594376) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3473693)) (node (node (lf 1253527) (lf 900822192135667770) (lf 1253527) (lf 1253527)) (node (lf 1126002723126591642) (lf 1130493675819008012) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 972878683977744396) (lf 1843297) (lf 1843297)) (lf 3277151)) (node (node (lf 121506572230805) (lf 1035930175722176566) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840311429) (lf 137999044902938) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 882790196339834906) (lf 15906480301) (lf 15906480301)) (lf 16644472843))) (node (node (node (lf 1335443) (lf 837753097467379736) (lf 1335443) (lf 1335443)) (node (lf 15436406946) (lf 9371954901322555981888) (lf 15436406946) (lf 15436406946)) (node (lf 1062970472097464460) (lf 1130525565012131902) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17249018081) (lf 891820483728162884) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473609) (lf 1144000075715657756) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 136354878750822) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564270233) (lf 101164197412872) (lf 14564270233) (lf 14564270233)) (lf 3375405)) (node (node (lf 88520954929301) (lf 1008916279774150728) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325179) (lf 1130488178797658132) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564941984) (lf 6493974571253223391252) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375473)) (node (node (lf 1826971) (lf 1035940071326974006) (lf 1826971) (lf 1826971)) (node (lf 15503794375) (lf 118757993938976) (lf 15503794375) (lf 15503794375)) (node (lf 16108085478) (lf 7305793446681575456800) (lf 16108085478) (lf 16108085478)) (lf 1144016568389681163))) (node (node (node (lf 13221568645) (lf 8855355973274968883224) (lf 13221568645) (lf 13221568645)) (node (lf 101166882259080) (lf 1117015866312753224) (lf 101166882259080) (lf 101166882259080)) (node (lf 101553310987325458780586000) (lf 138002266128458) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3383707) (lf 1071965570348154950) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 9371783753541599313964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 16845635616) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221619118106) (lf 891787499989942280) (lf 190221619118106) (lf 190221619118106)) (lf 3277119)) (node (node (lf 7969822190145161560200) (lf 14228553834) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1153027620231119024) (lf 1130534358286712852) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 81370840432660) (lf 1892455) (lf 1892455)) (lf 3539327)) (node (node (lf 15100813469) (lf 1144040757645852726) (lf 15100813469) (lf 15100813469)) (node (lf 44535120437257) (lf 1130496976098770982) (lf 44535120437257) (lf 44535120437257)) (node (lf 140753663541424) (lf 8781559997477323096102) (lf 140753663541424) (lf 140753663541424)) (lf 981896874993221643))) (node (node (node (lf 9740205143287027277830) (lf 1116987276057215004) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 136354744336460) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 5903588682303826657288) (lf 119311307415701) (lf 119311307415701)) (lf 3326223)) (node (node (lf 117108525670533) (lf 136350985437228) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 138001058430984) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 7231817308207136849932) (lf 14832738461) (lf 14832738461)) (lf 3195211)) (node (node (lf 12550627475) (lf 131956697628784) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 1130534358420930582) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071983720075411622) (lf 82470352060438) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 98967589584907)) (node (node (lf 15235063971) (lf 918836585679126586) (lf 15235063971) (lf 15235063971)) (node (lf 118760746287240) (lf 1130511270018580522) (lf 118760746287240) (lf 118760746287240)) (node (lf 17114783975) (lf 972881985465417790) (lf 17114783975) (lf 17114783975)) (lf 1144034160575987723)))) (node (node (node (node (lf 286727) (lf 9371648634557661675544) (lf 286727) (lf 286727)) (node (lf 99517413499013) (lf 1117024661466382394) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495239061920104516) (lf 138003206307928) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438225983) (lf 7969876249829001691198) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 112161730035853) (lf 1117004868243521564) (lf 112161730035853) (lf 112161730035853)) (node (lf 7449485359) (lf 1035947768177016922) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568620961942) (lf 828750301493461000) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3211553)) (node (node (lf 13745439023113) (lf 1144016572014116922) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244527) (lf 12349177868) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287299617) (lf 882782499758440460) (lf 53332287299617) (lf 53332287299617)) (lf 3440993)) (node (node (lf 121506840682637) (lf 1144016568389681206) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412634141899923931268) (lf 1130494776672829472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826572574827) (lf 1071941381092147226) (lf 69826572574827) (lf 69826572574827)) (lf 112155286749195))) (node (node (node (lf 1089541) (lf 7084387477402337886232) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 8855473088855513284672) (lf 12416589991) (lf 12416589991)) (node (lf 6376005711) (lf 1130525565414785092) (lf 6376005711) (lf 6376005711)) (node (lf 17248821441) (lf 909834883848290372) (lf 17248821441) (lf 17248821441))) (node (node (lf 5436219409) (lf 116560313548844) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 139654621593726) (lf 16174686381) (lf 16174686381)) (node (lf 123709622493337) (lf 855758701360300040) (lf 123709622493337) (lf 123709622493337)) (lf 3178801)) (node (node (lf 119307280507017) (lf 136352865091656) (lf 119307280507017) (lf 119307280507017)) (node (lf 175926223028272) (lf 1130496974890811412) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 7305631310497920057364) (lf 15369789635) (lf 15369789635)) (lf 3506545)) (node (node (lf 999903581619568790) (lf 16644735030) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 44535120453701) (lf 1130534359092019232) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856913489) (lf 891800694129475616) (lf 62129856913489) (lf 62129856913489)) (lf 1008911876090232843))) (node (node (node (lf 11074183301) (lf 1117012564556595224) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 9371981927318366765128) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 138003608223824) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 122052770775120) (lf 3260681) (lf 3260681))) (node (node (lf 1243008891726479364) (lf 1117002670293975084) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 99517749035156) (lf 2056376) (lf 99517749035156) (lf 99517749035156)) (node (lf 9224371956933029609626) (lf 999873890375827464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440961)) (node (node (lf 50031738724379) (lf 125358956773466) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1130494776001740822) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 720658409120333846) (lf 61029808136231) (lf 61029808136231)) (lf 98966515712011)) (node (node (lf 106113677893785) (lf 136355548889142) (lf 106113677893785) (lf 106113677893785)) (node (lf 57730333810761) (lf 1130507971215212582) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023635) (lf 855785095679164458) (lf 2023635) (lf 2023635)) (lf 1080976068271767563))) (node (node (node (lf 106507) (lf 1008905283047260188) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 1144050658485190732) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 972894631594852500) (lf 828743704423596040) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162391)) (node (node (lf 7822122132367603810436) (lf 1144050656337707052) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 1130514566271811592) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 8781343810401557757964) (lf 69825498701915) (lf 69825498701915)) (lf 3391821)) (node (node (lf 981886983818403986) (lf 136354878357606) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111478853827) (lf 93468823470106) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129454243913) (lf 7231844337501482516506) (lf 62129454243913) (lf 62129454243913)) (lf 1144008871808172043)) (node (node (lf 12013887651) (lf 136353670447162) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1130525563669954602) (lf 58829979607107) (lf 58829979607107)) (node (lf 140754200477912) (lf 909834889216999492) (lf 140754200477912) (lf 140754200477912)) (lf 1080987063388209163)))) (node (node (node (node (lf 548875) (lf 900818891721736216) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 125358554218560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495239061920055308) (lf 138004682702958) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9445881521099734106334) (lf 891817186803892286) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 647175) (lf 1026943870812553244) (lf 647175) (lf 647175)) (node (lf 4228243495) (lf 136354072445018) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 720650712538939400) (lf 15101272277) (lf 15101272277)) (lf 3162407)) (node (node (lf 48929945346057) (lf 1008911881727639616) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576148527) (lf 111060070252556) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401054597152) (lf 6493929535256949604372) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424615)) (node (node (lf 990878240020267148) (lf 125357210992694) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 138001058627616) (lf 1630279) (lf 1630279)) (node (lf 62129856897103) (lf 101165807829024) (lf 62129856897103) (lf 62129856897103)) (lf 139646432886795))) (node (node (node (lf 4630585349) (lf 1026926278357811224) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 1144019866924957760) (lf 11879620745) (lf 11879620745)) (node (lf 7449731147) (lf 1130525565549002822) (lf 7449731147) (lf 7449731147)) (node (lf 3219847) (lf 972885278631592004) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 837764092583657516) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 9372026979807314968678) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930329) (lf 7305793433487435923464) (lf 136904298930329) (lf 136904298930329)) (lf 3424567)) (node (node (lf 119307817394325) (lf 125358017249356) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115691389105) (lf 1130507970007253012) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 855785094202769428) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3187075)) (node (node (lf 53330676293661) (lf 1144034160575987766) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852103) (lf 138001058660388) (lf 48933703852103) (lf 48933703852103)) (node (lf 1657386792662138960) (lf 1071944679627227168) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 105560230330379))) (node (node (node (lf 188423) (lf 1117015863091527704) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 1117024662405906504) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728707) (lf 138004682096720) (lf 1728707) (lf 1728707)) (lf 3244301)) (node (node (lf 117108525670547) (lf 981879283881033772) (lf 117108525670547) (lf 117108525670547)) (node (lf 170428463505430) (lf 1130480481410842632) (lf 170428463505430) (lf 170428463505430)) (node (lf 14832853205) (lf 999873891047030792) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 10404369013426366930954) (lf 125359359426656) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 13624713411) (lf 1130507970141470742) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 101165136740374) (lf 131407143526567) (lf 131407143526567)) (lf 900805692213133323)) (node (node (lf 1008911880453062808) (lf 1026926280639512634) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 119310502125765) (lf 137999850012710) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056371) (lf 8191210146121038413866) (lf 2056371) (lf 2056371)) (lf 14227947531))) (node (node (node (lf 1155085) (lf 918820090991263772) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 136354475966560) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564352151) (lf 666607518621007880) (lf 14564352151) (lf 14564352151)) (lf 3424537)) (node (node (lf 7822230220957885309060) (lf 14228553782) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1414164371814563866) (lf 1130534357481406472) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321435) (lf 7010528436916257636364) (lf 15101321435) (lf 15101321435)) (lf 3178833)) (node (node (lf 15944730714125) (lf 136355549446256) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 1130507970409906202) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545428901930) (lf 7453250302382673575962) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 112162266251275)) (node (node (lf 1315075282931302404) (lf 1117015865373229114) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 99740291233317385788735498) (lf 1130507971886301232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140754200232120) (lf 972886383511928902) (lf 140754200232120) (lf 140754200232120)) (lf 131956697071627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035926880543096856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1117012567240949824) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886822541) (lf 1130514569895690302) (lf 130305886822541) (lf 130305886822541)) (node (lf 17249067249) (lf 104460584615998) (lf 17249067249) (lf 17249067249))) (node (node (lf 2214731789) (lf 8855473069064303984668) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 136354475098208) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272265) (lf 882806691161735176) (lf 15101272265) (lf 15101272265)) (lf 3309863)) (node (node (lf 48930482233353) (lf 136352328220736) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732696719620923932718) (lf 1130525561656688652) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 141302345441441) (lf 675621314945531924) (lf 141302345441441) (lf 141302345441441)) (lf 3457387)) (node (node (lf 1564833) (lf 1144019866924613686) (lf 1564833) (lf 1564833)) (node (lf 12027736546106405347334) (lf 1130512368859136032) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826438324303) (lf 855771895499833376) (lf 69826438324303) (lf 69826438324303)) (lf 1035930175722176523))) (node (node (node (lf 4630683653) (lf 8265042148516679974936) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275492) (lf 1117004871196311624) (lf 101166882275492) (lf 101166882275492)) (node (lf 53331750395977) (lf 138002265931850) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293443) (lf 972886377069412422) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 1144008871808253996) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 1144050660901109872) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 8191237149027105013768) (lf 52232909840411) (lf 52232909840411)) (lf 3473723)) (node (node (lf 119307817394313) (lf 119860995981402) (lf 119307817394313) (lf 119307817394313)) (node (lf 141300197744817) (lf 1130514567077117972) (lf 141300197744817) (lf 141300197744817)) (node (lf 129757741858980) (lf 891794095449096212) (lf 129757741858980) (lf 129757741858980)) (lf 3383707)) (node (node (lf 10625756967207516209168) (lf 139653278580790) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933166964745) (lf 1130514568150859812) (lf 48933166964745) (lf 48933166964745)) (node (lf 140753663541484) (lf 1071946878650482724) (lf 140753663541484) (lf 140753663541484)) (lf 1008916274136809483))) (node (node (node (lf 40133852274697) (lf 1117019161626460184) (lf 40133852274697) (lf 40133852274697)) (node (lf 12483657899) (lf 136353670594636) (lf 12483657899) (lf 12483657899)) (node (lf 119311307530437) (lf 15972810856) (lf 119311307530437) (lf 119311307530437)) (lf 3211535)) (node (node (lf 99516071190661) (lf 8855473077860397006892) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 1130493675550572552) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 5682272791614206427148) (lf 15101305037) (lf 15101305037)) (lf 3227975)) (node (node (lf 14698127515) (lf 136354475704416) (lf 14698127515) (lf 14698127515)) (node (lf 14161600707) (lf 1130514567211335702) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 855766397941694486) (lf 131407143297191) (lf 131407143297191)) (lf 125354794778635)) (node (node (lf 2886000675) (lf 9371810782835944980538) (lf 2886000675) (lf 2886000675)) (node (lf 118760746303684) (lf 1130500274902138922) (lf 118760746303684) (lf 118760746303684)) (node (lf 1126035161941164210) (lf 1071953475720249392) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 125358956036107))) (node (node (node (lf 81000834017446539126980612) (lf 7084387479601361141788) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 139653279285374) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16577667271) (lf 7305586267904576503816) (lf 16577667271) (lf 16577667271)) (lf 3244315)) (node (node (lf 1252013892092182534) (lf 12080463926) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 102816351084699) (lf 84671790792716) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114587355) (lf 828759097855049740) (lf 17114587355) (lf 17114587355)) (lf 3391835)) (node (node (lf 1279038238836817932) (lf 918836583665713206) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 1130514567479771162) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177933) (lf 101165405175834) (lf 16175177933) (lf 16175177933)) (lf 15302295563)) (node (node (lf 125905692565667) (lf 1144039662160953402) (lf 125905692565667) (lf 125905692565667)) (node (lf 14631403723) (lf 1130525564072607792) (lf 14631403723) (lf 14631403723)) (node (lf 2105595) (lf 118759604551760) (lf 2105595) (lf 2105595)) (lf 136354877718539))))) (node (node (node (node (node (lf 155653) (lf 810733705034432536) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 1080966172667363386) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921869) (lf 138002266783818) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941725) (lf 1071975470918910040) (lf 1941725) (lf 1941725))) (node (node (lf 94568470126724) (lf 1116998271173656604) (lf 94568470126724) (lf 94568470126724)) (node (lf 3288719403) (lf 1117015867520712794) (lf 3288719403) (lf 3288719403)) (node (lf 999917878626533526) (lf 693629114774667272) (lf 999917878626533526) (lf 999917878626533526)) (lf 3490077)) (node (node (lf 1237139) (lf 116560716267578) (lf 1237139) (lf 1237139)) (node (lf 9224227823600260169882) (lf 1130494775330652172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 7453340366678639755276) (lf 53332690018385) (lf 53332690018385)) (lf 3318163)) (node (node (lf 121506572230797) (lf 102261695397942) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 130852219371546) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080994217999302828) (lf 909811792493494298) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 139650057355275))) (node (node (node (lf 1597587) (lf 864774695634255896) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 136354744238144) (lf 11879637157) (lf 11879637157)) (node (lf 1062970472097415308) (lf 138001460822078) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17249018049) (lf 7969885260326791331908) (lf 17249018049) (lf 17249018049))) (node (node (lf 5435957257) (lf 9372026939125384740892) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 16644866154) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711884953) (lf 1071957875511640072) (lf 16711884953) (lf 16711884953)) (lf 3457325)) (node (node (lf 84122774184073) (lf 125357748813896) (lf 84122774184073) (lf 84122774184073)) (node (lf 139650863194298) (lf 1130491477332590612) (lf 139650863194298) (lf 139650863194298)) (node (lf 1153045214564909216) (lf 828750302298767380) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3408241)) (node (node (lf 1564823) (lf 136353132675126) (lf 1564823) (lf 1564823)) (node (lf 15503777987) (lf 1130525562998865952) (lf 15503777987) (lf 15503777987)) (node (lf 17047617775) (lf 882793493264105504) (lf 17047617775) (lf 17047617775)) (lf 918839882200645643))) (node (node (node (lf 10000375941) (lf 1117004867975086104) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 136354744303688) (lf 1400875) (lf 1400875)) (node (lf 101553901283135817486237712) (lf 130855440597066) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178761) (lf 111057654382666) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 8043645201829859950636) (lf 1220629) (lf 1220629)) (node (lf 101167217918116) (lf 16845684774) (lf 101167217918116) (lf 101167217918116)) (node (lf 120410684874907) (lf 909801896888844296) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 1269787) (lf 131955623886960) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119008) (lf 1130488178931875862) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 61029942616135) (lf 6493974572352735019030) (lf 61029942616135) (lf 61029942616135)) (lf 1008889885857349643)) (node (node (lf 12953329817) (lf 131948912394294) (lf 12953329817) (lf 12953329817)) (node (lf 57730333745221) (lf 1130500274633703462) (lf 57730333745221) (lf 57730333745221)) (node (lf 140753663525040) (lf 91266445082662) (lf 140753663525040) (lf 140753663525040)) (lf 1008918473160097803))) (node (node (node (lf 13490004101) (lf 864790094971142172) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 8855473095452583051340) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 5682263782215928414216) (lf 121510330671253) (lf 121510330671253)) (lf 3195157)) (node (node (lf 117110136348821) (lf 1144008871808679980) (lf 117110136348821) (lf 117110136348821)) (node (lf 136902151184537) (lf 1130507969201946632) (lf 136902151184537) (lf 136902151184537)) (node (lf 8265136760400524181660) (lf 7305604284502109274124) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260747)) (node (node (lf 14698111123) (lf 16644866228) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 1130491477735243802) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 1071939182068891670) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 981879282806915079)) (node (node (lf 11476983971) (lf 1117004870256787514) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1130512369530224682) (lf 1663051) (lf 1663051)) (node (lf 2089207) (lf 999903583229689918) (lf 2089207) (lf 2089207)) (lf 125359358738443)))) (node (node (node (node (lf 548871) (lf 810742501127585816) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 1144050657277231162) (lf 125906229502117) (lf 125906229502117)) (node (lf 12248998395249496195084) (lf 138003608961118) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 210015244632158) (lf 882809987549134910) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 918828892453707908) (lf 136353670201372) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3154468903) (lf 8855473103149164445786) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568218308758) (lf 7010483398720960593928) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3244321)) (node (node (lf 48929945346069) (lf 900825490670551104) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956091) (lf 1130507969470382092) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315920) (lf 76972793921548) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490145)) (node (node (lf 720662262378037388) (lf 918839882200645686) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670170696942895236) (lf 1130496975696117792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856929871) (lf 7010528447911373914144) (lf 62129856929871) (lf 62129856929871)) (lf 123151745204235))) (node (node (node (lf 872488965) (lf 837753100688637976) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 1117019164310814784) (lf 11879637129) (lf 11879637129)) (node (lf 7449747535) (lf 1130534361507938372) (lf 7449747535) (lf 7449747535)) (node (lf 9482770504547611443392) (lf 972885277557784644) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1204243) (lf 1008905284121002028) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 1080990361923174502) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762026697) (lf 7969849198544423469064) (lf 136903762026697) (lf 136903762026697)) (lf 3211569)) (node (node (lf 119309428007063) (lf 1144024268595511368) (lf 119309428007063) (lf 119309428007063)) (node (lf 175926223028256) (lf 1130500273425743892) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 720657309608706068) (lf 15369789603) (lf 15369789603)) (lf 3539313)) (node (node (lf 1318945) (lf 1008926169741606966) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1130494776941264932) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856913457) (lf 999887084515360800) (lf 62129856913457) (lf 62129856913457)) (lf 125357210992651))) (node (node (node (lf 13221666949) (lf 9371927857734559154200) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 1080973869248757832) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 852048) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 130849266532432) (lf 3293449) (lf 3293449))) (node (node (lf 99516071190675) (lf 1117004869317263404) (lf 99516071190675) (lf 99516071190675)) (node (lf 101167217803412) (lf 16845881406) (lf 101167217803412) (lf 101167217803412)) (node (lf 9224362949183415074970) (lf 74773770665992) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473729)) (node (node (lf 50031738707987) (lf 1080983769416859738) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 1130496975025029142) (lf 5033730115) (lf 5033730115)) (node (lf 1612349146718330950) (lf 720658410730946582) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 85765531074571)) (node (node (lf 123705863938201) (lf 1144046255204073526) (lf 123705863938201) (lf 123705863938201)) (node (lf 48933703852041) (lf 1130511269750145062) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023603) (lf 972878685991010346) (lf 2023603) (lf 2023603)) (lf 1144026463994478603))) (node (node (node (lf 221195) (lf 136351522717724) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 125358957035610) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 990909030104334484) (lf 7010429355525432049672) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227927)) (node (node (lf 7822230220957885309074) (lf 102266661453878) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638576050203) (lf 137997836746760) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 7010483400919983849484) (lf 69825364451407) (lf 69825364451407)) (lf 3457357)) (node (node (lf 1286173) (lf 131953475846250) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 1130496975293464602) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 7305631313796454940698) (lf 61030076604459) (lf 61030076604459)) (lf 102266661453835)) (node (node (lf 15235113123) (lf 8265123232001670463546) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 138000118644778) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140754200477880) (lf 107764488208452) (lf 140754200477880) (lf 140754200477880)) (lf 1144037459110920203)))) (node (node (node (node (lf 286739) (lf 116560313384984) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 136353670496320) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1130511271360757822) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445881521099734106302) (lf 8781541996272953114686) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 647215) (lf 1117015863359963164) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1144034160576118874) (lf 7449468967) (lf 7449468967)) (node (lf 14564368585) (lf 720650714149552136) (lf 14564368585) (lf 14564368585)) (lf 3211559)) (node (node (lf 18143619751945) (lf 125357211942976) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705591) (lf 1130514566540247052) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212065) (lf 828744804740546580) (lf 123710025212065) (lf 123710025212065)) (lf 3359083)) (node (node (lf 990879889489035404) (lf 1035933474257109046) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027628456416746422278) (lf 104464342564896) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826572574799) (lf 972878685319921696) (lf 69826572574799) (lf 69826572574799)) (lf 864793387331960843))) (node (node (node (lf 2483134469) (lf 1116998270905221144) (lf 2483134469) (lf 2483134469)) (node (lf 12416491657) (lf 1117024661869035584) (lf 12416491657) (lf 12416491657)) (node (lf 6375989319) (lf 138001997692998) (lf 6375989319) (lf 6375989319)) (node (lf 3227907) (lf 999906876395864132) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 864785690750533676) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1144050660230021222) (lf 12148170915) (lf 12148170915)) (node (lf 136903761928345) (lf 7453367386077380771848) (lf 136903761928345) (lf 136903761928345)) (lf 3359035)) (node (node (lf 101715094446217) (lf 112162266497100) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691389089) (lf 1130511268542185492) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 101165002522644) (lf 125909316706469) (lf 125909316706469)) (lf 3219847)) (node (node (lf 53330676293657) (lf 136354475016246) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874311) (lf 1130507971080994852) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792662138928) (lf 101166076264484) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1080969471201902603))) (node (node (node (lf 319495) (lf 9371954879332323426328) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 9372026963314640552008) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728659) (lf 130856380121176) (lf 1728659) (lf 1728659)) (lf 3260685)) (node (node (lf 117110136283283) (lf 1117012565898772524) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 1130485978969063432) (lf 12953526453) (lf 12953526453)) (node (lf 14832853197) (lf 1071931485487693832) (lf 14832853197) (lf 14832853197)) (lf 3342661)) (node (node (lf 10404369013426299748362) (lf 1035951071677956192) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 14161584323) (lf 1130511268676403222) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 972878684648833046) (lf 127008828350631) (lf 127008828350631)) (lf 918820090991050763)) (node (node (lf 1335331) (lf 864793390150582330) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 1130525563401519142) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 8191264189316566958122) (lf 1859795) (lf 1859795)) (lf 131955623329803))) (node (node (node (lf 42334217805837) (lf 1035913683047727132) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 15302557802) (lf 130303739125901) (lf 130303739125901)) (node (lf 14967054535) (lf 6493929528659879837704) (lf 14967054535) (lf 14967054535)) (lf 3522841)) (node (node (lf 1237015) (lf 119858847760438) (lf 1237015) (lf 1237015)) (node (lf 172627285327898) (lf 81373255860236) (lf 172627285327898) (lf 172627285327898)) (node (lf 17114603743) (lf 7453250294686092181516) (lf 17114603743) (lf 17114603743)) (lf 3244369)) (node (node (lf 18143888187405) (lf 139654621200510) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747322053) (lf 1130511268944838682) (lf 117111747322053) (lf 117111747322053)) (node (lf 199018785882154) (lf 765696604417376282) (lf 199018785882154) (lf 199018785882154)) (lf 14228553739)) (node (node (lf 11611185315) (lf 9371954898024021098554) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 1130512369932877872) (lf 120410282221763) (lf 120410282221763)) (node (lf 2089211) (lf 108864000032838) (lf 2089211) (lf 2089211)) (lf 139653278580747)))) (node (node (node (node (lf 1204357) (lf 98966247915544) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 9371927879724791709760) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062970472097464516) (lf 138001460625470) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17249067233) (lf 8191327250706466537534) (lf 17249067233) (lf 17249067233))) (node (node (lf 3288473613) (lf 1117019161894895644) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 1117024664016519264) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711950553) (lf 891813890416492552) (lf 16711950553) (lf 16711950553)) (lf 3162411)) (node (node (lf 10330573015638421454868) (lf 1144019870549000256) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11732696719620923899950) (lf 130851279847436) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1153045214564942040) (lf 7010456383720266088468) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506539)) (node (node (lf 1826977) (lf 1008916274136809526) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 111061412429856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203907735783) (lf 7969849211738563002400) (lf 140203907735783) (lf 140203907735783)) (lf 102261695397895))) (node (node (node (lf 9463472261) (lf 8855337958876459368472) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 125358554284104) (lf 96768164659336) (lf 96768164659336)) (node (lf 62127843418185) (lf 118760812511306) (lf 62127843418185) (lf 62127843418185)) (node (lf 3318163) (lf 108858631127110) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 7084387488397454164012) (lf 10403111059) (lf 10403111059)) (node (lf 837768498751226002) (lf 16845438984) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 190221820584010) (lf 882780300735184904) (lf 190221820584010) (lf 190221820584010)) (lf 3506491)) (node (node (lf 6789122479188201341064) (lf 123159530864736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288670369) (lf 9932767252) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909249589412) (lf 891794097059708948) (lf 125909249589412) (lf 125909249589412)) (lf 3408255)) (node (node (lf 10625756967207516176400) (lf 126450951569462) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 57729259986953) (lf 1130525563267301412) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153054011731837104) (lf 972878685722574886) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1035937872303685643))) (node (node (node (lf 9739988966106397196292) (lf 136349643259928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102266125508770) (lf 1117012568046256204) (lf 102266125508770) (lf 102266125508770)) (node (lf 119311307530389) (lf 138004682096744) (lf 119311307530389) (lf 119311307530389)) (lf 3244303)) (node (node (lf 117108257235077) (lf 1117019162968637484) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622837) (lf 1130494775062216712) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 5903651734897633214476) (lf 15101304989) (lf 15101304989)) (lf 3260743)) (node (node (lf 102814874558611) (lf 1144037462735044704) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 137998776270870) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 7969849206241004863510) (lf 135805189808295) (lf 135805189808295)) (lf 1035913683047514123)) (node (node (lf 11208532131) (lf 1026930678686089274) (lf 11208532131) (lf 11208532131)) (node (lf 110514207752328) (lf 138001058709546) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114800375) (lf 882809992917844030) (lf 17114800375) (lf 17114800375)) (lf 1035947767908483083))) (node (node (node (lf 95118293049477) (lf 7527109337371195686940) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 136354878619750) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564253847) (lf 675614716265152520) (lf 14564253847) (lf 14564253847)) (lf 3277083)) (node (node (lf 1252030384833748998) (lf 16644472886) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 1126004372998078634) (lf 1130488178260787212) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827035) (lf 882806691430170636) (lf 1827035) (lf 1827035)) (lf 3473755)) (node (node (lf 88521223397525) (lf 981886979388424246) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907571875973) (lf 137999044706330) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177901) (lf 7453340374375221149722) (lf 16175177901) (lf 16175177901)) (lf 126455917625355)) (node (node (lf 125906229436579) (lf 1035930175990972474) (lf 125906229436579) (lf 125906229436579)) (node (lf 119860459299010) (lf 138000521297968) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056429) (lf 122058139484240) (lf 2056429) (lf 2056429)) (lf 1144040757645852683))))) (node (node (node (node (node (lf 286725) (lf 1026906487148216344) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 136351924961338) (lf 15369412773) (lf 15369412773)) (node (lf 42336231399437) (lf 1507408) (lf 42336231399437) (lf 42336231399437)) (node (lf 140754267504860) (lf 7305793463174249873470) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 112160656171140) (lf 9371810766343270563868) (lf 112160656171140) (lf 112160656171140)) (node (lf 3288719399) (lf 9371954915616207143002) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568621060246) (lf 693629116385280008) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3522845)) (node (node (lf 1253401) (lf 1008908583192756282) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1130496974353940492) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 855760900383555596) (lf 53332690018337) (lf 53332690018337)) (lf 3375457)) (node (node (lf 88521223348365) (lf 1080966172666970166) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172896167502018) (lf 1130534358689366042) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 999883785980477466) (lf 1957999) (lf 1957999)) (lf 102258474139659))) (node (node (node (lf 1597603) (lf 136349642833944) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 1144039662563606592) (lf 12416508069) (lf 12416508069)) (node (lf 5436465227) (lf 130854635290686) (lf 5436465227) (lf 5436465227)) (node (lf 17248952545) (lf 891820485338775620) (lf 17248952545) (lf 17248952545))) (node (node (lf 3288604689) (lf 1144050655263965212) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333678096) (lf 136355549839472) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709622493385) (lf 7231979435594699227144) (lf 123709622493385) (lf 123709622493385)) (lf 3506477)) (node (node (lf 101715094462613) (lf 1035937877538422856) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 1130493676355878932) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691488) (lf 7010483405318030360596) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3457393)) (node (node (lf 1826967) (lf 1144026463994478646) (lf 1826967) (lf 1826967)) (node (lf 126457260597442) (lf 10738270240) (lf 126457260597442) (lf 126457260597442)) (node (lf 17047609574) (lf 882793494874718240) (lf 17047609574) (lf 17047609574)) (lf 116561117970443))) (node (node (node (lf 11074117765) (lf 125358553890840) (lf 11074117765) (lf 11074117765)) (node (lf 32438747504683) (lf 1035937872572366920) (lf 32438747504683) (lf 32438747504683)) (node (lf 101553901350691461298454544) (lf 1130534361910591562) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211529) (lf 118754235842640) (lf 3211529) (lf 3211529))) (node (node (lf 10182728842672787832836) (lf 1116998272247398444) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101167217918100) (lf 16845717546) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029675210) (lf 909801898499457032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375425)) (node (node (lf 32437539397651) (lf 16644735156) (lf 32437539397651) (lf 32437539397651)) (node (lf 1153027620231053472) (lf 1130491477466808342) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 61029942616103) (lf 828750302432985110) (lf 61029942616103) (lf 61029942616103)) (lf 1035911484024225803)) (node (node (lf 15100813465) (lf 16643866678) (lf 15100813465) (lf 15100813465)) (node (lf 48933166948361) (lf 12349390886) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056439) (lf 1071947978161913894) (lf 2056439) (lf 2056439)) (lf 1035940071326973963))) (node (node (node (lf 13490135177) (lf 900818891990171676) (lf 13490135177) (lf 13490135177)) (node (lf 24741897609229) (lf 136353132920908) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573217476) (lf 5903624711100845686792) (lf 990910679573217476) (lf 990910679573217476)) (lf 3227925)) (node (node (lf 117110136283269) (lf 1117024660526858284) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622809) (lf 1130511267736879112) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 7453178237092054122508) (lf 1826911) (lf 1826911)) (lf 3342667)) (node (node (lf 14698373275) (lf 139653279023230) (lf 14698373275) (lf 14698373275)) (node (lf 1459205866317692932) (lf 1130493676758532122) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108016365720617126) (lf 1071939182069088278) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1008900880973791243)) (node (node (lf 12013854883) (lf 9371864826031473524794) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 1130514568553513002) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023655) (lf 1071961177267748926) (lf 2023655) (lf 2023655)) (lf 1035951066443415563)))) (node (node (node (node (lf 155659) (lf 1116987275788779544) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 1117002671636152384) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104460) (lf 16845832296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 210015244632126) (lf 891817185193279550) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 139275) (lf 1117012564825030684) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 9371981937213971415130) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 7231844327605877866504) (lf 1777753) (lf 1777753)) (lf 3277089)) (node (node (lf 18143619768329) (lf 116561118920768) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356211759) (lf 1130511268005314572) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457315872) (lf 1071933684510752780) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3514795)) (node (node (lf 990879889489084564) (lf 981890277923356726) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670172895966150788) (lf 1130500274231050272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929839) (lf 855785095008075808) (lf 62129856929839) (lf 62129856929839)) (lf 7113981963))) (node (node (node (lf 1409359877) (lf 1116994972370288664) (lf 1409359877) (lf 1409359877)) (node (lf 12416508041) (lf 1080969471202246720) (lf 12416508041) (lf 12416508041)) (node (lf 5302214727) (lf 1130514570432561222) (lf 5302214727) (lf 5302214727)) (node (lf 3187075) (lf 999906875724660804) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 125356406571052) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 136354877751398) (lf 16174817457) (lf 16174817457)) (node (lf 119311307448473) (lf 855758702970912776) (lf 119311307448473) (lf 119311307448473)) (lf 3244337)) (node (node (lf 88520954912905) (lf 116561924227148) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047604256) (lf 138001058529300) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 720657311219318804) (lf 15504007363) (lf 15504007363)) (lf 3252619)) (node (node (lf 35736342732825) (lf 125358956036150) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259987013) (lf 1130496975964553252) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856716849) (lf 87967910199328) (lf 62129856716849) (lf 62129856716849)) (lf 1035933474257109003))) (node (node (node (lf 13221798021) (lf 1026943870544117784) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 136352864485448) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 16845176912) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 1071975465952804952) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235091) (lf 125358554054700) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 16845979722) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 1071931485487497224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506497)) (node (node (lf 10404224881745549475850) (lf 136354073051226) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033746499) (lf 1130500273559961622) (lf 5033746499) (lf 5033746499)) (node (lf 1612349146718330918) (lf 7010528442413815775254) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 837755296490422283)) (node (node (lf 123708011454621) (lf 139654620758070) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874249) (lf 1130512369261789222) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056419) (lf 855777393057972266) (lf 2056419) (lf 2056419)) (lf 119860995244043))) (node (node (node (lf 352267) (lf 837755296490635292) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 136354073313370) (lf 97318390292645) (lf 97318390292645)) (node (lf 990910679573102740) (lf 7305577260705321746440) (lf 990910679573102740) (lf 990910679573102740)) (lf 3277079)) (node (node (lf 7822230218758660702340) (lf 105565196386358) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 172627486793770) (lf 1130525561388253192) (lf 172627486793770) (lf 172627486793770)) (node (lf 12913288357932669026382) (lf 7231844329804901122060) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3490125)) (node (node (lf 18143888236565) (lf 16644472938) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 1130500273828397082) (lf 117111747289283) (lf 117111747289283)) (node (lf 199018987479114) (lf 720660609754202138) (lf 199018987479114) (lf 199018987479114)) (lf 105565196386315)) (node (node (lf 8338730055520019054755) (lf 981886980462428218) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 1130534359763107882) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1153058410315055288) (lf 107764488405060) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 126459138850827)))) (node (node (node (node (lf 548883) (lf 1008905282778824728) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 981890278997311552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886871693) (lf 1130512370872401982) (lf 130305886871693) (lf 130305886871693)) (node (lf 9445881521099733975230) (lf 972881979022901310) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 9961593105863934033926) (lf 9371954881531346681884) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 7449600047) (lf 9372026973210245202010) (lf 7449600047) (lf 7449600047)) (node (lf 16711885013) (lf 765686708812726280) (lf 16711885013) (lf 16711885013)) (lf 3227943)) (node (node (lf 48930482233365) (lf 105565196730432) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823216672815) (lf 9395896332) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179297) (lf 7010438369321756573716) (lf 123710025179297) (lf 123710025179297)) (lf 3391851)) (node (node (lf 1319067) (lf 105560230330422) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 1130507970812559392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 101165808025632) (lf 69826438324327) (lf 69826438324327)) (lf 918836583665713163))) (node (node (node (lf 4630618117) (lf 9371810764144247308312) (lf 4630618117) (lf 4630618117)) (node (lf 12416589961) (lf 9372026958916594040896) (lf 12416589961) (lf 12416589961)) (node (lf 7449731143) (lf 1130534361642156102) (lf 7449731143) (lf 7449731143)) (node (lf 3252619) (lf 1071964470836527172) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 94565113970732) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 136355548889194) (lf 12148170899) (lf 12148170899)) (node (lf 9150593986187708924056) (lf 882780299124572168) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3391803)) (node (node (lf 119307280490633) (lf 1080976072835465292) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197744825) (lf 1130512368053829652) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307497435301) (lf 855765298430066708) (lf 130307497435301) (lf 130307497435301)) (lf 3416479)) (node (node (lf 10625612834976674545680) (lf 1144037459110920246) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 44535120453641) (lf 1130511269615927332) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792661942320) (lf 855774094523088932) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1144019866924613643))) (node (node (node (lf 581639) (lf 136354743910424) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 1144050658216755272) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 138003608305758) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 99516339658901) (lf 136354744074284) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288703129) (lf 1130488177992351752) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832853149) (lf 7010429357724455305228) (lf 14832853149) (lf 14832853149)) (lf 3162439)) (node (node (lf 10537361555) (lf 123157382774880) (lf 10537361555) (lf 10537361555)) (node (lf 15235326147) (lf 1130512368188047382) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 101165136936982) (lf 135805726941383) (lf 135805726941383)) (lf 116558701756427)) (node (node (lf 2617548835) (lf 8855301948771138011194) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125705) (lf 137999850209318) (lf 119310502125705) (lf 119310502125705)) (node (lf 1859763) (lf 101166881570864) (lf 1859763) (lf 1859763)) (lf 139652204838923))) (node (node (node (lf 80999653353768227677749252) (lf 136349911269404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 131956697890928) (lf 97318390243469) (lf 97318390243469)) (node (lf 16577716441) (lf 828744803935240200) (lf 16577716441) (lf 16577716441)) (lf 3162395)) (node (node (lf 30238247673875) (lf 123157382692918) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911276699) (lf 1130484879725854732) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843423) (lf 8191120057635816423436) (lf 1843423) (lf 1843423)) (lf 3342673)) (node (node (lf 1279039888305635348) (lf 864793387331960886) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840344261) (lf 1130512368456482842) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630363545428901930) (lf 792718202181648410) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 119858847760395)) (node (node (lf 12148056227) (lf 125356808683578) (lf 12148056227) (lf 12148056227)) (node (lf 119860459299010) (lf 1130514568956166192) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056411) (lf 111063023091786) (lf 2056411) (lf 2056411)) (lf 126450951569419)))) (node (node (node (node (lf 1335429) (lf 1080962876816883736) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1026943873228472384) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 118760007204926) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17249067201) (lf 8781623061066245931070) (lf 17249067201) (lf 17249067201))) (node (node (lf 5435957261) (lf 9371981903129110954012) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 1144050659827368032) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272217) (lf 101164197216264) (lf 15101272217) (lf 15101272217)) (lf 3195179)) (node (node (lf 10330573011789929414664) (lf 918844287226576968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117051) (lf 1130534357749841932) (lf 140200686117051) (lf 140200686117051)) (node (lf 1013431976714764448) (lf 7231817312605183361044) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3539307)) (node (node (lf 1269911) (lf 136352864206902) (lf 1269911) (lf 1269911)) (node (lf 13490512067) (lf 1130514567882424352) (lf 13490512067) (lf 13490512067)) (node (lf 139654084813030) (lf 8191210140623480274976) (lf 139654084813030) (lf 139654084813030)) (lf 102261695397899))) (node (node (node (lf 10000343173) (lf 1117002668951797784) (lf 10000343173) (lf 10000343173)) (node (lf 101166211170440) (lf 136353670561864) (lf 101166211170440) (lf 101166211170440)) (node (lf 62128917192781) (lf 1130522267282505802) (lf 62128917192781) (lf 62128917192781)) (node (lf 3482023) (lf 1071965570347958342) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 8043618180232095678508) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 16845553686) (lf 101716973740181) (lf 101716973740181)) (node (lf 190221820583962) (lf 891787498379329544) (lf 190221820583962) (lf 190221820583962)) (lf 3522875)) (node (node (lf 7969714099905612644488) (lf 15302557876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 141300197630113) (lf 137998642053140) (lf 141300197630113) (lf 141300197630113)) (node (lf 1062975421309026468) (lf 972858889278717972) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473791)) (node (node (lf 10805813401) (lf 1080990361923141686) (lf 10805813401) (lf 10805813401)) (node (lf 48933703852101) (lf 137999715991588) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507124990128) (lf 7453376409769309945894) (lf 132507124990128) (lf 132507124990128)) (lf 109958276907019))) (node (node (node (lf 79791760533807327459983364) (lf 1117024659184680984) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12483649698) (lf 9371927886321861476428) (lf 12483649698) (lf 12483649698)) (node (lf 117112149942421) (lf 5460866824533992112136) (lf 117112149942421) (lf 117112149942421)) (lf 3260687)) (node (node (lf 117110136316053) (lf 9371981911925203976236) (lf 117110136316053) (lf 117110136316053)) (node (lf 136901614280857) (lf 1130496974085505032) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832804045) (lf 6272586616372495335436) (lf 14832804045) (lf 14832804045)) (lf 3293511)) (node (node (lf 120407060603027) (lf 126459139489894) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 1130525562327777302) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846534) (lf 972859988790345750) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 85769020735499)) (node (node (lf 11476967587) (lf 8043699252721969889338) (lf 11476967587) (lf 11476967587)) (node (lf 972888033719779464) (lf 104465013653546) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712130791) (lf 909831590682116158) (lf 16712130791) (lf 16712130791)) (lf 119853881704459))) (node (node (node (lf 112710479093893) (lf 1116994972638724124) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 16644735082) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16577667223) (lf 675614717875765256) (lf 16577667223) (lf 16577667223)) (lf 3326235)) (node (node (lf 1252030384766599174) (lf 139650057355318) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1126004372998078618) (lf 87970325725196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17114587355) (lf 909828289194442764) (lf 17114587355) (lf 17114587355)) (lf 3490139)) (node (node (lf 88521223397517) (lf 1008908577555300406) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377247941) (lf 1130522264061280282) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 855768596964950042) (lf 15906676941) (lf 15906676941)) (lf 12080463883)) (node (node (lf 12148121765) (lf 8855473085556978401338) (lf 12148121765) (lf 12148121765)) (node (lf 14631395522) (lf 1130534360165761072) (lf 14631395522) (lf 14631395522)) (node (lf 2056413) (lf 12348883024) (lf 2056413) (lf 2056413)) (lf 131948912394251))))) (node (node (node (node (node (lf 548869) (lf 1116978479695626264) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 1144016568390074426) (lf 15369281669) (lf 15369281669)) (node (lf 44535388872717) (lf 16845832272) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089087) (lf 882809985938522174) (lf 2089087) (lf 2089087))) (node (node (lf 112161729912964) (lf 1117002669220233244) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228259887) (lf 136354744451162) (lf 4228259887) (lf 4228259887)) (node (lf 1108004269683425430) (lf 6493974564656153624584) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3178785)) (node (node (lf 18143619768341) (lf 136351925567546) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244535) (lf 1130500272888872972) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 882782498147827724) (lf 53332689952801) (lf 53332689952801)) (lf 3408225)) (node (node (lf 121506840682645) (lf 136351924568118) (lf 121506840682645) (lf 121506840682645)) (node (lf 7822338331541218279556) (lf 1130493677161185312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856929895) (lf 84669375315994) (lf 62129856929895) (lf 62129856929895)) (lf 105557411676171))) (node (node (node (lf 106663500726404) (lf 1143997876691976216) (lf 106663500726404) (lf 106663500726404)) (node (lf 11208532105) (lf 1035933474525855808) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 1130534361105285182) (lf 5436465223) (lf 5436465223)) (node (lf 17248952513) (lf 909834882237677636) (lf 17248952513) (lf 17248952513))) (node (node (lf 5436088337) (lf 900818893063913516) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 1144046262049292400) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930389) (lf 7305766411889671651336) (lf 136904298930389) (lf 136904298930389)) (lf 3522861)) (node (node (lf 119307280507029) (lf 1080973873812209736) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738356162593) (lf 1130494775867523092) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 7231844334202947633172) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 1827007) (lf 15302557750) (lf 1827007) (lf 1827007)) (node (lf 1646665) (lf 137999447556128) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 891800692518862880) (lf 1974385) (lf 1974385)) (lf 981890277923356683))) (node (node (node (lf 13221601413) (lf 136353670168600) (lf 13221601413) (lf 13221601413)) (node (lf 58827026571307) (lf 8855473093253559795784) (lf 58827026571307) (lf 58827026571307)) (node (lf 1745107) (lf 14496235600) (lf 1745107) (lf 1745107)) (node (lf 3227913) (lf 1071975465952673872) (lf 3227913) (lf 3227913))) (node (node (lf 1243006692703223812) (lf 9371810775139363586092) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 828761849185206420) (lf 16845766704) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675162) (lf 972852292208951304) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408193)) (node (node (lf 50029725442067) (lf 139652205281406) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027619828400288) (lf 1130493676490096662) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 57731273252903) (lf 7010483406417541988374) (lf 57731273252903) (lf 57731273252903)) (lf 1143997876691730443)) (node (node (lf 15101075617) (lf 139646433312822) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 138001058676774) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 1071947978162110502) (lf 2023651) (lf 2023651)) (lf 112157300195339))) (node (node (node (lf 109961364447364) (lf 116560313417756) (lf 109961364447364) (lf 109961364447364)) (node (lf 26941055082509) (lf 1117024662674341964) (lf 26941055082509) (lf 26941055082509)) (node (lf 990910679573217428) (lf 6493920521460625080328) (lf 990910679573217428) (lf 990910679573217428)) (lf 3326229)) (node (node (lf 6641530511650192507012) (lf 9372026947921477763116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1116998273120764056) (lf 1130512367248523272) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 53332690034767) (lf 693631313797922828) (lf 53332690034767) (lf 53332690034767)) (lf 3375437)) (node (node (lf 120409073868947) (lf 126455917658214) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 1130494776270176282) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870067985174806694) (lf 7010483408616565243930) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1035922479140667403)) (node (node (lf 15235080355) (lf 125358554169402) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 138000118448170) (lf 58829979639883) (lf 58829979639883)) (node (lf 141303956054201) (lf 891820490707484740) (lf 141303956054201) (lf 141303956054201)) (lf 123152416636939)))) (node (node (node (node (lf 286731) (lf 864790094702706712) (lf 286731) (lf 286731)) (node (lf 125906229436549) (lf 1117004870659440704) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495237412451287052) (lf 15973417070) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 210015244501054) (lf 7969885257028256448574) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 385035) (lf 9371927859933582409756) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1080983764853407834) (lf 7449468971) (lf 7449468971)) (node (lf 53332287234073) (lf 7305631303900850290696) (lf 53332287234073) (lf 53332287234073)) (lf 3178789)) (node (node (lf 48930482233367) (lf 981890283963367488) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823350956087) (lf 1130512367516958732) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457250336) (lf 1071933684510949388) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539297)) (node (node (lf 990879889489084556) (lf 1008911876090232886) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172896167501956) (lf 12349341728) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826572574823) (lf 882806692772347936) (lf 69826572574823) (lf 69826572574823)) (lf 131948911968267))) (node (node (node (lf 2483101701) (lf 9371783742546483036184) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 136352327614528) (lf 12416589989) (lf 12416589989)) (node (lf 6375989323) (lf 138001997496390) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 107759119499332) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 136351522848812) (lf 1812111379) (lf 1812111379)) (node (lf 131954281685164) (lf 1117024664419172454) (lf 131954281685164) (lf 131954281685164)) (node (lf 136903762026649) (lf 8781505937789120135176) (lf 136903762026649) (lf 136903762026649)) (lf 3309873)) (node (node (lf 101715631349909) (lf 1008918478797406284) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926222913568) (lf 104463537258516) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 7010528441314304147476) (lf 15504007331) (lf 15504007331)) (lf 3449251)) (node (node (lf 53328528777241) (lf 1035947767908483126) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 1130500274499485732) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454063665) (lf 8781650066171335786528) (lf 62129454063665) (lf 62129454063665)) (lf 105560230330375))) (node (node (node (lf 73735) (lf 8855446045267516456984) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 1144024264971468872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794259) (lf 15972810832) (lf 1794259) (lf 1794259)) (node (lf 3195149) (lf 1071978764487688286) (lf 3195149) (lf 3195149))) (node (node (lf 99516339626131) (lf 136353670332460) (lf 99516339626131) (lf 99516339626131)) (node (lf 170428463505446) (lf 16846143582) (lf 170428463505446) (lf 170428463505446)) (node (lf 15101305051) (lf 972852293282758664) (lf 15101305051) (lf 15101305051)) (lf 3522881)) (node (node (lf 10404368996933625331722) (lf 1144034164200161370) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13356277955) (lf 138001058545686) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 855785094336987158) (lf 131407143526599) (lf 131407143526599)) (lf 864776894657298443)) (node (node (lf 123708011454617) (lf 8043645209526441345082) (lf 123708011454617) (lf 123708011454617)) (node (lf 57730333745161) (lf 1130514568285077542) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056403) (lf 7969849217236121141290) (lf 2056403) (lf 2056403)) (lf 126458065109003))) (node (node (node (lf 614411) (lf 864776894657511452) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 125359359688800) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564352199) (lf 666607517010395144) (lf 14564352199) (lf 14564352199)) (lf 3293463)) (node (node (lf 7822230220957683957892) (lf 109963242962998) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 172627486793754) (lf 137997836943368) (lf 172627486793754) (lf 172627486793754)) (node (lf 1576329145188302926) (lf 7305631306099873546252) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3539277)) (node (node (lf 18143888236557) (lf 139650057355370) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 138001058578458) (lf 125907840311491) (lf 125907840311491)) (node (lf 199018987479082) (lf 7010528444612839030810) (lf 199018987479082) (lf 199018987479082)) (lf 109963242962955)) (node (node (lf 1351717) (lf 9371927876426256826426) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 138001058758704) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136905708208312) (lf 108863999836230) (lf 136905708208312) (lf 136905708208312)) (lf 15301689355)))) (node (node (node (node (lf 548899) (lf 125356406407192) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 8855419045659984740416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 111063425695806) (lf 121509793800333) (lf 121509793800333)) (node (lf 17249067257) (lf 999903577189777470) (lf 17249067257) (lf 17249067257))) (node (node (lf 1140957193) (lf 136354743943196) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 136354744500320) (lf 1450033) (lf 1450033)) (node (lf 14564368537) (lf 855785093397463048) (lf 14564368537) (lf 14564368537)) (lf 3260711)) (node (node (lf 48929945329673) (lf 1080969475765698624) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732417495893935570990) (lf 137998105182220) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 123709890961569) (lf 675621313334919188) (lf 123709890961569) (lf 123709890961569)) (lf 3441003)) (node (node (lf 1319063) (lf 136352327270454) (lf 1319063) (lf 1319063)) (node (lf 12027736542807803314182) (lf 1130511269347491872) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076833871) (lf 1071957877122252832) (lf 61030076833871) (lf 61030076833871)) (lf 981886979388424203))) (node (node (node (lf 2483200005) (lf 7527172385566955733016) (lf 2483200005) (lf 2483200005)) (node (lf 828759099600830600) (lf 1144050657679884352) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449862223) (lf 13556645962) (lf 7449862223) (lf 7449862223)) (node (lf 3285391) (lf 8781560015069509140550) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 136350985011244) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 139654620758122) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 7969876220142187741192) (lf 1794139) (lf 1794139)) (lf 3440955)) (node (node (lf 119309428007061) (lf 136353133527116) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115691323553) (lf 111060607123476) (lf 106115691323553) (lf 106115691323553)) (node (lf 129757741859012) (lf 7969849205141493235732) (lf 129757741859012) (lf 129757741859012)) (lf 3359103)) (node (node (lf 10625756950164750401552) (lf 16644866102) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 57730333745223) (lf 1130512369127571492) (lf 57730333745223) (lf 57730333745223)) (node (lf 141303419363505) (lf 90166933454884) (lf 141303419363505) (lf 141303419363505)) (lf 918844280247222283))) (node (node (node (lf 1122313) (lf 8855473066865280729112) (lf 1122313) (lf 1122313)) (node (lf 11544125602) (lf 125358554316876) (lf 11544125602) (lf 11544125602)) (node (lf 14698569875) (lf 1130534363252768862) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 117108525703317) (lf 1035922479409578028) (lf 117108525703317) (lf 117108525703317)) (node (lf 136902151184565) (lf 1130491476527284232) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305045) (lf 7305577262904345001996) (lf 15101305045) (lf 15101305045)) (lf 3211591)) (node (node (lf 12550643867) (lf 1080987067951743072) (lf 12550643867) (lf 12550643867)) (node (lf 13624729795) (lf 111060741341206) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 1071957876451164182) (lf 135805726941351) (lf 135805726941351)) (lf 1008892084880637963)) (node (node (lf 2885984291) (lf 1116998273186922554) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 1130534359494672422) (lf 119310502109321) (lf 119310502109321)) (node (lf 1728691) (lf 96764003221552) (lf 1728691) (lf 1728691)) (lf 1008926169741606923))) (node (node (node (lf 81000833945388945089052676) (lf 1144000075715231772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 16644866260) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967054487) (lf 7010438362724686807048) (lf 14967054487) (lf 14967054487)) (lf 3195163)) (node (node (lf 10256632912558071889926) (lf 15302295606) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911211163) (lf 1130485979237498892) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603743) (lf 8781415867995595816972) (lf 17114603743) (lf 17114603743)) (lf 3359067)) (node (node (lf 1279039888305635340) (lf 900822184887795766) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377215173) (lf 111061009776666) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177957) (lf 855785094605422618) (lf 16175177957) (lf 16175177957)) (lf 123157382692875)) (node (node (lf 15369281699) (lf 136354744188986) (lf 15369281699) (lf 15369281699)) (node (lf 13691871426) (lf 138000521101360) (lf 13691871426) (lf 13691871426)) (node (lf 2056379) (lf 972888582535184458) (lf 2056379) (lf 2056379)) (lf 1080990361923141643)))) (node (node (node (node (lf 1597573) (lf 136351522684952) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1117015865775882304) (lf 15503515811) (lf 15503515811)) (node (lf 1062962225558880396) (lf 1130522266477199422) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17249018097) (lf 1071961172301643838) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214731785) (lf 136349911695388) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 1080990369707851878) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885001) (lf 972878683709308936) (lf 16711885001) (lf 16711885001)) (lf 3244331)) (node (node (lf 10330573015638421438472) (lf 116561655791688) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 17114341567) (lf 1130485979774369812) (lf 17114341567) (lf 17114341567)) (node (lf 9445746397716005191840) (lf 7305604288900155785236) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3285391)) (node (node (lf 1564827) (lf 981896874993221686) (lf 1564827) (lf 1564827)) (node (lf 127007083520195) (lf 137999447359520) (lf 127007083520195) (lf 127007083520195)) (node (lf 139654084813030) (lf 855771897110446112) (lf 139654084813030) (lf 139654084813030)) (lf 1080966172666970123))) (node (node (node (lf 11074084997) (lf 8265060162915189489688) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275464) (lf 1117012567777820744) (lf 101166882275464) (lf 101166882275464)) (node (lf 62128917192777) (lf 1130525565817438282) (lf 62128917192777) (lf 62128917192777)) (node (lf 3514795) (lf 972886378143219782) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 837764095804915756) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 16845586458) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224209946) (lf 7969885227341442498568) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244351)) (node (node (lf 7969822190145161576584) (lf 126458065748070) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 869299194036617376) (lf 1130525562193559572) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 129757741613220) (lf 999880487445594132) (lf 129757741613220) (lf 129757741613220)) (lf 3506559)) (node (node (lf 12953329821) (lf 136354877718582) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874309) (lf 1130534359360454692) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153054011731837104) (lf 891803991053746214) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1144024264971190283))) (node (node (node (lf 9740205138888510980100) (lf 1144050654995529752) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 1117015866581188684) (lf 1417261) (lf 1417261)) (node (lf 121510599237781) (lf 5682227753418909384712) (lf 121510599237781) (lf 121510599237781)) (lf 3293455)) (node (node (lf 99516339626117) (lf 1080958476085968940) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526425) (lf 1130500272620437512) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 7010456379322219577356) (lf 14832803997) (lf 14832803997)) (lf 3162443)) (node (node (lf 120409073885339) (lf 15302295658) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 137998776467478) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 999881586957221910) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1080949679992307723)) (node (node (lf 12013838499) (lf 8486421110491804434490) (lf 12013838499) (lf 12013838499)) (node (lf 118760746303624) (lf 1130507971483648042) (lf 118760746303624) (lf 118760746303624)) (node (lf 2040055) (lf 104465953325118) (lf 2040055) (lf 2040055)) (lf 1080983764853276683))) (node (node (node (lf 112711552835717) (lf 9371783744745506291740) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 136355549708400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16577519767) (lf 5903651732698609958920) (lf 16577519767) (lf 16577519767)) (lf 3375389)) (node (node (lf 10268893331) (lf 864793395116638266) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998013082) (lf 1130491476795719692) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2089183) (lf 101164465651724) (lf 2089183) (lf 2089183)) (lf 3539291)) (node (node (lf 86322065875085) (lf 125356808290358) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 1130525562596212762) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 882790194729222170) (lf 15906676909) (lf 15906676909)) (lf 131953475846155)) (node (node (lf 11611185285) (lf 1117019163908161594) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 138001461477438) (lf 1679437) (lf 1679437)) (node (lf 2105581) (lf 130854232637520) (lf 2105581) (lf 2105581)) (lf 139646433312779))))))
set_option maxRecDepth 524288 in
private def p29872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bdc57f8af716023c3c5684f31971a2ebc56f8f0f16993bde036826301360022048c5f5012210c421b84351dee3cbe74a8c3091a3002c3718ee911a2091a796c66b01ed3cae2158be69e532dd474a8b789e4f016c00180f685470a8c04a4f258c9e1ccc355400b80160894791c5f90bee17cc0cc8f21868e0c8a78ecf1d01293c7e396866a945317cc51a8a2d0b2a28a278ec66b0d5f1cb432d42a38cbe0a8c31d86ae8d37001c1ca4009851217d414f8ee10d52002402880550c5a2d2c5aa869b1d2a093c78dc56b16b13c66035806d16d53c5e05480a115d53c4e7898bb09e2b061476b4f1384c22f6a005c675048e069c0d1819f03322344036828f00162ebc5a38b65170e2eec05284371dfa04345d8822d15b13c460b5816d0106010c592400b848e19d4468828f00da06640d181a700162e345a68bf9086e3c3c7888ade9dfb014477e4f11845a2fba787c051005e027c0868f0980b63b6e04a8edb0c85002e1238675001623440eb828f00da06640d181a70bee17d42f985cd0b8a0984784832304420c9414f855d0d523a54316869b049e15ac5ac80511ded3c2605280a9173d23460cc819f0346069c5ec8b6b16962fa45c5828900d6014421b80a5012a195c31686a9051217dc2f98323064a0a94122c5ab17d5002e0cf8025003a17ec33a827b048e17e42fb85f50be6087c1918325010e020c0d381a303320ffc0b583fd068e08b42dd800b048a2d345a38b4316b22d74130856b09722342122c5f300a23bdc2b5824511c6237c2c788d6848b15ac21885f5048a09845b28bbb177a12e42d58a8e848b2e345b68adf17f2043404f82448017002c5a54bb5976a2b641d78bb69def0a3c0368bf517722e7461f8261014a10dc770400b97162f645b58be917ca0294144806b016210dc25c800a8ceb17dc78642478bf617dc12386751e123bdc13d8f0d83c60972785c54107353c062fb85f31e013c267848bfd1def17dc2f98ef706453c265eb824704be067c5c2806b1e123c1c052819917513c2676a81a718ad3c1e14280530bee17cc7828ee08ceb19d4123827117da01b413a8bfd0506069c62b8ed503462d8402881991752029404a86570c5a1aa412f829f0bee17cc782c325064519d658e82470dc606645d4809900d217ec33a8bed04fe069c0d1819f18ae2d845c28f07021a3c12783c0511daa3bec04a828b04462f5a782c23115e13c0e39986768ceb2c7412386e303322ea404c806904be17dc2fa826d04ba2efc0128033033e2e140b780750c9a18b433a81a703460ff462b8b61188a02c425c814e8dc717ec2fb827d0cf70a0431bc1dd04b918c639886d48497109c02a80950cb618d436c83928017053c33b867b0c6218dc32c86e3012a002c1f5424784963042122c0b100a201b42fb85f50be63bec04a8245048e281c0a689ed0cea13a43168687036d3bee05880511df5092e2fb85f30332092c5fe8f0186620c8a77fc62d0c86016a125cee917da092c1308bbf175208cc578804f014a0a0c03681a70346067c62b8b61170a3b540868efd8162025477dc65b1df318d433580f89deb0854779c66d0e3e1a5a3b1c0f700b619a439886428cc71a24399866284973bd42fa87631dd22fb42e785c5034e068c0cf819918ae2d845c280b104963bca77bc331182122f645e8c509deb17d42e785c5034e068c0cf8c57170a12e4779cc451de33a542454eef8e761c5639a87149ddb1a6404a863b0cbd3bae2fb85f306453ba62fb82589dcf17dc2f98ee586660c8a771c1d904293b8614f8edf812a3b763548edb8e62195a45ec5f501520a7c354862d0cae025421284270e49092e5c28ba91db23b5403585f70bea12e446888bd0496053c33b86310cb202540538c509db305ac0b6816f16822c7476bc04301053b562fa8433085e1c9661a8e95188918f631e87249da717f42e7837708c93b461028e929d9f0dcc766c4dd08c93b2e24a85ec83cf07940f385d882eb05240ba4ec98c3e17aa763c61f0bd13b160f080268c831904362463f8e1618fc761c6cd06553b0622384951d7d3aee06a8eba9d7f038c2334ebd8c821b141954ebb85623ae616e82c49d6f111c24b80d789be035c23343df80ca0f7a75ac2b101ba0b12759c62305c217b2758c6fd0e1a1aea37bc7390ded0bfe2fb82fd05fe0adc12b4eaf8042008c2984ead83d6095a755c4dd0afa0df420d47378c1616c439b87390e413aa629b8ea78c061192752c6170bd53a8e18782ce9d43006c01183869d3f0c0474ec1dd04ad3a6e18e82fc9d330afc05b80e69d2f0d5c1fa4e9586ae0ff2749c2d305853a3e09080b301cd32fe7478cc7076632fa748c6210be13a3e7458ccb076e32f2746c6910e621aa2180c5f706013a2e1e483b119813a262f283a49d0f04b40334e8581f23a0e36d8e818e3e19b273fc2b1058507860ef81e10bb1120e2f283a5090539f62ef85e89cf7171c2e984849cf3188c2f84e778bba17ba73ac4e90a1d39ce09c83d700cd39c605980e89cdf13642114e6d8be617dc5034489891217242414e6b95d212e45764e69840a14fa733c45108a6175c1618e65841e07ec0134e6389c21812730c3e50ae1397e2c08e5d89b2181272dc3e50981396639c87369caf112c22680268b1b162c2c680949cab0c1c1764e5383c60882134c29d04d1394621d843f14bd) (ReplayFast.packedGroup 6 0x17dc773823503463d8441546ab85322afc2e685fb0bee27d43558b6e93eb39b42fb879b130627d47ba89d293eb17e40ca83428f3717342fd85f70d5708bc29c89f485332afc73685f71ede1aac14c8bf10f363dc614d89d28f3717e40ca834485333de42fb829913a60b8450242999ef239b42fb829905370c3c4c1429985360a6412f8ee9033a17dc3ce879b16a22f7c7b8826104c62f245d98b0b03b208cc7b1825315c62cc434f8f6502121cb4323805a9ef339b42fc85f70682274c7bbc9831eeb0c3c5ff46ab96de2db455f8f6f0d562dc27b4c1cd06891aae14385f7157e1e743cd8e6d04be17cc12c8b6b04c23da45b28ad5044a02845b38b8103b2094c34f869d0e5a1ccc34a86ab1dc63cc418785410a8a0a945c285a70b3d3dbe12f85f71dd2067c5b58b6f1dce06640d18f6910562d8c7b0cb43021a2b5255fcf611ede2afa7b9cbff1ee308941148bb304c22fc27b7c19f15953db67ab8c189ed730642188c269ec317cc7b08313060e28c42f985c50bf23dac2f58ab69ed717cc1708ab69ec33dac1858f6d1ec226527b6c5c50bf217ac4e24f6b8be6271a7b4c23504662db41308b649ecf029c04a4f638bea17dc7b14f658bea17dc015802d16162cc47b1c0b502fe05a27b0c2d311f13d7e18982ee9ebb2dac2b58b789cd739ac56a4f5b8b9a17142f985630b493d66141828517813d560cc83469e9b0a5c7a4c5f30bf217ec0488f458b86168a316c433085e18b2791cf231e8a2bd40b68afa9e8b05cc0b78b209e472c8c5b1817115fd3c5e5928107168d237e46f8f4d16092ef6086805a953f17d45f28e9517c5298e396869491bf099c1318bac91af1a2c468c72d0c8d215e2fa8ae91d2a2b9a371c5f5086210d4316cbcf1d2a2f32199c05114c502462fb85f30646024400586e3179e091c46f81a315562f0403685f51d2a2f3421a85c50b9a159c7a483330bf617e42fb8325001216ec5ea82490b56150c4fe40919e460ccc37181a3048e237c00585fb0bf217342e28ee7012208cc2dd855f0c5a2d645748c410b56151442b810d03322e72316c2330bea3a547a7862d11ae08044688a9e91bb1ce4359462d8bea3a547a78aab1e2e0a2431685ab1e7609245f5462d8be62ac43fb88dd0b322b745a58f4503322e2a048c3330dc6237c00582470bf617e42e685c50b76157c0488bb9177a2aac2d5854504f62eb446e88d6812317342fd85391eaa18b4555827b012216ac2c38beb04c2235a048c09104c22f8c2a48a9e955717dc2fa8f068c5b07540298289185a310455582170b561a4431686a903320a840528b9c9eab17d474a8c410b56151454f4aab84be098431acee917c90cce2fb85f306460ccc37181a311be002c1238aab0c693c1e12e802507f92aae2fa8e950b9e171444cc1a7091518d62fb8be5179e09640cc825f173a067c0528b7900d6069c7838437187d0cce791806d0dc6237c00582470bf617e42fa85cd0b8a0ccc2dd855f15563d5444c8c41014a18d474a843518653d5e2fa8e95185d2aae2fa8bcf17aa3a542d58bcd0a862aaa772c0a501422b5a371c8df0016091c7728f230dc615ac7ab80a51dd60ccc44c4f57848e1b8c2b58f231dca10c4037863511bd289e2f98a271452163c5184ee78bee17cc16f8322913317ec2fc85cd0b8a16ec2af8f55174d18d602982890bee17cc04a86570cb618b431a86a90d2a3cc4191832505a60a942c7896e8dc73d5c7918ee500a6091c218806f11be0a243718ee911323b9c5c580950cb618d434a8f4515ba08cc5f58bad0a8a075410b4f4580a6025432d86350d2a195c3168643021a016c0028beb0a8a085a773cee71e45298e04a865b0c6a19ac07e48999dd23d12371c6e304be3b94123843100de237c00585fb0bf217d42e685c50332067c78380a516c616ec2af8ba70b561514545889915560f940408a629eaf3b94123843100de068c46f800b0bee3d5c5a582590332097c5a280a51e0d3d5e2b585fb0bf217342e285bb0abe2d7c7aac5ab0a8a2aaa7a9c16b029d3d361308b009d0f00f474349c38be6271c4e1858f13753b960058bc7001617dc2f98f4d1dca2e227a6c2470016237c0d18b4900a210c403782890bee17cc05280950cae18b43548bd50b563d32616cbcf0a9230b276fcedf05413d465e6854317a93d3e2a4854518653d3678282a49e9717d45b38b790a923a545ba4f4981522f427a3c04501053d160548be68d2701b402981d91e62093c34987330d391abe35786949e8707341a34f2180a63cc246ec5f71e422aaa46bc5f311ae23742c480909e83195c398864c9e7f011c0434f3d8076020a79dc5f70be628042c489fa913317dc2fa8a8b13fa052444c4f39886210d4616463b8d221a64316863b0c861b7434d4f37812a195c32d862d0c6a190c36c869b8d36017a79ac05300aa2f32799c1d304b93cc60ec82169e4309244fe48df91be06645c680a717ed2fee1a6839a91bf091c46f800b17860a4c02985f7033e2db403580950cb618d434a8bfb0a8a085c0e981d904ba2f625f9c5490729239e2a28bfa91bf17d4218843517ea3a545f948d98ad60d3425c83f091a316b42d58c4c812317cc46c88e711bd002e12388d10016066404848e78b2a239a048c5f90bee17cc790828f00da1b8c77485f70be608941168323064a069c0d180911e62)) (q (ReplayFast.packedGroup 6 0x2ee474a83fd176e0d241a88bb507253e5e33a8bdb044a2eb2785c04f033e2fec78586750bea3e9c5f28a9f07fa3e5c5f54f0b8bea306474a83fd182a00941a48f0b04413e9e0368bfb01f6065402785f5051a3c3c5ce8e9507fa2e9c5cc8f9786920eec1c94bfb8cea03ec0a18299032a067c0378bfb0ad62f7c5c5829517b608947bccf0f17592fee0278f791f2e15045fd8f9b0ab22edc1128c009f372efc1128c109f2f17cc11085a503b62efa7bcc06f0cea03ec0ca819f0be63e5c2d2806f0cea013c2a08bfb0ab230545cc8f7917c53e5e6138ba917da3de61468f0e81f7003c0a18299032a06840cf819d009e2d245a28b5116ba19d404f8f97169601b414680950cae196c398872d0c861b647bc8b590ad603ec5b04f79809e17d474a83fd16aa00941a4835104422d4c2a0869b875e0e5207dc04f0be616942ac854116aa2d7c1dd869a811f141c222400f832a06840cf819d009e023c0078b4516a22d7404f82911f2e03ec7cd80950cb61cb434a8f338bee3b8c10a8f33169503ee0ce819f001e2d441488195168a027c04781430532013c2fc8345169a0c9c3c38132801f065402b800f01f6027c7728b8c81f7023c0ca81a1033a013c07d82910ec63af40868b2317463d8c57f80691f4a1a643818f789f4b17dc771821513373ccc5c54763809e3bcc3818699042a004c0028762801f023c0ca81a1009e17dc07d82911336003c5d1810d1de61c0c34c8ee3042a3c9e7998be89de7013c325866f1e4d266e07d8291011e0654027809f012e2bfc7b18f8916462e2c08480ad1dc63bcc07b400f81f60a44047804f0be6266c38f865d0d2e085410d800f0a8202542d28fa3886e3b524cdc0fb0522023c0a18299032a013c2f98fa31f3a266c3c88fa50552168c4e58ba90b0e1634357c6af04353e962f985f713123ba445c82491715266e04785c5042606540d085fd0b9a17cc2fc860909d22ea42d28ba70ac62e7c29083cd0742266a7d1c68d0cda03ec04781950bea17cc4d88fa10c1226347cc82ad0b462ea207dc08f033e06540278f65172a027c086805b0c861cc433480fa9f4317d42f985f713620c2c4bd4f9f973a3a545cc4f9d8cda013c08680fa8637025418d865d0e3e1b027ccc04f0bea17dc08680f7036a02ac7cc408f811e050c14c8195033e067402785f30bf217dc5a28b51013e0a447ce83451f260c9c099879306261ed2099c19d032a2d140cf8b51064e06845ae8f970be617dc04a8ee10cae097c3988ee90d522d2c15282490b4e04cc4ec4f9d833a06845ae8f97033e2d441488195168a027c02785f50bee3e6c04a86570e6219347ce8af700563e7c75e8b1f016a05a40b5807707fe0fe45ac840316b53e7e0ce8f9d15ee00ac0d08b5d1f2e067c5a88291032a2d1404f804f1f363c2277fceff0cad3e760ce81a116ba3e5c0cf8b51052206545a2809f009e3e6c04a86570e62190c7b18b1f005a044c02d4f9b80da01a45a58f8915ed3e5e2fa842f08662d6474a8b54811f06540cf804f0bea17dc1668f65172a027c086805b0c86191439887330cae19a43278f97011e0a141458bf117be3ba47c4825d04be2c2c01080751f3305ac0b44f97833e06545ca810d009e3e5c59880ad01f13e5e0cf8195172a027c0d08c21009e3d8c5858069012a3e56217842908663db27c9cbf1059a2d327c8cf1f0cf13e3e2fb8baf0c6e2f627c6cf8d170909b60ee826c9f1b0bac5f64f8b83ba09f27c4c5f704de09627a0cf4101293e1e04f819517113e1605780ad16ce06745a44f8397b20bac5f84f8186d63992136c5f704da096a75ec1091d79235e46b81b49eff26f41898ab0964b0bac0a64af5805600b45928af5116a2caa7bec0b101ed3dee0ca81929ef3197c04a8429085e10cc7ab8b9c9eef1cec35ac7350d693b9e027809f036a03dc78f868a9d7b044c5a249c78e06195245ac2751e8d20ae0e785248df30ebc5b94133833a17cc0d085a316ba18245b0412d8bf204b40998342824317e4092812106851ace39a86f88d573af4359469396e206745a842998bea17cc2fb82990d56271c45a819d10562fc45a88051032a2e5405281a118421a4c5ef825d0cea00945e483fd050a3064037842f1dbe169c2d18f6e8d2702942f9806d05063b9c61385a30b4a169c2a08edf0d2610cc5e4855918293b9e21b8ee69eeb0ff460c4ee7850601b40528ee69ee317e42fd8f449dcf3b9c76f4f6f984e3b9e2d68c1a9cdb09745ef482b8be617e414d89f506820b84169896f1ede0c4c4e2429b864a17dc415829b1cd927d62fb89f4917f16b450148b5938e1aac14c88b51dce2d9a45ac67516e217ec45a827b044a2dba45ac5f30bee22d445f4ee78d56271c2fc8ee7064a0d0417086ab16da271c5b8828705323dc455f86910e621aa414f80a916f53dc67b789c716e217cc1898ab69edf17dc5024ee7938e2dc42fb8ee71ec33dc47364ee7938e20ac5b84abf80a617dc77182151e662daa4fac82b13a5271e355819f1e9a2db24cac69504291aae14c86ab033e0a6435588e38be617dc191833116dd1aae35585f3159620ac15388b591c60c4c45a482b8be620ac1838313146120ae2f989c7061626523cdc3290c83190435946ab8bee39b445f82a713a61aac3cd8f768d57067c41542998d56067c3558299157e20ae5b7819916c6) (ReplayFast.packedGroup 6 0x302c058868d17623bcc329468d801e2dbc035810d013e013c1368bdb1df60a2c04a8429085e10cc7ab8c028ca7013c371421981f6043404f800f009e08643298bcb0d1a2dc45f880b11efa3b9c334816b02de1cc460f8b0b0c86017445a802f17651a3610c8653021a027c14887628ca7086400780fb021a027c0278b67179202c47be86531dce19ac581816b02da1cb459386bf1dae1a345e0828d11a30bac18b421981f60864561468d84be013c7c4827117862eac143802f053e016c46886ac8ca7003c5b3806b01f6043404f804f0bee05bc0da83970d1a0bac38f8bc10ca6096412f802b00e90e5e058806b072d0866007810d013e013c1668b71016208640b58ee50369086600782cd16e201ac04f80f3009e307c60d8ef9005200ac017803116162ecc6098083010a22d412f84131f26306414284251dc103ee086809f01e6003c02785f30bee0c9407d832304320b345b8806b17f6307c60d8ef9005200ac017803116162ecc6098085116a104c7c98c19050a109476d80609df3003c5b880b1021a027c027805d1de7190c398866901f139b62fb81d303b239b260fc1ab01e6003c0d48c1b076a0f2c60a8473183d2fee00785f70be60c8c1668b710162043404f804f02d62fec0db8ee59df21a2a5fdc1ab001e17dc2f98323059a2dc405880f30352043402780f90cd21cc43218bfb1dca307c2398c15076a306a772c50918352fee086809f009e018210cc3250bee17cc07d8323021a003c0278b67179201ac0588307061e2f1c417821902d60e5e0a683099df219e210cc00f16ce06ac2fe85f30bf217dc43f816d03622c9c4f981370a4903ee086809f001e013c07d821916ce01ac7be86690cda1cc438f86430cba0c2404a839717561b8e017805a872f027c027805b005200ac58188b501062f0c1388f58861b00ac5fd43098bea17342e285f30dc618b45eb8bd30b4a069c5e48fa105360f9c5e78e950ac50866086809f001e2f2c1848b6d04322d94136830d16d50866086809f001e013c2f981d50ec63bcc1498703170a1a6410c430997960c24086809f009e3df433487310c860e5c583802b00b52f2e086809f050a1d8a1cbc04f021a3df4336871f0d2e19a43988643013e17cc1cb876300b60a4c002802f1796086610c8ebd8a8216925fdc16f00e92f2e5f6826d177d0e5e086809f061b0a2c3b140fb81f617f40d5800f031e0c26027810d06123df433487310c8619b438f8697021a027c02785f30ec6016c142828b052600140178f8f04323e242a085a517d90c26086809f001e1d8c142828b16da3e245b540fb8bfa06ac007818f02d6043404f804f0bea2d9c03580b11efa19a4336866b0e621c7c39686430cba19e40a6814f01f62f3c74a83f908262f345e88bcb076a00c402e40fb80d612e45e981a717920a6c18483e70129003e2fa85f7033e06840ca800f01f60c341cb8f8717922f4c5c48ee51e122f04774825d04be0084012816907fa05ac5e7806f17f60c9c5e18f9d1f121c7c581865300e92fee0868ee51f0e06d4773868d1f0a1c7c59386531ec601d45814397834206742f98675072e3c745fd8ebc9e3b17d42e285cf00da01bc77fcef117c93af633a830d01f606540d0819f033a013c75e8bdf1716027c0868f1d012a196c77f872d00063cb278ec6750b8a17cc2e782951f5e2fb277fc0fb032a19d45c5810d013e3bfa75ec0fb032a067c0ce804f0bea17dc7d58f1d1d7a04345c88b951f5a2c8c146802b016a02540b4865702d61cc4326807504c63e9a78ecfab061a03ec0cf804f1f62000c7b280f7051a3c72141c28d05062fc27d8c1a1033e067402785c50be6173c7d58eff012a0a341478c271f5f16942ac848a9dff013c77f4fad95fe3d8c5914fab832a3e6604f8f0b81462e7a1cbc675061a03ec0ca81a1033e013c6108ba317d2027c036828d072e025432b865b0e621cb4343866b1f320c9c605822917f10e5e0d085f5177a30fc74a8c31084e3122186c0fb001e06540d0819f009e17d41868bd318422e8c33a809f021a2fa4605806d051a08945dd802f1e1e016c32187310daa2ef461f8e9507fa30c4012834906a208846148541075e0e5a5dec5f3085a10c46188c570d1315642d2464f8ad630fa186c0fb001e06540cf804f0bea17dc5de8f8717922e24086862d1dca3c245e08ee904ba097c010802502d20ff40b58bcf00de0c34399864f00ea2c0c7c48bc3064e0a1c770430d8cb21a2404a830d03693c260078ee50c5a03ec0ca8b89021a067c5e48f87009e01b41468f089dcb00ac0168b031ec62c9a316c5f50c592ef62f98bbd17f710dc21484331daa16942ac8c2e977b03ec0ca819f009e2fec36a87310c863c2c0178ee5177a2e52772cf0b005e2fec36a87310c8619d407d8195009e3b945c58bbd813e2ef27d4c29517d93b965fd86d90e5a196c0ca804f00ae01b41468fa9012a027c7728fa784522e32785cbfb0db21cb432d8195033e013c78582251f2e2ecc5c3806d051a3e9a785cbfb0db21cb432d8675032a067c5ed8f0b00da3ea45d94f0b8cea2f6c0a182990be617e42fd82231e16300c2b58f451f353ea6027828d17223e9e04f80949e1706840ce85f50b8a173c7784bfb809e17d45fd8f0b176a076c11282211806150474a83fd181a30041a483bb07292ed602780570bea))) (q (q (ReplayFast.packedGroup 6 0x193434e80fb16960bac2b58252843306ec0078b4300d62d1404f8b51009e17e414b834513ea266c5b08597144d06ee2fb81d303b209745a540a1809e01640d281a716a2003c5a18b4903362d1404f80a100d60a442f985f90d321a4438187310cbe1aa40dd8f93068a0a944fa85a70b1a168c5b041bb834a01640cd8b45013e003c5a1806b1692069c5a88291009e1a64381865f012a1a5439686bf0d3e19542fa85cd0b8a17cc07d8b4b03b20bac18c82530b322d842d2856316b63a542128b5881f7003c0d28b4300d6066c5a2809f0bee09647c4825f061a2bda050c06b052217d42fb8f330d321a54381872d0cbe1afc04a831705d62d2c12e802507fa2d642128b5a80b303ec0dd82190662016416684e701620a4418280f3001e013c27581a901420e6c0ea89b4863717d421884351f3d0286182800f0bee06a46058bf90676194c346897480b303ec0dd821906620b342738291009e0284325805909d60c6c62b44eb859a19a4273431b80d60a442fa85f30bee0c6c5f482eb12f626244c68982863717d42fb825d04b2009412f83fd1dc210c461f4059809e0a4416680a10c96139c035800f09d6016436e8609086e0c6a36ec5f7117a3e34356c25f04b1192e2f985a50b4615042d386ad0435139e148800f09ce2afc34c87030cbe192c007804f16f62e040518429079a0254000805e873717cc02c82eb1f1e0e6c19d865313320524274886f0382263a1cdcbdb04da2ec202cc5f50bee01644bd4331801e0cc45b880fb172a06ec73680f316fa1d8c10c804f132a2ffc5e5839b184e1b747c980a113351b762f985a30b4a17d42e685c50bee158c74a8c190972273c50a82a904b2230c1248bde8737003c5b8806b1cda03cc02785f5052610dc5138f93138e085c34c87030cbe1b7404a839b012e306458584b91f1228542b58bde944f0a4c02780a1012a195c32d87310e5a1aa434a82a5042e169c2c38541144d2f2e0078b7100d639b402785f7037e0cec7c980a1050a266c61384371dc2097c12c8bdf1dee09845858f471765266e14285f30b4a168c2a085a7042e1ab674682a4866303ec10c81bb0be606647758331050a0a2c1498b8d17162ea477482ab0b450cc602785f30bee2e441988b8d01422f2c5d485a50b4615042d382a50d5a1cb434a82171e62266a5fbc25d17152f2e2c2809096fb066c0d38b94843308641928eeb15952c861d283a700bd0e6e2fa8e9507fa30541a484330735271e2a28c22932b39b4058804f132a26d64be8214932b17cc2fb828505160a4c5f88bdf184e096415485a292fb1a64381866f01f91d8e6108199174508660dd80fb01e6003c02785f30bf617dc1828291059a3e8414d821909ce01ac33481a912fa2fe4050876302122cfc4c6898905d605245f4887704ba09640c281dd050126362fa898d04361a64381865f012a0f9c2cc8c3f18ae3a547ad498d8be626324bec2cd0522013c2f985f70d1a26244be87030d32086c4c6c5410b2a169462b497d809e192c605822f17763154624802f079a028c02f468d80d60a4402785f705d605245f4825d04b23e240e9825f1632085404b802b00ea271c34c4669859a0a44334468b84be0932334c19b09d702c402780fd0cda1c7c34b8fa489cf2dfc0cd8b6284330b3414880f3001e17142f985f70b9e139410c84e70c120c2c5c285a509160e845c08977079a2dea273c5f30f221394079800f009e17d42e285cf09163a545bc842f09ce0254199865b00261cb44ca44e7801e028c5bd4219860a03cc00784e503523e842fa85c50be6173c03580b109720164185814910ee07044da84e70666122c0518e9518710166058806b09ca03cc2e285f30bee173c4c484eb09d20ccc4be81c5090a1264410805912ed06ee07d80f3001e17d42e285cf16ce2e240cc819b17922f4c0dd821904c717d42f985f71f420c1c18789ee837703ec5c4819b17a618b40cc8bc9001e2d9c035804f0bea17cc2fb81bb17ae168c2d382631782097412c802504be0ff45e784b90ca60aac5e180a1050e0a8a329c5f50be617dc4c68a1b0626273a131c0fb1712066c5e980f303322f240078b670bea17142fb85cf05d6098c10c89ce84c703ec5c4819917920a342f981bb17ae168c2d3819b17a618b40df82631786164619d8bc684c7003c5b3806b009e0284151825f04c609845818f47175506ee07d8b8903362f4c0798199179217140078b670bea17cc2fb85cf0c1206ec5e082eb13de086625c8ef1179d06ee07d8b8903362f4c0cc8bc90c120a54316800f16ce01ac02785f50be617dc12e8259004a097c1fe8bcf0972286c5e3833b1786028477040fb81f608640dd85911e022f1a2c8cf49043106ee086809f009e06ec345872d0c8e19ac02d810d009e000c07c41bb8d1a069c086809f009e06ec0da816b0ca619a433687310e3e190c354865d0d2e016c0148001000a00ac2c88bf90a0e2fda2c8c5f3050a0a7c1528095042e097c2d385910106168c58e4653813e04340da816b0376194c2fc85f70be60c8c0d5868d068e069c007804f164e2d945bf850516fa03e405580ad16420124160813701cd194e2fb868d021a027c007804f0ca6190c32387310e5a19a43568b2716da0a1414f825f04c209645b54b27816203e2371c25f1dad1a360d3810d013e003c0278f0116de) (ReplayFast.packedGroup 6 0x1c042758efe8b1710d40cd858c849f3a5461f424580b219d45ef800f1e32013c2fa802f03ae006412783490ad63dd20f8c0590be607c42d1800b0c9609141938f6e848b07c402c85f30b46002c2fc81ab068a192c12286750142003c78c804f117a003c02c86751e32013c77085f30b16164c51842458be6168c7b7829d13ea0a742f985a300b219d42fb824513b216245f682611f3509162f985a3001e016433a8f8d04920912325c5f9035601642f981f10b46002c1a28675001e17d42fb864b0caa28d450b89d5145a09245f68b6b17be18240a5814906262fa40d28b4b021a3b9a32ac675064e3dcc5ef464b80b219d42f981f10b46002c05085f903560d14007804f0c963c642f985f7054628d44ea8a2d0b323e34613464b864e309c325842b086210d47b6464b801e016433a8f19009e3b7a316cf39186a10b46224597984206945a842959176231c18988b283e317e407dc5fb0b850286141828717bd016607d819700b22e2404f800f16ce01ac14a804f01422f4c31680950cae1cc437885f303e2168c2d38bd517a20e6e28383cd0889016614a85f303e216942a080fb032e0284007804f00b22dfc5d1806b013e0e6c277c5f30b4a17d42e685c50ac6312474a8425187d0e6e04a865b0e5a1a542fb81bb1e623c9a02cc2950be607c42d2854101f6065c007804f0bea17dc02c8b63013e0c3418b825d004a074c1fe81bb00de2de218bcf1916d607640dd430d8bea10bc2198f2880b30a542f981f10b4a150407d8197009e17d4035805904363c2c0dd842f08663e7a10dc5f703a607645fb405980d6016414a85f303e216942a0804f0bea17342e285f7013e158c1c88e95061a074c009800503b2097454f842f0972025432b86590cb6197439887330e5a1c7c32186770d2a1c0402d8153029e086c18981af09d90c360dd8429085e30e2152c095064e3b741524059852a17cc0f885a50a8203ec0cb81a3014201640278693172a39b4610806b013e3e540dd42958be607c42d180fb034617dc14a8291050a0a2c5ef829317e10a562f981f10b4603ec0d185f717920a341438bc117860a4e154825883e303ec0d181f10497092c14982951791092e5eb8291184d07c618b80fb032e068c050800f009e17dc1868bd7170a2ea46138c571daa01ac04a86570e621a3c1258bed04ba09640e981dd04be2efc01781f08497003c5c2806b009e3b5404a86590e661a7433b85f505d60764126825f1db205340a880150972311474a83fd186a0d4461583af04963142186c31701f6068c050800f0bea0c345e98c2116fe0e6c5f482eb09de10c421a858d9e5e30fa277c39b17d207640078b7f00d6013c2fa80950cb2196c399872d0d3a1b64129856b187e3a541fe8c3106920d442a484e78d3630a21cdc00f16fe01ac02785f50bee097401281d303ba0ff45dd8c3f005e10c40dd80950a82152432b8c310e621632186c31701f6065c0d1804f0bea17cc2fc8437061a0d141cd859700d6025432d872d0db2139c2778b8917922f3c5e186090c9513be27785f90346065c1a285f50be617dc0e981d51cda09747c7860917162f94325c3270972286a277c437009e01ac04a865d0e3e1c0432b87310d5217e40d18197068a06ec27786090c9619545ce84b904c513be21b85f718322f7c5f884b904b2097c150858f09dd192e3048655064e192c131465580d610dc2fa85f31436289c325c4b917e9165e2fc80fb0346065c1a28437001e17cc2fb8b6716e22d8c5b68b6b0c120c9c12e87b503a6289a1cdc5f901f6068c0cb830d068a10dc007806d07362d9c5b88b6316da07641938a26861b10dc18b800f009e17d4186829916ce165c78c8b6b1eba02542b58e9507fa196c7a58b7506920d443968b730db21a6a2cbc00f009e17dc12e8f89004a074c57d8069005602540dd86570a8215243988b750b1b190c590430d886e0c5c07d81970346013c03580950cb61974396871f0db21c041cd84e7061a2e542758b9c861b10dc18b804f00d6025432d872d0db20e6c273865d0e3e1c0432b87310c9a03ec0d185f70b1a182427784b917ca09647c4825f061a2c4a2c6c06b0bee2f7c12c8f8904be0c3458544eb8c1212e427744e7809e17d42fb83e307fa00941a4835104ba2f845e084eb153d0e6e18b80fb034617d42e685c507363a542b384e689d7152434d44e78bea03ec0d18197086e013c035809507360ff41a48e950cb61cb436c84e717122e7c5cc83b517e5139e05080fb032e17e42fe85210bea068c21b804f00d602541cd83f907fe3a5432b87310de217cc2fb84e70c120bac50089f30a0e3d5c2a48bd089cf306c60a8507076a11021cdcacb0bea17cc2fb860905d627bc25c8acc843317d42fb821917290cc62b589ec862f03ec0cb8f9884332e74175856b097227b20ddceed042d03ee02c8abc814301640d28b490376003c5a1806b034e2d44148819b168a027c2e2804f0bea17342f980a10536098c07d8b610b4a150410b856316b61a6474a870316b2197c212809481f706ec0078b4300d60a4404f804f01f61a64381865f012a0f9c21584351eae2d6207dc291042e15145af40a180b206945a481bb001e2d0c03581a716a20a440cd8b45013e013c2fa85f30142085c2a082190b4a2d345b0854916aa3a545ac8431012a195c32c87310e66)) (q (ReplayFast.packedGroup 6 0x110c04a86570e621bc4321800917ce2e2c1da816f160a22d40218085175a0ffc0178441035e0172077c16b001e016433a8f19062a013c0058443012a1964399869d00120a5c0a486890d1a03bc002802f15ea2eb458086e3049903be00780590cea3c6418a804f0016110c04a86570e62190c2fe85f901de14840d2869b0daa2e7c5a28b23076a042402e46d5828e003c02c86751e320c54027800b0886025432d872d0cd61b5234dc5f90bfa03bc29081a500b219d40078f190016110c18a804f012a1964399869d0292002432d872d0d121a340a3816b0cd61a6a077c0590cea003c78c800b08860c5402780950cb21ccc34e81490012196c39686890d1a051c0b5866b01de069434d86d5168a2c8c08480f88dab05b43498b1e8d37003c02c86751e321afc3498aff17161a6c5c346bf96962bdc5a3869b9dae1a2e0eb868a8d27013c08680f88d1b05bc5c58b8703ae099412640ef8012002c18a800f00b219d478c804f088602540a48689028e05ac32c87330d3a18bc18285fd0bea17ec2e781a90d1a05b40b786bf01661a3c34d869301de11941b683fd004e10840e98ed70032097c1a6824d17c903be05985d101d203bc09282c28d7f17cc2fb8b3d16822cfc283860913e51a6e00480590ba202cc093868f01ce08a416146938bea0fe40428b1309722c62347c0590cea002c2218315001e3c640258043086e2c32346c0590cea002c2218305062a003c78c85f517522e2c5d1843704322e5c1a883fc8d13088c02c46698caa0eec1148c0c8cab003c02c86751e320c54027800b0886025432c87330cee195c39886430012088c02f8003005600bc0a68b871e222c0221bc04f086d164e02c8675001e162e14c8f5d17090fc62b583f0872f003c02c867516d6013c1cb444580b219d45c5800f16d6013c2fe8b05031e05bc2228be9072f06945a5810d1efa0e5c18381b4888b17d42f986090972223a221c28d1f5110de0188094886b0e441ccc5c50b9e122a018c6570e62190c0278031075e017a18ac00b086a109c6284311821a0e5a005c39100b219d400780570bea17342fd85f7001610cc216842718922f9c5bd8c4d1872069c1dd83fd18360d4417583db0a6e276a005c5f30b46169c2d2854100b2003c33a8f19009e17d421b800b17d6313414683b5012a111432d84430e5a0ffc36c83f9072a0d34620400b886e17cc2d185a70b4a150400780590cea3c6402783bb088a002c2c583991e3217d42f985f70db21b6c396871f0cb619b404a828d17162dac5f3819708862d2c1ff80b107f203f45f28315062212e44f7458b809e016433a800f1e3217cc2d28541086e0eec2c9819b0b162fa22c9c00b009e016433a800f1e3217cc2d28541086e0eec5c5858b851a3cda005c04f00b219d40078f190be616942a084370776002c2c586d90db61cb438f865b0cda02541468b6b17d206945a5810d164d162e02783988017013c02c8675001e3c642f985a50a8210dc1dd84450b46169c0478be7051a002a222c5f50de61bd439686c30db219841ca809506920d3414683fd17c910de004800f086e238c5b844378be616942a08445184631340cc81a3076a2e9c21b8b5e888b00242f985a30b4e16942a0800f00b219d478c804f0bea0eec2c585930caa2e5460d819716a202c41cc86d50dae1b6c39887330e3e1bc433b866d0886111407c83ff0a0204141fc8bff18320cec25c8f5303a119560048f0103322e422c9cb7d0ec5162e1dd85f30b4a1504027858b09ca069c2cb810d0162164c74283948b27001c77c458b8012162c6108f011815162e1dd85f30b46169c2d28541009e164c0d1858b086f02c421b45938bea306c28384450de61cb436c839506920d347ba458b8356002400781a909cf3c045a74437809e043407c8e83073100260048ac6853717cc34441f1851a0bac00a801702a60fa412940098be617e42fd8f450011002e0278f36801301640058acb0536016433a800b014207c40078f19009e17cc2fc85f70b160c6c04a80090cb62d8c5c583450e5a0bac4ec89d30db215ac21b431b88620c6a004c19b03e20164005867501420a6c2c5800f1e32013c04a86570e621aa4004860917d2302c11284e71775002600780590cea3c6400580a1009e025432e871f0d82065c14d831900122d2c1758b428013003c02c86751e32002c050804f012a197438f86c105360c6432b87310d52190c0cb81f10b1617ec0048bdb1f2e0894017827b053e016c46f81091e2a2ca2004c00f00b219d478c82eb05320924004458b801e016433a8f19009e2ea45f6819b18ae3b5404a86570e621aa47cd84e784c20a7a14dc0590cea002c05081f1001e3c6402785f515960a6c5c28ba91f1a065c0cd8b6118ae02c476a80950cb2196c399872d0cee1b640a984b9188a3a541fe8c3506920d441c983af18550a6e027800f00b207c4005867501422b2c78c85f50536164c2b5831b012a196c39686d9086e19545bc8e9507fa2dd41a483510df20e4a21bc31b009e17d43048595086e066c5ce8e9507fa2e641a48351072a0ebc5cb4437809e17d461f8e9507fa30c41a4835109cd0c6e2fa831b086e162a32ac2eb00b217d42e685f30bf617dc5648acd13f208941fc83fd0c970dbc29e45939e3217d42e285cf17162dac7958197033602545f4865d0e3e) (ReplayFast.packedGroup 6 0x52e01880930432196c396866b034e13940a582eb0b2e2e5210cc65b0e5a19ac32b87310d0e069c02c867517be0e5c5c5414796aa2f8c60a80b11649024e01881a5029208640498061028e075e18d8ba8828f016433a800b04a2024c0a3814902d600240078f1902da05bc1cd842b08623d5c5ac8b39162622d476b8bb904be075c126869f0e5a19ac349439b828a109462843198e5a18ca128ca9f08622fb2030c00b0012003c02c86751e32013c14d8c3317322d545f18c2f079a043418a869f0e5a018210cc031034a069c02c867504320944221866c84a300c40d381a5043205240b5800b0012003c02c86751e32013c2fa80950cb2196c399872d0cee1a74370866b049e0c5474a831917522df45ce81f10ad60fb412883ff00e6097c0448afe8633051c0a4816b034a002400780590cea3c640b6816f0d262c7c57b88b50d7d0c560b58b9902da05bc59a8b0f116a3b5c3458bb6849f003c02c86751e32013c04a865b0e5a19ac32b87310d0e002c0048bdf153e2e2c5a58bed088a22d47bc421982d6002c004800f00b219d478c829b17322d545f18c1502de0a3458788b51e1e2eda018c00b001e016433a8f19009e17cc2fb802f048a00c40d4812b048e0a3c04a86570e621a1c10c824f16ba1b745d1424f80b219d4005802f001e00c40d4812b048e0a3c1228f190bea12e418a8e95173a093c5ac43158016003c02c86751e322e645aa824f821a3bf210cc00f00b219d478c800b048a013c0178031035204ac123828f012a1964399869d0bea05ac0a4824f043230c2127c14902d6003c02c86751e3200240058245009e00bc01881a90256091c14780950cb61cb433586d90cb21ccc34e85f50972093c74a8b9d02da05bc59c8b13116a110476b424f828e2e643498b548257002402c800f03523c04005829b1801018632380608063016400582450cea00bc0078f19009e17d40d1803105d60a3404a812b0cae196439887330de219dc34e80ef029a004c129824f1862315c74a864e849f016400580090b9a17cc2fd85f70972051430482230a7227e2122c5f5048a3e8c6188bbd049d091614d8c31085230ba095c16b00b219d4005802f034600c414682eb001e3c6402785f5012a195c32c865d0e621ccc38f86f10d3a1b04077812b1862315c10ccba31d2a05b40b78c3f167e2c642b58ed704be0942095c031051a0bac2fa84b9028a182418c812b17323a5410c412b8bfa17cc2fc85f702da06c40d689f3105e147c0958127165905162fa872481df002c02c85f30b460a6c2d38c31173230cc1cd8c2e806317d460a8c211d2a12e460c402f953e12e45f4400b801e016433a8f19009e002c18a802f170a2dac077828f012900be017800b00b219d42fa85f709ce051401889ed048a069c5ef8c270daa0d262b58c18848b1b5c21a403189ce051436b802f009e091401881a716fa0c445a8403189ce1b5c18a800b001e016433a8f19009e06a41238031012a0a3c1a480b1169500c612284e70061091627386d7062a002c0a38245034e0d2434d44e78dae19a20a2c1450dae00bc18a800b001e016433a8f19009e1b8c27380950de610d2273c6d7005e002400780590cea3c6432c87330cee053c05884e716a11b8e0a286d7005e0c54005800f00b219d478c804f02961b8c04a83490de7069c336cbdf051e309a1a4c0590cea003c02785f50352091c1478b8b16962fa425c869317ca19b41fe871f06920d4436d8393075e2f82371c02f0cb61cb4335803109ca069c5be85978d26165a018c6570e621a1c36b8009001e17cc2fb81a91e022e4401886dd821a3c140da40318dae17d45ae84b916b20ff4018835116a51b5e01783150016003c02c86751e32013c07981a30b2e2f7c613828f012a196439986e10daa236460c46d5801e016433a8f19062a013c017800b184e2f7c14780950bea0ff40188351182505161c885c50b9e051436a81970336122a36ac245034e09140d184348d3709140d1800900b23c0418a800f0cea3c6402780950cb61cb43358b910c5f1a4c5a7424582d600bc18a800b0012003c02c86751e32013c5ef8c27172a0a3c0b6816f012a2cc45858659116a3b5c3998bb304be18bc34e82448883097c220468f8bfa17d42fd80830112007c02383fd08351a360cb8669833610d2220c00f00b219d478c824d04a2075c5df856b176900be02c83910016003c33a8f19062a013c221809501de00bc0cb819b073103be005800f0bea164c1fe803106a22dca017c00f00b219d478c8315009e002c22180950cba1c7c380865b0e5a19ac32b87310d0e00bc2208bed17ce2e2c077839717d2182428384ec888300bc00780590cea3c6418a804f0016110c04a86590e661a7433b800905d60534009824d04be19a221bc461024e12d2077c02f001e016433a8f19062a013c0058443012a196c396866b0cae1cc437886870bea2f9c5c583b5072e2fa425c850717ca11041ff83f8805f003c02c86751e320c54027800b0886025432c87330d3a19dc0b580ef005e3c8c32a82eb086e054c00980af049a2ccc12f8689808e020a32acb8b02da2ca2017c0ef02d6003c02c86751e320c54027800b0886025432c87330d3a19dc004802f05d61a240a9868d00261a3c126825f010619541da8b16805f05ac00780590cea3c6418a804f0016)))) (q (q (q (ReplayFast.packedGroup 6 0x9b47c4825904ba063c12f81d300c2165c5e68b49171208645d5834d016205bc019809900320c6403a4597859a2d545a28af70a9202640dd406180c23d447a780618bea17dc4c089af029221ca02cc5c50b9a159c2fb859700b22f345e08bd505d615ac03045a98b8a17342b385fd0bea17dc5eb8b61186a0b3462d8547130226bc7c681491f12063c439439987320c467ad85f9032e0694188823506860fbc131424f96b20b344c089bb13820bac185858917ca264c12789bc80b30b3402c82eb1695165e2fb8ac502a30bac0a8415380122b7417581528b23164413141478bf217ec2dc85fd0842052c0a3859309d60b341848bd10b522f522c9c5f30b26270c2ca85871395051e5eb82cd0bea31440a381450806267a1f8c34307e116360048af108622b6c029858c8b2717d44d789bb07ca2682188c5c50b9a159c00485f50be62b6c5788ae71cd60c445764319863219420a5c5fb0bfa10842fa85f30bee052c5ad8af70806277452e8313133d16360048adb15d62b6456882910066100c04e80799e8201e2276c97d04390a3e11a8b4e84a713ac1298263051e0cec60844eb8972052c1668bd28887110c57144e790da0c3c43c40598bee0b345aa8b61072e01620a9c0090bee2b6c569815315e111162fa85f317d200bc30489b0888708d45ff41f18ad607c4501444180122aea21ac0a7037510ae61c80a717390d260048ad7014e2baa146c349051a0a2c5e4434986922f7a1f8c00904c639ac11a8c0307df12e460543ed8972098a1cbc39716c10e6e5fa8bd90ad62ff2141c515090d028614180a117b10e5e2b58b4a86930a445e043318c62190a131c2630ca50c6e1938652862b157c54643118c12152454643098bea17cc54a8a8f0b2a2a2a147c5f50be617dc175860913dd094e2fa85f718622fa462b8e9505d60cc461f42518d5e0252127c2ab04b109162fa8429084a163210ccbc11f122c0a0f8c5a70be617dc503858f03af17dc79d89fc80e317f42fd8071080610842f985f713c227942ca89de82a70b340a8c56b1305051e5f68f891639024e0358092825701140454121850e0a445e140ef8be63dc2049c0b1059a0cca030c54313f501662a489fa8063091c61340138be6228c45085871139003e62285cd0b8a17cc2fb8567185a2802005c5f507f90026007800901462dec00480a300b217d42fb800b0332066c0098f5700c200c404980ef184230fc62b82eb066103be04980610012028c0098f57001606642fa85f30bee03bc4f689ef024218241a4412180b20024051801300623142077c00b03320024051809305d6306a049c0590012028c33a8be680c3004c00480a31eae30e400584b90012028c0cd8c4880630a6c61740138d1a002e7cc800980b2003c2fa800b00122dd474a829b0b250026005800f00b219d478c804f006200240cb81990336094c12280950cb21974399871f0cee1a74370870100c20a6c2fa80611d2a024c009812b0162054c1758aca80272d840098c2681272f7c54f8be909d62fb2030cb5517c63054009c0b105d6054a004c0310016003c02c86751e32013c2fa85f30bee024c0d381a504a6018400481471d2a004c07786770e66196404a83111ed60bac4f789ed061216645d440ef829e054405882eb16a1004e02c800b034e094c00786751e32013c1288219012900260308093034e00c400585f50be617dc0b580ef0012004c74a8f6b05d627bc4f685990735004e61a862d08563d5a004c16b01de018402c800b0126069c12981a50062002400786751e32013c2fa80950cae196439887330c8619dc34e86e10026048474a812b0162054c1758b951832307c08683f1000e0172095cb5116b207c41f84121982a0bac18a40ef80c201640058093034e094c0d2867504a2093a030c0590016024c0d38253034a19d414d8be3028e305417580608127016433a80ef0126002c1298247051e00247808bda81df024c02c800900160914018800f0cea3c64027809501de3c040d18247001e016433a8f19009e025432c87330dc200c42fa812102563a540eb801501620fc45ac41d79722003c02c86751e32013c04a865b0e5a19ac317412b80163002090c0590cea2f6a077c65d0e3e1c0432c87330dc21a7433b8f190bea06a40778151029e005409082eb182a309c74a83f11831048632e871f0e022f7c5c58be917da1824276850717cd03be2fa816b01de004c0908c15172a3a540b6816f18322cc4585856b00860fbc1ff8084824317d42f985f705d60c544f789ed1d2a182432740139752309c76c82eb04be054c009824c81df17d42f98bdf171619545f48bed0c1213b40d881af14360484425409380b2002c122800f0cea3c6402780ef02561bd40d186c304a6198404a40318016002402c85f50062066c0498e95159a12e4567414b96ba12e45ac414598ae12e40a2409384523002018c00b00b217d401881a7034a024c129814b0636051c74a829b1ed60bac188830903ad0c465b0843116b10c260278310828f06940d3800b001e016433a8f19009e2e645aa814701620434184431b8cea2f8c14d825084a7094c146828f182a0a6c61342538cea2f7c5f1829b0885052e0498031034a069c005800f00b219d478c804f0bea025432c87330cee1a740a38e95053608640a5814d002602c41298f1b16c1) (ReplayFast.packedGroup 6 0x23e0078009025a003c2fc8145028e023c1168341180603bc049408f828a003c33a80ef00122b7c57485f90bf62bc42df808e828f003c33a800915ba08b45ed4145801e08ac004822915c104b6571822d17fd024e0498c10805f029404c8b0680270e84243400f805e066c0098b7900de003c5b88b7f025a2e143048b6f170a2db40048ad50b9a17cc2fc85fb046616ec5c085390b562a9a096cb7f061a2dc45b3805302422db40048ad50be617e42fd8b7b01522dbc1198b650b8607540dd85410b3d00be0098b79001e2dc40908b6d0bf20d145b18b7116ce0a6401783e7063500be037812d005e2dea096c0a500a60a92017c5af1701004e565802f0336004a030c5f300c20c2c4d240938bee0bac0a5408f801217dc56e8aeb05d615ac45f40138026003c0478c45187e18246228bf5179e17342e285f30bf217ec0a2408f8126004c0078147011e04b45e985cd0b8a17cc2fc85fb0b76157c62a85ab0a8a28a40eb830b156104b62e685c50bf217ec096414787da315a049c013001e17342e285f30bf217ec0498bcf17ea311461f8609028b16ec2af8c410b56151455840938bf2003c1a0802f002617342e285fb012605145e9812d8b76157c09641458126023c2e685c50be617e42fd85bb0abe04b462a85ab0a8a3dfc0eb412d8bea17cc25c860906122a4c07dc5871519024e00485f50b9a17ec5788bd718ae08cc25c8539135a0b340cb8b60811f2ff45fc84b90c122ff45e185f50b9a17142f988e7062900be009800f024201ac2f985f90bee0d140178bcf17ea31145ce8053064e029407d8c3f034a2d644fa82cd12ea266417585990b122f9435682a2805f17e40078345002617dc04781a5005e0964560825f04c604840358ac7064e02944fa83e71586014c770402f8bf20d1409085f7005e024c5c48b8b17522d1416681508127098c0358327014a27d41f3839700a2025432e871f0d8204b42b58093178104b65eb8bed059a234207dcb9d188a01ac2fa85f30bee3e8c30480951436276432b81490e621a1c0dc85071871023e00785f9068a0fb4567407180a6085a02cc5fb0bee19ec12c402f8bee0e6c7c18f60802717cc2d185f901f6003e2fb800f16e22de45b3806f00a60a44009858b170a09b47c4825908622d9457d825f006600bc03c809d16f500be2018b7a80272d9c148805316f201bc2f985f70b4a2dec2a08425005e3e2412e8afb03a6004a017cb7916f610942f985a50a823d6c5b3800915aa17442e685cf00b202740538afb16c600ec017819700e101661488053062d003e007805880e306f40c28067046203041cf81ed004d00be2f9828f0b45004e04e81ba801f003c0048ae9046a300a007c5f7028e09740128021003a096412f85fd028a066c7c4818f04da090c2e2808f005e003c03585cd0bf217ec2e7858d084216e42af8539074a0f541e985e908ca054c2c9801306320b345e880710431004e2fe818f0626004c0a48f2304c604b4074415398a22c742018a60828f0514047802f0496051c007414b8ad63d820a3c1530b9a17142fc85fb0bee16e42af814705d607c42e685c50abe17e42fd85b90bfa17dc5eb8b6118b60b344c08061130a106c2b483d312ed051e5f68bc104a215145f54145811e00bc0078391035205141218f89072217342e2855f028d05160a582eb04a605120a5cbed17822d2c1668444828b17d42fb898312f615ac0a2408f834a065c01785f9011e08d41f8408f8bf217f429080090bea17cc5788e6b15da2bac56b86090a0e2a12017c00f00d617cc2d285a30a82169c0178bcf1882014c148808f16b2052c2fb829317c9052e16680b10522014c0ec84ec811f30e41c88197034a2e742158c3f048a025432b87310de2023c1e4847b187900be2f985a30bee0a4c12785f30b4a15042d1800f00d60a34017819b02960944175824d16922f445c480510162109405380950cb21ccc33b814d02d60a3e154868e849b066c004824d059a0a3c569424d83b2014c2f985a50a8217f42fa85cd0bf617dc030898312f6087420d83e70d321a541a780470e061cb432f869f012a09341a4825f07a61a3c03382311d6e14e41c54251833601ac5f38b8b17822d2c21280a700a60b34128414b8bfa17ec2fb8421031e052c175806106320b345e88b8906222c0a18cc5f7168a2d6c1888af682972f9c5c58bc1160a2d2c201816f059a21c2017c5c5049e003c1c880090bfa17ec2e781a902960c641318e6b005e13ac01d82eb00c2106c7398484863317cc2d181bf05561a3a0a5c5fd0bf6052c210831905d6018427582cd0b210c662fa8be717822c140178403059a267a127c5f30b4617dc14981a5032e003c1c8806b051a0c64175824f07322f4c0ec834c8733065c2fc84b904c608d41a1434d80a606940cb85f30b4a15042778ba3086a312218cc5f90bfa14842fa85f30bee2f9c5c5802f17d2141c4d58a85062627aa188c16f080621ea127c5f90bfa148400485f50bee39ac5768aeb15ae141c4f540618bea17dc4c1897b07ca25e2007c00f00b30024221400f8b8a3d6c2e685670be617dc02c8bcf188a30b41278f5b188a30b42e285cd0ace17f42fa85f3032e069461f8609001e2a34175814917ca22747c4818e80b33d6c12585c50b9a159c3168f3500d617f42fb83110732066c2d480590486)) (q (ReplayFast.packedGroup 6 0x194e31481cd0685191e26a86468ca314a429b464f843a1b9a285c7070a15191e0af81ba8c870ddc754463b8a56009a31cc4e9097d162e035806f0892162a31bc06507c118d631382ad068d18ce06a87448c6306cc288462f81c211aa186c52b061916362c686170ff118b622481a88c2b057c309c44f037516363e7858d0fca13cc2cb86118922146a2e7c4910a3d16fe07182c88b5f0a7413545a980c21ae22cfc20505851666035806f0981165e26b87ce8b270c14195459191ba19fa2c6c7f50b1a01ac037806d0f9e15cc268871b0fb6093c260458d8aaa17cc302458b89821f6a2aac55509de1fda2aac5550acd15ae03780690a45159e037806d0ae61fd22aac06f00d21c6c12685550afa1fb22aac7c50a4710f4206451d80d601a40d8817689df15dc3f64331848a1a0217dc3f907fa0d44737404f85f60cc402744ed89b6064a275c33100b9133601d80848997113c0d444c98a46180428e428f889e133c27881a881930a3c06444c78a9e15542ec44c58a621762241c4df0c091116279851a88870d6c1ac85d888830c641c3433d867a181221ac44708c910c62f1861b09e606f2215c04901660b04092c12501cd102630e81d887e3137430243ef8af2398a1f6c0e901e202dc16143eb8926111c76743e9809a0e1a1f3c31907150e6e015816f012509de13b8604866b0cd43024399869e0e1a1cbc025071103e607c8f91029d0e560f0821087270d3c1d2434d8bc6074a1a4c34f07150c9e78f80f8863709b4195431986aa0d4c2ec43178c36178c27981d2862b187c2f8431184a2142a186c529004d03f634b8e8101f901e6034807880ab015431d430989061212181c4e51e390bf60048e6a842b0f2c745405f8bee3a6a027c04f00bd016e027805a80bb013c02e414d80d60532029c0530429053e035814e85f701541ca407580d201d2175c055072503f602880fc81f3014407c42a580de0faa03bc06900ed0a8e21e8408853f1cbc388429b8e5e1ac214cc72f0ce10a4e39a86e8851f1cb4332428d8e621b7a136c6d10d9d098e36886bc84c31b44353425f8da21a12129c6d10ce50946386870a849f1c3437e424d8e1a1bb2125c70d0d05091e3938718848b1c9c375421d8e721c4a10dc6c30da5024e04f804f0125086626f8ec0842f177c76541f180923a620ecc5f30c25075e2fb82fc83a717cc30841bd8be618520ddc5f5098d06e62fa84c8836b17d426541a98bea13120a9c5f7060505462fb82fa829717d4266401987c600620a3c00910ad05162ee8ec682670104739412d80122baa090c00915d103ee0048ae481ef002456f40ef80122b4a055c00915a9029e0048ae2814b002457740a18c36181204ac57d0c09024e46b805a80c31c9c35140598b0209ea018c49f1cf90066007819f001e17cc2fb83230bea17342e2801900b22a4c15685a3151e157c018824680b3006402c82988033003c7808b6f001e17cc2fb83230bea17342e28059055a168c00c4059801e069c78083ee8063163c544402f8d861b9200cc55f048e0c242c480fa801f00bc6018019032a003a00cc02f17fe003c030802f011e01bc0a182990bf20d0413183e7003219d411380a1006202845f78b9100a202941938f131dc100c6037819d168a2d34096832701ed00660078143033a00bc14c85f900c20d0413183e700de17dc04980ab0242029c00c803117de01645c886370bee02941938ee1012a25d432d82490e5a2ca433580ee80b3003c2fe85fb1ec61082018c19d168a2d340528132805f003c0ca800f00c200bc0048ae9045a2f3c1198bb903aa3064090819d16b2014416682150d221cc43548bf502860a642fc85f7068a2e74052832712ea0a7c124825f0c6900be220822d046606540ce809300de17cc00c8bc9172a2fc46118bb3050a02940ea81a118423e540dd85410a8a169401840198bf20d140ce8093088201bc0a182990242098c1f383e907ca04b40178b8d17122e1c166821b1f4a1a64381865f0c72025404d8fad015a0062017c121033a024c0178f63028a029419380951dc2195c12f87311dd23cf4343816b028d00be017805902960c9c46f8ee082972c1c5d78bd904ca00cc03c4147836a041c78b8261165105160498bc316562ebc7c981d51dea03ba096c19d168a2d345a380a5064e3b8412f82611dd22d2a07bc67500aa1ebc5aa829b072d03be056810701ed01860048061045208ac5704019806e0062030c00f032a0182055c0ef169d023e0048ae080c30024221800f0286067414c85f9011e08d41a180611f1217f42fd84210289029e096826280c3003c0478235046217e41a1800f051a300c2e685d103da098c0ce809302860a642fe85fb00de0f9c1f483e517b62d3c07780610842106c7b1803b178e076477186990e06197c31c80a7020a019c1b38027015600640a38b23006e2e1a0a3cf67180d029e32f866f012a03dc0568b23014e2cf20a2c263180604b61f28b4f00c203be1668bc680c301844c5409380a2014c5a4408f82860a640ce80090bea17cc56d8ae915ae2b4c029829100de0b340478af1086215ac56e8ee904da3e2412f8ad915a20264019807907ca06844d8860915d9023e0378053001217dc5758349084a025432d872d0d2a023c10e81d303b2097456e408f8be63af2007c009001e023c56a822d16dd) (ReplayFast.packedGroup 6 0xf4059812301d1267e22481ba9337176418c89998a5e009a152c34b08020a924cac1e304ad264e26d88bf8c4a22fa0edc5e50ab903260ed8220807300e4064498f89ba11aa4c6c57d13171364050c5f3014103e625c80f88d2f1a5c24349898c3218124c2c32f0a22260e12886cc9147137c4514981853a0cba473c8e707820f1c71d497d845e14e24bdc5d308d522ce45984b492f3323464883a9191d25de1df8cbc91430ecc4504975875232ea473ce21079a3892471c5770e21237e1248e5491b3163c2a548d78b1e2346187860c918f175c2e5848a91870a2c79043b9876a0eec1dc8e44917f15ec30248bd9b420ed46d148bb91760f2c1e68e3e917738e41e78e3a91671374451c44708d522861d68cb4913b149c29c45658ba6171c24345618aca171c2b0488f89ba196a43dc3af1bd521e643c8d6b02e233ba43cc17302da338a335c44709ba19aa439c5810102108a09bc13708c212d2027c04f18ca31740b78c62809f013c630817118fd013e0b9816d18bd005e4368c9a800b005c002804e90e315dc29b486d876a0f046f348578afe1812425c5df0e3d1fee64f810f18e91fe60838c748fef1fdc08681131a251fde69181091a891fd663d810718dd0c4630783110e7d1fb6187860f0fcb0ca43edc26d0e811f3e26a815f03191f1608681131a2d1eee18e83448db7135430246498bb63a92175c57f041601c633d82c280bb149c2b140078c921b6c1da82eb000e017202ac05500e11ebe2e985d703d91eb626f84648f3300ec033477b86a20fd23b3c45106be17622e0c0b7003a0acc07345bd8b7a17fc2e040f9816205b408380f88dc30d7c1fb46bd8c36124435e81970dc11d8e0e0872e8eb7091c37d47458bb617a239cc5f70c091cd62cd87338bc2074a398c6290c091cbe26d85208e5b113c0d4868d09151c9e777860a8e4b19dc25d471f85c21b9238cc6030e27063c0c68043010d1c4629385368e1b0ad406982c8897713a425d470b8b0e15b2381c581010209f2380c36b06f6009a37ec30f06551be6023808a8deb07f416546f38c4612bc2f646f18742158a377c6230ddb177c2f546eb887616c2374c5dd0bd51b9631185ea8dc7126c2f846e1888e13cc2f184848dbf073c1a346dd9cb2183236cc5770c091b5e27084208dab129423246d38c0609f2009c5e500251b4626b84910cb51b3e301818e8d87128c30b82e50be11b0612386b88d7f01cc67346af8a4e1762356c6af0d5a34940b88cea8d5f1abc6b346bd89e6147a358c5df0946188c2f646af9a3605cc66f46ad82da05bc66a41e983d207ac2ec46a98bb207ac18046a787ee0ff426986128d470b54350c0d9059500fe01f80668d3f081453b469d8932146a34dc4db09221a662238ebe8d2f174c2b143278bbe0c9a275c4eb05d5153e239835b03a6153c1d2469589720a92348c4730ab90c9e24d8690829b0c9c33c814c8d2318842f4468f8272019a150cf2505411a1e182824302a119de37d82470b1215b2337c4e10102064a32bce590c1512c62588e908c671434128873e8b2f0b6c162458d85c239e22b3c0d5058915560fe82c289df037416a82c481e3135c23240eb81e2006c075438f8b1218321b9c5670e3613bc2b3871b0e3a097c0358069071e1d6c0bc80c3049a16343f2859706e61f3a277c24b00d20e3c3ad806b02ee1fe42aa87e5035e13ba2c6c24b00d601a41c7875b02f2030c127858d0ff601bc31c87cf0cea1f6a2aac7f9094e1f3a205c5cb1d710e3e1c787e50ff218842aa8686871f1f3c037806b0b1a1fec20587db0c721bec122855509be0e3c1b9446d88ca174c29b43738cee01bc034846d06c60dcc20787c48aab1fe424a87ce89df128c3a2440b8ff213542fa84ef0c0a188c3d686210fca16343fd840b00d601b42aa879906160bc435a86c706561dec0d986328aab102c348806b00d2057c57c44ef89de1fdc2c687fb00d201b42ff87ed0afe19bc3b3871d048e1fd4130873d0b1209ac2c687fb0ff20a5c14e87ad05c20d04182860c89df13542fa868e881713542fa87f9081613bc3fb440b89aa17d43fc858d0ff601ac037806d0aaa1814311840b0f5a06440af879906160bc435c82470cad155634a85550fc91a563fc87cf094e19d2205c7f90b1a1fec037806d0c421f94205876701021f142b586e7043a195a205c7f90c461eb431087e500d201b414e826b0d421a9437b824d0fda102c3e7469189aa17d42c687fb00d605fc3fa868f0fee16242ce8b828d1f1fe4277c61f09de181233bc6770f9d1a361ab83a48cef1a34300867708691a363fc86878bbe17a43fc46778cee1a1c3e7468b8c3e1812343c37d0fd91a162bb85c28cef0d8c034806f0f8a19dc3e7840f0dde097c061806b00d205e43ad838f81c61dea1c2c385003e0e3a341c5e90b8e14e233bc7bb0cee1f3a33dc5d50a7919de2c687fb00d601bc03486750fb6196c26e84d70f8a1f9421c86390df60914206467589a211242334673889211aa338c30b05e119be2c687fb00de01b42bb86570fed19b610582c88b170b54165440b8b1a1fec035806f00d2162c31c87db09a211ac1b1837706fa1eec3e28439081519ae1be846a8cd3189c15685ba8c9f193c32a466586ee198622384688cbf0814165465d8c4a181232dc44708cd19661be853c8caf1fd432ac5890ae1))) (q (q (ReplayFast.packedGroup 6 0x941c34b4187ca1d6a599ca151d3e14e2594c2070a7d2bd629585291681273e27c86148ca32bd43288b4080fb13842be807d139d28562ea852b15d924765148b4088eb2ce40a841b7836e11d41b88383088e177c50a4475836e0e0c1b884750562038c16481fb168111d60db891d07060dc423a84470bc628565988b40923b137c224815f166606d223ac1b706fa11d450a4663887a10fc48e4475836e0e0c1b8837d088e198c23a89588cc715dc2fb889d0bca07845a04475926e25b44b9894d12d213a459441b7963e06dc15880e3084b081416441b7884a198c2fb84df084a262423a84471d6e11942358959036e0b9c4b88937087a30120dbc5e3166a11cc0db4b018b0e15ba23aceab16022bea212c4df169e1124212815f08ca11ac27280e3160611cc23a849316622bb42ea887112b22d544b88b5912522d6e2b4896896b3168c2ae4b5592e224a421f896d12e61cde2c48736969f2c7c26f844708d6038c5a78a1516a715f45a8cb230a6d2d3e4388b2389be111c23580e116452d360eb8b498332063250ac96d129a24dc1f28a14968f12543994b459672075a5a1c44715112d0659c8b3f804e14260ad8aec8a07140c70b85091b39140e28285031b31141e6cd8e150a0e386a59cc2b70572009a56fc52b03d906de2f1861d063a102456f817b036d2b7e1a2834316722b7c2d0405f80be2cd259ec29d06512ce629385a08cc713e421241b7863a0bfa062c0c50cc606da59ac61d063a06f24c4c57713112cce1be835107ed2cc62fb82b70a561762596c3e50e492cae293855e96530f9456d4b278aee1a2a592c59d1bfd2c8e26f85d30a5629762948a5d08d52c8629383a4959714dc565853e963f137c581c44716052c760d382fe963315f456e4b1784d2018436583289627128c73b4b0f8346075a586c2930d8d2c2e293853a960f17dc01382b713352c0e24a84649587185c5614a2d888e28b2580c35f07f92bfe1be8afb8afa14da57cc5790d15285e2bb8a1695ef16942de4af58a5614da578c495028928b624a8a2c95df14bc2ec4aed84ae0c021dbc3c907860edc7104aeb80960e220b2c16503752ba629581f70a712b9e29581f90a712b962f285d895c7092c7614abd809a012423549db8b2a276c55e4abb8aee2aea570c939128e24ec49f84e915b72af47778ada95bf08a42b14add8bee398a56dc5950c152b662e585d50ab92b5e2748dae95ab059419081bb0b9206f2569c48d0e652b4630f8abb0b86161414b832f0d8e1c542b6463b8a7e14e41c0863a959f0ab41a04acd8fca2342565c5d51d3d2b262518e7c958f177c7634ac5836206b440a4ac38bb6074a50bca1707ed2b062468144957f172c38f470b89aa1c2a357c5e50d5d2af62ca856c9577187c2dc4ab1808a0212553c29704f52a7e1548a8e952b13341404a9388ae059c0dd405f8b96017a50dca1b12dd2a461ab83f686370c6c3a04a8f840209ea546c19f02a12a2e15585c2951317cc2f185d8909b06c40d6884c950b0a9c11c823b05be019a52ec0d1004d20c641888808c5f13741bf862e9143185c4504a4b86fe108a524c02104b9260e4c1832e8a171acc2854a478046007c0764a458c42181251ac451004d28c61548280942b25c450a8958945b177c240475b8ae61d6c2604a1786be285a514c1eb03ba14e2513c247060a276250dc30f11f1285e1a88536942b25343928972940f1d9c1fe49fd928227f44a34a0386ea271a500c4530166122a4e1c2a7138527f649c89430e4a24ea4fdc5df093e12024face53047127ce2ee855c93df242c18788ee93db16242ca8a4693d7009c15c821588a617620eac1d50429279654c84e91521278672c89bc93bf189429045758b2a15d21dcc3b91495277632a858913b7091c4ecc73d0c1927561c0820d0a79274e2c7860c939f0e0421149cb8d6a39524e3c2010a7d270e1008280906306bc41848038366200a450c5db037921ce29f893c8a9f3ddc30640a388f2153a003c0a3000d1b561dd88a0829b02c40a643038af2170a079c0f306051a4626b86d4884b134434842a5884a0a92379c4e110e50b8e17186f2937b0c3c307461589aa18523bec2d30cbd1dde035806f16f201b45558b6a8e8b17d42fb816900460ff40cf800e8e6b0ac40a847338c2e1d12371c6210dc51ac630c8734882b0b8c3584273882a09cc39980868ee30fe41fb844906a211aa3b7c2350b791cce00e82568e17057c0dd85d706011a762498434866315ac198851c8d23057c4cf45718d2217a2135c9c700de01a4135876f137a1dfc21d840d0dce087403685730ef909ae3bc826b137a1dfc30185ff0afa1df43b885710e3609342b5877709e21a722b8c9bd0efe17fc037806d0ae21c2c32a858506e61e0c27c873284d726f43bf826b00de01a4036877513861dc44e786fb048a10342d682471395273e2cc8774939739843be49c78ee2270e2be877893830b8432449bd8aee1de2135c06f00da1df42b9871d04c201a4036826b0ec215fc3bc49bb8bba1c7a4dac4a1091110262f18408911f02cc00d80230716223c1c449b18baa158a02ac2b103ad00160028054935f13e430949ad89ae119a4d5c569154126961da88e691770ee45248587149d0ee62c78589148907560ea8cbe842b07546658215199d07561dc88ba80a7075414880529343) (ReplayFast.packedGroup 6 0x23a25dfca0b060e27325dec30b06550fce1f9841a9777135422b815d07ee06d25dcc15903752ede068815b16992e2e5c58d36973b39945d38bb697132e245ce4bb7819e0b125dac34f174d2ece0d2813a97632adc1248a0a975f0ecc1e68c9a975b14e42ea82c2975714e42ea85290a560b245d4c0cf004d2e9e15982b5004d2e7e1b88b9e974711f423885d896d7113c5b54b9f81c628125cec9d70626265a151c847054629c25ccc30b0c1e3ddc1784a058e1a0b24159802693ff28142ca89fe972f038c1654a298aee28a412e4b9589be395c01380d108cd197626d865c9723020436b4b8d81aa0b2a5c3c8d1170e18325c5cb8b1ab520be183882e971704246554b89861e2e1e1858986970b136c5224b83816e02e42ec4b81833606325b6c60103192dae26a81a891ff115c0dd48ed91da0c4c47f4935926a10e44934b5589b61cc2599c45507ed2c7617086e28abf17942af4b19869e2c3624381a509012bd611f803f047118d6169863495c325741614ad188a21d9c1b04acf89e61ac2566c61b08892afe0ab8b1c94f31f6c3064961861e0c6c46845098642055c0eb41dd89be119a03ec07d0a12077454b464d89160e8425a450980fa07744b181dd00fa0ac432680e305923a7c0af8a8702860b142848aa912c20b4c5114961936e1ace27489bd097b1cec35984bc8a130ac432680e30592142426f89608d0f1a1c1944a7587461572537c5e50bb22666296899894db14bc5b54a6b82be075a52bc36d08d525862fb89609423189c56749658926196a4b0c20303ea257472b846b0bc60c624aec1f50406009a498c57908451c86228852d15c919360ee807d14ed165e30c859b0b710a36146864c83bb077403e8a6f0b2e254236ec6dd0e412116187858915991fb601889208e6b0a743f24509804214220eec84b03b918ce24a865a8c2b18cc30744bb89c22be20eec1dd00fa185439a8a6b09762594498895f09d20f945968adb12ba24f45788960897728445358ebb0432295c53c87ed14e629d442283e5159606cc25d8a3b0d6610e43838e7494d7252410c8a6a9423244c10c8a10934f177c24a85e8915b038c162473580fa17dc2708af90e6a258410c8a748e6b22b403e84e1127a125432d81570e6922b603e81dd0c2a08645088a6b0fdb233453c829d09d21fb44d3472b915a1caa50ac49f0bdd27f625185df139d1cd62ef84e1088e2c0c07087350d51273e17285ee915b09b44c046c3853a1fb230ac4fb0c291aa62fb86a915d9077603e86c303ba24f430b82e1042d1cd61b68b388d871b0c49689cf0c2e2b742bc807d0e6a25844898923115a205c21f829d091e06cc4c2425384a61c3a39ac7350b2f0ac407185968e6b01f448e893c85af007401080ec83bb0c7415882d70e6a27f40ee82c2939f01f448e895f123a24b403e8923127a28544e78948942b24c425b83e507f2285475b8816942b123c24a8c3a925b185c018491d85b619220c0c18d031e010c076407d80fa057c58e861480fb01f40c08b190c2e24745b642a3891e28f20dbc63d0d950606151818116da06dc0ab8abe836f06040db893b030206dc4a0818116da01f415187330aee06dc49c890d125a0f94251881303662b420c0c5f700fa0a8c4c482b116aa060421249fd863a095c39a42a3836e0a8c49d894107f224e4496894307ca10f461b45718a4e15c2151c2a3056206dc50a8a7085470a8c0db89fd14d90a8e15181b713fa29f2151c2b11da20ac40db82a3142a233a151cae1056206dc15189fd1426211c52c829d01aa0f941648e9f02861d6c1218735060a0ca436386b31cb50a8e57082b1158206dc50a8a1314b20a740d983e515ea081429d8363065e2c341514ae1856206dc50a8a7e90e31144544465185b2159a03ec07d0ca206dc53e465193fa06dc4a0407d80fa06dc53681b713fa24e203ec07d0ca206dc5384651836e27f449d43ff85aa159a03ec07d07fe0dd432843ff836e0ffc54081b713fa251a1ffc07d036e0ffc5b68a5907ca1c944388a7e87ff01f40db89fd07fe2b2e30f803093fb0ac450a487185622b0457a8577159621c44fe8538942b0b6c2cf49fd82b63e0232bc2050a7501f603e8b6d0cae2476158857d1666056c5608af50a6e14e41b78e648caf01f40db8a71036e01f45b682b1158228540ad8a8114da29f415885f714b213a41f28adb14f6149c2f285d908a22b821ffc92d127225041f289fc80fb06dc1ff807d0ca20dbc48e893b10960ffc03e84e10bee2c9c328836f123a06dc4548941123e250c4a38939121a10fc2c4829d09d2195c2da491d8afa2474285c2b10e6a067c18043ff836e0ffc5c0892c87ff06dc1ff850b17030ac40db815714292b861c38e650a752b0606f820f05911ca616d85ea8a1724ec49c8941123e251c1f2843913fa2b84560850a84a309443944b7f96ba2df6023819096f70b942f54b798b122342328c07d0afa19425bac29d0b652dce1bd853a957f15dc55f8b3296e3163c2d946578cae1c825b7c2430add2db60db894483b7149c0ed4acb8aee2ccc56582b705721c025b5c21f0ac52d9e2ff853e83b70e840ed4b658aee22725b1c5770a7d1bc629386f082830b7c0a04b6183660cba5afc5e31669142e274850b0975285650a8e9f15da007401283870a752d76043819096ab15dc5994b4f803a)) (q (ReplayFast.packedGroup 6 0x17243214cd58492314264fc20901ca0b225c8c0271cae0db46224a258b0201f2414c5f70905209e2c08b9085170a2c413830f062620a24fcc6010325104e2098f3e93a30ac416443f787fa0fdc26981ba9373075c12e455b8aa6156c2ec48218aa22082029c2cd00a526460f4825c85070a0c245497f888e327a460cbd514ed22e62bd82a919a922c64dc8a25060e27e241ac83513220c4c4e84835861e0c2c4bf482f88f211bc2ec4295852a22c445c83071181209e145882f10690326064824085170a2c4134c899b2632240888d44977f2e245df4bb989aa2ee26ddc61918c52a36270841a90472a3418041c5838a1322145c28b104536be30f89a6930706b44b0450d8366260c2864975876a25d26d1c3bf1c7136860d881749b3b111c5724bad8aee08145d64d6d844208ea6b5c4e1031d35a621e85109aa7092469bc29d0f35348e1028b648143136c05049c38afe270a620cc411379347e1bb869c896712cc4e74d1b8b02398a68bc61f0dd910460398410987b36340868d4e91cf0eec473487990f230f24d8c5cb1361344e230838a9a23113c0a54d018bbe17ba31dc57d0c7533be0128023057533b60fe8b8c99d715ec3454ce189be1a4a4bdc4dd06fa25ec2754aef8be617845774cdd810a09fa66bc52b03f213aa66ac1fd04f529e61858a7917790c0e15483028a3f073428f4cbf844208da64fc48b090a124c1d24c9b85a6284202fc19b032a017a4e5c9cb0d8d2a9e1838e550652090c5534c8d9706009a0d4c1a1035131fe12a8300872f00741cb4c7b8086022a63ac57f04162272639c57f050131a61008c678afe14e200ac617002a2b0a632c4dd06fa1192631c5e309fe06f2032c2390476019417348ff834223fa23ac025003a11d2630c5f509a21812062c0ad0189304e26f8c12807700ec0434c5d80160d440074c5b888e196c232804b0249315e36884d709223156025846498a30c4c1764c4d8b1215ba5fec57f17f931262be853e988b137c23549d98bca29b42b180268adb2764123856c8f373954183879a98831f6c37e4c3f8c42129c2f4417382e636f42a18dc082e7151c2a28e3682e305cc0b8816d19d905ce67081731ad130f666b8d2902de347a61dc17302e235b261cc2c1068d1fee3fd8119021a354a61bc02101cd30d65c180e6986702c40a74c319a820ed469d412581660492605c62909ae30c2510c01b14412f6e6058bdb18cd30c62488524985f01b40358cdc9443008c1c44507804a008c15d83188a07140c2834895832e0632429c03d01d920264048a21106a06bc4424809901222540d68852901306cc0d88808985b13444d74c2b81ba0b2a50ac5df142930a616d82050586172c2ea85eb0bfe14e2610c2d91841309e5d3802701960b122b1c52d0746158a611c0dd095a11a2610c577040a2ba47348539058e0d5402580cb004d307e0ce848a9837174c37081b4983317d426a868a982b175c2e584849827395c2324beb855a2faa608c453090d27d64dd82e113e902ee5a280bb004d06260c48604815f02bc0a74c0b82260434688499f89a2267a573c3af1c5d275616f813e938f04240838c92859f0c1c167498986ee1c4217dc3f90af20bea3fcc57716511a4e2f989888cb316044ea45718afe271a275c57d0cb1107e26787f882bb13540ae441d8afe2b9a00ac5dd0ae1001e20f86030839000e0868007076a3a043498015000613aa601c2a903fa0902600c04b1d4203a25fec20111392fee01e80668b2f15dc2cb4bf98a6e2ba43804bf780960e1a5fac4a913591af626b86bc97df16942dc4a5d89d2183a32ec0470096062a002c577000a39a41028bad0a72174c2e685d50b8e14a432e82c9026e2c845864005800a285c270857715d225141be8a5c976f1a3420d4a298b92172c0604a178aee0e0459440058aee2ba4002820105522a7c29f8539050217342ea85c70a52011c2208bb714511a3e29483710a6d16de347819288b314fc29c8529070d00162bb8005128a238c1b885b715d22e540028a1711c6251423084590aee0dc42db8ae90a4e137c5ae819f001e009c05f8ae497b7044c0838c72800b001457b45b78aee0e0c59440058aee001444e8231045e023c11189450a4e137c30285b70abd00165f781f7040e251426f8577000a297629b85d314b900165f7822f044608c40fb820717b609644a28371000a12345ca4005810e137c5f980d108c20e945e6800497e7021c5f64bef855a25142bb853f0a720e0c295822117de0b9c5f8c06704792fbe75b89448c8b3c0c32248218aae1762216c1cd09d90a2e1858820800b38046f88dcb1a02327c6fb8dbb085a0eec2a38097051600125f6cf7b03212fae31385c297b715dc5ed807c976f2ce45db4b9f87062e7a5f3c199033e063a5dbc4df176e009a5f2c04b01d92efe5df8a3697c711e42214be1804e056c5a24bdf88a20d825cec20f17391fe627886128fef1fdc64487f918d103de7a680f697b717dc32e4bd986fa108a5ebc371089611aa10ac5e504292f562bb853891ff069c0eb48b1861e0c2c45848fd860e23f20aec15d11fd2f4e15882c497a31bdc31c4bcf831e064c5e480b5033e012c0078bcd86a2009a5e5c3fb0a520d4429e4bc9804a067c005c00b001d2f1e1ae83f497870c3c4d44bc1834a04f20aac155031a065c0604bb19762) (ReplayFast.packedGroup 6 0x186c26c84449c5338cc71484b91b013b9604586f9008611aa771c2d91cfd3b8615c82b101cd3b7e24b86749cc3032c5704209841211520dbc981036e2dd2396c5e30c260674396470b89f22282128c2511cc1191e27c84848c7f18fc28844558e16191c12a84549dbb0db47664ecf930a061407380eb01723b3a5d4c0df175133e61058280985b15e41f84bf58bae30b25bec6291e852a9e55382c896cf038c2df85d708cd2cc61d78da6935b175c4d64ae781c63112339c4d10ce5074e2d081d2954f175c2354a6b8afe120a4d2c57f154d25d61588a6a8d7f038c62285e98bae0b1211bc205046d146e26b851a8b6315dc734458b8b0e16c2277c04b16f9035e24b80d689570c7c59a445792ea332c5738e3a85c7221470f40d781ba162c27785d708d2013423384dd05aa3ad406b82b50cea2fd42f485cb05c612ac22b802706e20b5437a86f9056a05a454b8a611486225c54388d50872052435f45e989de175c06e8b310bd125d64d2897519812cc606e858b009a13bc15a84ab004e13bc2e582e305aa3ad41b889f68bd3125c2344457953e309c1b4845689570acc277446d86ee12ac2f485ff0c0211b24f5cb670bd2171c29d46438b8e1724255864288bb17dc59889ea838b2e0c22e833881533c3413c409d893a071204dc09b19fe02a467c409b813602746ea438787160e1c71fc57d1139368e1d68da29b2f38c471f83a91c893396034806f19c915b62c4856c9aaf395c2354c23952e2aa45528aa30e4a2a1a22bce571845115622b8455004d21fe2e98d968c8b133c31084f10a3502be292819b0a35016e057864500b521be73d855e89cf139c437887e991b00f4646416382c613ec3094aad833a062a02dc02d013e044c02d4885955a355a3ddc61d0f75106e26c841a8d1315fc442841d0e0110862eb844b089a25742df431b8636274a20dc4210d12106a76cc1491d4534b60a48d2c9dab12546324eb19d6218e2751c3070d5634b2571c1e904f105d657181749a2b06646314c6b85521a125e3cc6b02223452484c4cd04f1221644285368acb0e942b24885861a083429f48779d2e2f1c24344e790de139a0ffc1f303fe009a437c877110a0c4c43740f1888e03c2475c30f061623aa47ec8fd1211365e06089989a9717542af4d2d860e0bba43bc30b060e21da5dec1b1177933b669689c71a9529e62ca8a7898af113c27c89af0bc6314e0ce8484985f28842354c2d8b96121a590c20116c522c623b819d0c2520d641a88b09627113c27c8c2d0bc618b40ce8a91091506d62e585d10bae26420d4c1a903692b56189860e958f033406d802692eb0ecc4ba4a9f895a3b6228fc6290a3d280e2c08a0294eb0b945894a578bca29d250dc4dd14ad158e16c8cec82db17942b140af82da02ba332c4930cc918b6268862c930b0614739496f80d230ba4b6c44718ad0fce26983f292d714a459044fd89fa2b524b3c57f153d0d661a7835908d50326064823e8673012476242a18672181203ac09b054201d200bc0171bdd257e07080d11331255606e8df08b5b16b44b6493383622612388c4950e4d16b64af8ac70c2e25bc30f896b0b5a1c444b3859d0b1e286c6294711958e17fc3888941158e187c2d6837d092a365c4aa893312d610f46234add8af6120a48ac91500f92b4e1be8570958f177c50d85e88b5b123456385ac922b160456e45ad92d6177c2468ad30bde3b542d68914966b187459a4a1b892a250247cc627055a1a1240dc4e9062116b647c896f1b2e255450d85ad103606cc19586c90d8a257c14d8e590c1a235c2c289670a4e3a8c109855e8b5b0b944b6405d8bba2274112805c865f16b41974edb8362310276cc0db06f211a2564c61f15913b56425896c9d97149c5ac4ec383ce08ea760c62909b6149275fc52709d53af61d085e5088e120228fc4db0a3d3aee2ee85e89b2f0c9c4b64aaf83ee39aa547c57f054e2a3a556caad155e165455a4aad8b12163c5564d5795662ae42c38ab6987b30f464b4ca39b2e355c0868ca29d7317942434ea58b2a15325dcc4fb17711b7636e85b09a27118474644498096344a147c449092213c414783510612065c2644ea199de110a076c04b08c23a840764e9b82be2bb274cc4a30bdd3a460a481ad060e05d42c882ee966b3a440de4727888e196c232804b16320e2218ec31d1d222cd2213c5890e4d000e213800281270434049437586ea3122748c61d03360d0a0d4c1a902d13a360258a4707153a2e00e802101d12d3e0108025169e18ec1c5469581be033c4cc43e780960f9a217c42f0d293a160c78043031928d605c8a3485db15bc36082ec9d07187c10b4e81861a082c6de4e7584162812739c0430109379e105867b8c06379c33d82c8901320240e88d928c832e9c00585d8865b0c1c72a8641065926ae52189ab154939be012825a9cdb0b645c64e6b861a14ea730c43d0b6138e62bc86251cb9082606f8208946315ec0ff8a3097f3037c4e84b2997f22ba4186870116512a2e313857b151538de5d382c89c3714ec4c7c5d505910dfe1bf898e96e7149c5b94a758a5a29d2104c20913a137de011801f01cd32266a88d330212327233bc3e50cee12fa3fdc7fb191131962238c649be3125c32d4de786e20e0c2318a049b970ad4067866c9b83161c2b485b09b7b15fc29e4d458b8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b8a553cbd7154e0e0c5024869984208142ea8bd48cdb379c10588690cda2f5c1c18ba6856f0adc12a88229f730dbc5d34fb795f6399431d4fb5979e0b1245fc5f5099e22fa7d9c57d06de0fca7d8c5271b391d7e3f4851d0ebd3e561d18f73896a2c327b1c6bf06e2220279dc371174d106e4bd84eb01c2034418641638aee2ba426c8a1708362bec013816307f93cbe7578a88937308145ea85290aee2ba47348f2913722fdc4e84efd9e5a03a2701c59d1c050fbe30c85f307dd3a062498e758b963d941ce8ba69b9715fc29c85d515812eae102837493733dcc59441539372054a573c57715832b045d546899b961a22562c42115cd200e562880299cb17cc30c8adc993f0df46244a1d89d63cec4bd48698e1a3a046de85d5193d21362bf868f083a14fc1c18e74906321a4426883114392f3e2eb8f9490570ac44154bbb8a4e3cba322c5f71df9027e24d86448007027c0014b6789be2d9a04ec4f501392e760118bba969f17f45e74afb8a522bea50dc06b19c9061e2258a1a826304c40c3845f01d51c462ef8710912300745a74881973a3d8a434c881100a06cc4484803900621a24d7c04b07d90c2624e843109e6068c60a41cf89a6113c27c81cf09960c244d7464d8c9a39ea7d7c07f0096108a7d6c1ad0df93eae12e827e9f5309747194f9f8bae0af47cf4f2180960e322f0c5e10be63c82350c2030d4128461698a11033218d27d3c4470da225b40698a6e869b18642cd834c9e4326647904fa58a5a21c27d1c20300960b2a7d0c5d71f3f286c7ca4f9d9ec20db435f4f9b9e3225741654f9987463d9a7cbc3a31ec93e561598f1906fe2e9a0e7c5e10742113c0e74bb3976639fa7c9c2d9174e3e4a226c2d30bae1134572c44b15c1102618f840883db087c0f646f189be347a103c275040a227416485fb040e149c378821f15c93e4e613802115c13af62f184aa9cc3081413a82d905852f7e2968bde84eb175415982b50e02195a043c275010d307e1bb8f4696e7124c75e482b85b239845e9420f841e2dca351c2030d4507b612a81ec8f5f1ebc72b46378c5220aa103c20716e512b62568636839f13e460f86128283073c0a04f91863e10c27c7c1af0a213e362d083169f130ddc2b845c98b92174c5ac47af84aa1eba6a7cd4f0222325a7c3c4930cc13e161bb8b62850b0da434e4079850a01e27c1c3a113b1378e34a8ae48183174c2ea85c7018237760d28d31834606f21a6c4ff0699016e6bb8ddd192e378c6c68d310972016a518c07b14612a56154857b1172394c0fe8a9482c30ae4229810302c203027c0c4ff09090f4624283d109153dfe279849908623df60cc84c886430c846dd4f79958208145d54f7585a63dc27b9c2b9040a2bb405a89d09ee3038c35f82c51edf0de41b48ba69edb17941d084931ed7111c5864f619ec6080c0fa8f609ed313945b54f6788a22c327b2c5d716193d8e16182cb01be2e9a7b0cba9174e0b127aec1a7034612227aac2ad0c4e3d545084f5b8492362a7acc2b11cfe3d640cf8e9e9eb30ac473f8e9d02a13bc61598ef08d2f17941d086968de317943784f578af622e40fe82a91ca60a0411d823905b21e625a9c37d16a53d4e07f8f2e95632ac413d4f518d2600127a7c58107e139b61c18371140a2e9c78c821f04b207b257fc52715fd2e7e1028b9f1e8d25de1028e6c91cf0dc41598f188dab239c36a897719612ebe5d78c9d077637ba71fcac71be119461028e3e83970b6432880d50ba2072a7a6c95d13a13d2e1d18ba6952b2a5411d4afb86de2bea7a4cb8301d118ee2be863a899713e4265469186ee1a427a3c2051e811a4625286911d4e112c2268f4496fb0a9c5be47318afe1cc27a2c20703ee009a7a1c89d15d2081c0134cf98afe33e2753c53b0a7e174c7534f418a76386c79dc5290a563c6273acf191ce93c6e799868f0a6e174c2e685c71e353ce60d384849e6f0c3429b4f358166039c0248f3295632ac413e4f338a7e14e4798c383061918ee29f836f0c753cbe29485649e5b3abc5c14f2b855215ec2e14f298bee38e22dcc5a50b713c9e1b48b949e4b111c2454bb9889e2ee2791cbe510a60f82790ce570bb13c660728f189e3f35440868c9c8b7318942bc85b898ab31542334f1d8c0618042dd4f1b867211aa78cc0d3004d2b9651a8ae49e2f11445374bb384063a7c5e989df816a03a24bac07b0711031608380c4841325d40d382089327139430840f1892203c2308c4d70c21084e10985850abd13b626f86988397136c0e584ed132638e401d8bb313bd3c4e26a8612861312d40ce848906120e8c3464d6b810235aa788c6291ed13c3e16986f48dbf18a436f4f0b85a6158c37a81fd054e037c03382409d8307347604cab9ab632ac0868d9a9e1307a412d4f0583623c0e0398afc9e0315e47804ee7860e3b9a780c6190b853bfe30c89a69dfb2b7403e4de99df62dfa0ecc5a103b133ee2238a6e8e5b06b44c04405892a290a196c29d0659100e27c872c880310146f48403080233ea6f4cde9080e33f2202ccff1bea10146f54a0787fa33bc5034efb833e318a77cc19f06893bde5218b4714753bd628383888f5f087c3d74ef38346122a44ac19d11292d260cf8b489de33a2c1644acd89362b32776c2b105b21552775ca9102953b9e12482ec9c671604040827e888b) (ReplayFast.packedGroup 6 0x17947ca40f7813a0b4c07b82c501be038c1ff86ef096a290c68583c283931d9c003858281ef0274169823f0392035407b423f8b96175c04e82d3047e1bbc7b98a431a3a346211fc5cb013a0b4c26f80e30d7e2f3c68e8b7f033a088e0d08f2482830e4c0ea40f7820204ea04ec2d3013a1744161820501ed03e60cb828281ef0b4c04e85d10586006404e82d307ce1b8c07b85f51d2a17342e285f30b4602942ae89aa813b0b4c7aa83e70c520b4c04e81c7068d027604e83e701f212740a040f985a60f9c162823f056a25741a18337033e0814111816d116a18a419286e314861b4407c838509b2148207cc9ab0786115c239847b0d1a1fdc07c839b100a2ebc1e08c3b1a81027611f804907ce08142118337181612ac1c58023013a03a2255c2d307ce08fc10286e31ce108fe1f382d309560b0c2e585d7059618a41a38de7032e08fc14144ab87ce108c19b84ab093a04044ea44ab85a60f9c211833718160b2c16185d50b9618a468484ab0a7a180c290c4f50a4112ae1f382d3089b1b8c53b442385a60f9c1a1c629038e0d0a1f3c2d3011e0f9a090c5fd0bea17ec0078c5d084503de15680f719350066007812101ee088c00c43e785a61bbc2268d2909560b4c1d183e705960b1415a895c847f090402482bf03ea349c2a9823e889b12ac36a82d3089a0b2c16288b5056a3474003835712b9113636a844d09560f9c34682a71dae3eec10282030692001a1f3c4ab0bca113436a82d30ca2290c35182c307ce07d41018fbd07851a8e36a8651148612ac1d1844d05a634745d386a319d912ae2558fbb040a0b4c45d44ab9422113416984ab03ea080c75e8da505893af62f282bf146a29bc0658f7289570b4c2554da59d7a22ce2d18ad8889b369436a844701ae0b4c2268e0308f222cc06989d91f760ce415f844293b30e8c4ec4da58daa0b4c2268e031f3e08146d24f9f85a611347018a1d1b491b5616986ef0daa3e7c34f8fba9f7b12d4417835b184d3e7e7cf82d31f7a07d410189e7069e08147384fbd8daa3eee1698e78966b2cd42454c7d88ae31f40ea4f9f85a61b5473c8205117539e6161823d0566088236ac2d30daa0e8c4ec8e79040a07d410183851486309c6764e7985a60b2c1618bf7174e2c2c06c8ced148527665388d9d056a0acc7cd46d594220b4c36a89d9040a12ae2f282c315b212ac2d149d9870a369236ac6d505a629c46ce82b505663e6c00f8e790446276273cc2d314e236742f28f65059611845858e788dab1b54694c2d301911b5636a82d31a520b2c162877d04060e145218ba71b030e8c00b4d299b02012415f820503ea28d453780cb096a0a8c6944d8185a6090259ac12709011b5650882d31b020b2c0fa86d50596080c1628ba70746172c52b8b35034e068c7924b35966a168a6c0cd8105a60afc1204d8181a6039416982c319f607d436a4d1d9f462ed2685cd0b071534665628ced896a0f0a662ce95161904de09b84b51f3e0b2263ec46118012bce29c889d1f7129061a78e8890f312e466248419b5a0ed46d443c599da044c0868d1881f3334463880f919250f0e1e28a41079e0f0c1e48cb482e305c442083af078238320b8ce07194a0ed4702404f90f2013c1d7817115e631f40b78d1c9a530e146c04d27842a3c5c0134c7d9a4e0ebc69440f9990a331407c8c7c878b29047dd83c5077a332a7ddccbb079638ba7dcc5d30b8e14a47dac3a516192f8e5f18456954f19ec5534ee388ca180c29e4d81948228f2667c03f1b0132de0d3876299470ee46514bcf81c62f3a34cc83b0d320e12653c53b1c3614ac2948ba8948332dc52083bf0782333a520ccc7078e39124e3ca51147210f4520483b89be13841c24839938e31f241bc83b106e10f441c484f9c3603947354841994e0ea4654483f9082213c21d883e9cf3005c52148bb90da290a1dcc8bb0771279e5d389e6908310e421f88409ce319b452145e98bd211a2718ce5114fd37b60ea8a429b4b115c5214d819d0e0b2a65bce311c560f3465b4d0980963d2216ac2d50c4e08c40e18346873736946c08d09073632ea6f3c2c3056632fa205c2d51cf21b9409a840a8847108c1fc4d0b869e0752683c023003e03a264cc2b113a22bb402589de80e315f41b7807093db22142ce8e4c917722ec4f646d5844208fa22bc6d508ad2ebe5d783c1079a34225d7cd0b078e341a1a0c34703320d02336c66d175e0f341df8c98975f32841e08dec90f700fc03380e5059521b65d78de6802f005c436887b1939380e2308bcf86da3ed2226c4dd089a3b34233836d01a62b865e78ae087e315f41f84de7994237f41da8df2974317541b04a718baa14b429789e79e320b12466c9e704922332423c88b108e29c40d78ba094a7217c54e81af114927b64f68a5294cf092446749898872299a436c86d07523262107c2c3058a012473841fb86ee083c4c48b0b0c060b040fd4a4f910a380a224c04b0892008c074466d9bfa32741e38dea85d70bac230866c84170bac10589af935e0b2a129c253023d0ee61dc8a4e8e5317743944d57932238ca4bdc97b09d6033406d830c9843192c10582eb058603647dc41fb83f6355a323c44f0bc6191a32cc97b06fa335c1068d568c97082c2c082c90cb21754325465984160b2471b85d50cb1255626e8954851f0a3c0784bd7840a)) (q (ReplayFast.packedGroup 6 0x80c37181970106145428b85d7032a06ec28c85d10c0a172c5218283176a0c8c07c8bbf000d03e6095858305f61262064c295009e048400c80c9040a399c16183ed135e172c00f8b0b074a03e2064c019009e0654090841f1e2a02741918a4301922efc2248007800e3a540b840c98032013c0ca8121083e3c541c283f90931013e00c86e3050a0b1416582030baa172c2e882050242006404e8a4305d611ec02783851c720abc5ac80c885d71fdc42a404f833a11ec041804e850b0a1414ac6e300310a16090809d06460a1410283ed135e1fe4585859d05172efc4428de4850b048453b41c98802072444441218032016c0908241935a0b12090c05b0032135c06980e504821194090828507120d3c3718c7d14850a16473859e8483175c572412186da2b8202dc491003300640fe805b066e082c4d7812080b700642aa81fd05661bd40728f1900b60acc1f381698b963e5a02dc0190dea15541598f1901ca0cdc1758461092a155415981fd148636041f340198032016c1588bb280b700640b4805b058a172c04e85ef0481016e19b809d00b60c54120c2a3064637845c4880880b7027419181d100b61fec1458241014e30a473b8285040603a475785df17050a1616183ed0bae172c00f8fb484830a8c60e4169803205a416582c5066e080c5d3809d0aa6168c1578a57019105a619b80190aa6016c04e84b518520c8c0e881690516083e0e88831172505a61918835187904863368a3a80b7027410782bf055e090200ccf590032016c16582c50bd2080c2eb85cb16322e9a02dc0e50106039406980c3013a048400c831503a205a40fa820512ba395c76e885500b60cdc3fd41698242006419b816880b70c8c0e8819d034a3a0c4cf82850a0627c402d885082d30394061809d0646074416185d70b962e9c2ae8ec91dba215414287fb033a06944cf850313e2016e54189b3143e3a444494019824205a40fa82050406279c00c82c5030e172c0458ec910aa0274101820503ea0cdc0e887f70046067423b847b00b500660b481f50406279c19b8461057e0814202801706ae0d6c00c882e82d3048416582c301ca2e9c19b81688393278c4d18a5b1d22283a0b4c2c30b963b24165846116c6175422f845b013a3b5c19181d112620a143298c3d10a904867ac8337052a07d410189e71cae05a409082c508d2172c58c41218406027419182bf004602741578ed702423c5c0644169852a07d410189e70046395c102809d03a2072419f81870fee022c0b484d10ce62f340d4433f813a0a5410281f50406072419f85e507350cfe14a82bf013a08140fa82030392395c19f839b892a074442a89ab07350cfe538833e8393279c191849509ce11f476b862b086e0afc22f81210392181214ac09d05861c342eb85cb05663e6c14a8337093915762ea85d711ce3b8a24ecb0d0746127214ac3370ab90a160e8829517120a122aec2cb08c20b0c159870d1f36213c2ae4653916211ec31ac3f906c1157620282cb05860acc07283e708c236022a9cd17096914ee0ce8b0e82d30a2c19181d102d21ab440244e793ce061c04582c50046395c0ce81a510f6016c5da847b08d1016e19181d1145a290c0278bcd106a016a027c323009e139c0b8449d855e32fa1f3c22117e1035e554858915450276043809d1cc2035c24e83e689572f5c53b449d813a1284043449988022962211c629039a136c29042d3893239d211bc5cb0bae0d0a04ec2d3010e02741028203046e0b1473a85cb0dca10562498a7688170e741ec43ff849216541764343834622621a0c5a314ad0a164528a531e0629a211bc09d03ea08dc10282d3068218043118a7705a6021c06982851f3508de04e82050686021c1698a15046d0e6e6508d95021a35521a1c09d06860b4c10281f50406279c1cd83e78b1a29da1cdc09d06860b4c10281f50406279c0438347893e29da1a1c09d0462080c043802301d20da41a1839d07b90d0e043809d0406008c24980e8867f023c2ec409d810e0b4c16185cb0dca09d404e82379eea29da04ec2d3010e08dc031809c846f0b4c16185cb0dca0b4c73c82c3010e09d47b68a76813b0b0c16580871cea124c1f64087846e027404382d3066e035c36f849d04623b0416582c3134213d460a4337807e019c01e82ca846f17442fc808705a63a4c16282311d0e30e204ec2d3013904ee2bb853c813b04ec04e8087046e035c20582d592ee29da11bcf61003e019c043413b8c6a021c7438ccf05aa0b2a04ec09d010e3b44102877d1cce172c2ea8bfb026a048c2438d1d0a75027604e808703fa15541538f0f0b9617541598e87191a0d1c19f85ff04720a041108799074604d47ae409d813a1bbc09d80d714ed085e1d48e34827700fc04340f78886121a04ec08705960b0c01e85cb0baa02743118415042e3d2204ec2c3010e0b2c01e8ba70566172c2eb8e87013a08e419f822103460e8c44c409d94860b0c04382cb007a2e9c2e585d71e7a08ac033816d01ae04d409189ab090e347434680071c6237f2043c09d010e0b4c3298629196d021e0438f0b0139021e07b8c29013a06fc04e82d301ee22047338087067e0d1c3008b49004a3d8c06a823f044208da043c09d05a603dc440801f0046399c7db833701aa2e3409d808715590cde04e82d31ec608fc1028e78847f) (ReplayFast.packedGroup 6 0x4a64fb824911a900ee5df8284803304a44f1400780321b8c01d8205000e072e34d8a768077001c00c84db0076189416185d10db238e416580df03962ee41fc82d30586175c15985d5172e0e14074824107463d820dace011b2a043c6aa403b807605c615885551eb100ee00c86e30076167404e808b86460a2a027c8590b1e217a01dc00706823d8200cc0190562001c2aa807c8033001c7b08019009e006401d808b06d616c2045c007013a0c8c01d802504b6022c7b883488253283c4d188cb11be2992045c03b013a28545df403b803200ec027c555036a22e201dc09d000e006409480051486022c5df801f064605c41a7835314ae29dc41d80e308ce380c01d804f1c3e384c1dd8cae807700ec2db41299d9204a42e588ac82e31afc2d88a7702530c5476481290aa5013e5548aa10b2a2a8a011c9ff14150066012809d0646001c00c80231cde2bec0278bcf02e1013e00c8007009e02741918afb004a008c35f8e6f0691013e00c8afb009d08fe53e8a6713d1008e0fe8fa8803300641ce80228253172c2b34023804600641ad834f0cae001c35f809d004a013c09481fd0ac603a2094c32304b60d22027c09d1069008e1d180198032001c0948a15004600943808f7114ed006604e83230032003c003808b02520d5411f8337173e30a44bb8bbf110a013a19bc007013a0c8c00c800f025220ec1c280e30dea160c30282190c5508fe04e89f315b2167c31585550b060d1a094c019004a001c04e86bf02521554161825b040a0c8c0b8c835069104a62eb8ba0809f12d41518e1c8033013c50a804f1852001c1a886bf013a0062074c337067d03562fa86da809f001c1a886bf06be03a200cc323106a28ec02780191c0a0efc706404f9c22013c70c408b800e3d84003808b069e1afc06a81291d9217742d24129873a001453b40d581160e8c2ce408b813a0c8c003808b09c204a400780d50af22be45468bcf1ec22bec53b40d5800e3d84003808b025203542ce85dd0e5217fc546835516b1035604e83230252003c003808b09c218ac731859d02e2106411f80d517d908fe003808b179e3d841a98367047d05c60038bdf1ec104a604580070b4604a425d85c51d9104a60038f6106a21afc16a8007013a022c7b083510d7e2efc2d18129175629da094c323096a0a8c0028a431c12383c1d483ad1c31022e0948d17025228540948c290116001c0b88f6117be16720b8c219070904a604580070252159c4bb85d70baa05c41ef869904810d1e41d860482e304a42508007025225dc2b3808b02e217542eb824186c23d820b8ceb7070904a6003812909da1a7c16185d70b962c32094c08b000e3d84094855503fa175c2ea8b9706c212d41eb8c030b4504a6003817104823dc409483d70b6229da094c00704823dc409480250d3e0cfa120c01f000e12d407186bf09be1084162824116ba172c1a34241832e3cfc55641718b3a04a600381291ee204e61038a768253027400f80230646022c0078007096a2e7c5cb8cfb148626c4113886c8117001c12085670b96022c76481291cee1672094c2410946022e003824112ee3d841a8808b013a001c12085670b9603542b189771ec20d441ae83230942290c41a8171007604e4094818b068f068424542418dc2001c7b08347058609047b0820506a20eda045c3d90116290a120c351048217d41fc43478b963d940038f6106a21afc37083ab04ea0d1a1dbc6bf14ed0eae0038f6106a21afc2a9859d0b962d62045c08b076e0eac71783b11c49022e1f68d96800f001c1cd808a87db368c71583b31c450eae1de83ab1c750e6e2518d008483177c568408b8116001c75a84aa8117022c2aa85d518d20902171c6a103fa30842bf8cdd0aaa0acc12e4241800e022c2aa85cb1d320902142c9ab05c50906003808b03fa30ac53b408b800e022c12084b1175a0a12120c0070d4209041cd820500e23e4a120c0070116090404e832307363984614820505960b0c2e58bbf07da10162ce888518490fb65858bf7069e3b2a1cdc08b000e12c4142c007011629dc120c4a901ba0902045c08b050a34021a4cbdd119a29ca19fc22104790a1604584a3000d022e142869f011509964428ab3145623444df408b800e022c1428e6114ed022e16185d5050a230416182b3000e0b2c06c8285013a0c8c5df8a7714fe096c51e808b00e2309a045c08b1ca236d46828dcd04ca233a17dc4731dd50bae6ef82959ca2271a142c00701ba30ac16282030bae172c24b85e9176a040424340c99a9e3782003c007142a0322090c3f7029503260908205019229da141c1af035a287a090c0c9000e0b0c4d785d5142a03a632b8a768193001c07480c902420b1406981f51f360da42054121857e3dbc2f440f990a206c441940e9800e0b0c06482cb01ca39d2064c493000f0cdc003404f8752382a00cc3b3075a381a003c0190dc6001c1588bd31cfe080c00c804f019203a405a81d711fe3df2064c0071cfe080c0fa8e57009e2f4c78c82050032135c232805b869e37b2027c00705622f4c73f82030aaa016c07480b51d3d001e0038019050a0b142e5804f0c4217b2027c285058a0b2c10185cb0bae08140038121009e0d24586404f850a0b2c00382050786290a003c1210032001c105844c800f048404e8019009e032416582c5040a))) (q (q (ReplayFast.packedGroup 6 0x6cc31f4013800e0b6c04e8013040a006455a8a3313922ae40318a0901522214468873b0e821ad41368cd5134a2392054ca091392149c5fe88e519aa1adc131829b0e820b3c1098b8680c7054400382db013a00645198ab913922ad444288d10e761c545b7850a80330274009800705b6018c00c80cf183e037c054839c81bf08141ba857f0d1215c420e837b010a3eaa054cbbf0152233c08d829d01af1f944e940cf8026081c00cc09d00c6001c16d8019110a0c8c5df859d1849006600980d7173e027400382db00c62efc3288bfd073a02a40678a7d119e0a7419486c70d961b1435a863d1cb200642da8b790876267206bc09d000e0b6c0318bbf064610140318013040a001c16c82db013a149c5858bfd1cda2efc1918ef104b608fc5ee40cf8b1229f2054ca2f075616242a74063800e0b6c009820501ae018c5cf80a906ea1a24067888515020ac453d8bc30c1a1cec3a0871504da2cf447088cb1602276c12183e50602057c46940cf8026081434480de8153004c0318b9f000e0b6c540800705b6018c0548885002608145fc89d1019e0c345cf82b102e615fc285897d048633e40bf81d7060a183439d871514f62c0453e4173813a001c16d8013040a035c0318b9f0152329c442859d02362f0c1028bf913a2033c5cf82b105b618ec4488bf706ba088474d8bcd069e15a40b981ed949a28e41f28a3e823726fc13288db061e1cd2054c013040a27440678b9f17f20ac42fb83411615018e009820500c602a40f6800705b62a02054c0d7000e0b6416d806310be22940d68ab7139a004c10289d10186054452a8885156615a428582430ade1c5c38e871505320a7c13687230a9a152c1958dc1059a0ec408d406380260814054806303db0ddc7a040638152018c00980d7040a2744158800705b20b6c778838704420dec0f64063802608144e882b1000e0b6404e8bfd03f60d8403140a981ae004c10289d10562027400382d905b60544442835b00960e1c1b8837d0e1a0d241e2838d076e0c3c4ce88750ad202a21dbc60d06ba1d042b4826d076d0e3613287db07190f1612a850a876f20f44ce8fad110d0e3642c89bf1f5a226a1c3c9df03ae0c04182824314f6274c39d87410e2a09b458089c510b63eb444f435b80263d1c1ad435d93a61b7439e863d16ea232421d88ca86b7001c0a88013040a0b64778822103db001c16c8013040a2744158809d0cae39a42e985c70afe1aa44ef803d06d5054600982b10a4e2ff41b0811d8b46157a06bc09d000e004c16d80d7173e284a06bc09d000e0b6c51781ed146e004c10289d105620b6406b8a0d023a307c778822100c504762c4820513a20ac42bf850b1652090c05a8c4d144e075a06bc09d000e0b6c51781ed145628dc4cb858905b220cc009820513a2030c158856901ae0c140a88243189a1c5c38a8299053e1c8c46c8ea50b160ed41d882cd023907b6009820513a20ac45858bfd009607b45cf80cf01be17dc1a0cf17070d07b604e800705b6004c5fe88c5040a19444e88c7b141e220c0398a37145e16242d18b1a81af1b7421d8a0f143a284a009c09d000e0b6c009859d110a035c1918bbf1849035e00382db154a001c16d8aa9013a001c16d850b0486288c55189b716f23bbc62640a981ae209405488b681af0c3c46b831b0e7a06b431e8b75101902a60d681b680b308d4484403b8a5e07b2009c0d703fa00ec2f283a114da01641648341002501661d088b2802700ec06b81fd076e004c24983a1000e0b64683835b045208b478680a900b2010c1c683da86b7168c2b040138742179453680131ece0d74164835b1e3226821dbc03b000e0b6c158853b082a004a1d5ca2f132e231466a89d686830d045d4439d91d2282c55c8a37139a2ec469b40d7813a001c16d80d686b717941d08b0d07ba012c51a40d781ae0d6c55288d5136e2aa4511873511a1037e158836113a2033c06f8f8280c73a2c57689df00c60dae157823a86cf0d9c08c810f18ed0d9e64581111a8d0d864ca882280270e842e4801286bb172c1d08f648077001c16d803b135616744428c5882ab1b4453b40a7835a0c6a01dc007007608cc11680a70592168c6a540a7800e0b645fd803b82aa0d1c01d800705b602742f286d10922111c4b68b0d057a034c053435b944626dc1878aa8814f0d6c1918bbf014e3e9a1adc34f1d122c1a0b3c21f0475055601d80f1068d035e06b8aa48077001c16d8155013a00ec00382db02aa059c16c835b09be038c158815716990d6e4d582a3096a27b20b3c09d000e0b6416d815502cd03e607c880682cf07444d5859d110a20c46d84155800e0b6c0aa8233045a059c53b85bf158a0d6c4d84167813a001c16d82d902aa08cc0b3835c86b701045da416797f627420aac00705b60274315834702ce0c8c1ad80e3158a137c5df80a70c0a055451083970b062fb403d8341004d055626f80a70bca108456280e30c5e3e840aa899a86bf0f1441c8c7086b702740b38323000e0b6c16c835a86bb0c8c1adcbbf041d059e15885f7068e001c16d809d1b3a14bc2968f19069227440fe8e9f0286059c1a9ca97150e288c4db86b315510d2678c8f4c868f001c16d8a76866f08145ea85d5058d0c5657483e685a70104033428b87ae0cfa01dc59d064600ea142c3831e7509060ce8477133d) (ReplayFast.packedGroup 6 0x8c48e81490bc617cc07b8205066e16c42bb8bd500960d5457485d509fe072c220828b04b5008e07b8649004602740d440239f1a008c07b8149088e0274102820f01a60394186817301ba31ec06183f903920482107c67b058e0a1423541a9935229f453d8a1313d208fc53f8587060e0bb20a4ca61154627dc44b8a87025205245a0412982522a8a090c1d1065103a615980e881ef004c0d482b10a1204840d482d9056207f44e8853b00260b6c07b8a770bc615fc6348e690ba6300427f83d081ef0b6c107809d05b204840fe81a913a20ac415b8a950a76004c2f185f3109a111c069834901ee124c167c9ab059d083e0908a951f1a004a0d4c20f1772083c090801305b20b6c01180f5152a3e3425a80df02aa0ad417d415581ea113c27c85e3042605542458601152206a2107c2db024207f400983411b960d1c15e820f14ee004c2f18ac509be0dd65f6807b176a0d7627f8f24868f0d0416d812103fa372c2df8a7686830b6c09081fd00260b6404e8a9506820b241a38f8d05350d0616d8121152a004c2f182d9013a175463483410535048609082b100260b641ae829f06c305445a18360853f0a7c03e43619d16033a1aec12113a207d415880ce86b7111c4b28c2e85f7114c797412185b60bec53b8121002608141ad82bd158217fc77d8d150e310d6e70d82c90baa14e42ff86031bd10bee09080e309be018c56241558bc613e422780f5037a122c0cf82fa82430b6c090815514ed0a0e011829a82ab0b6c009802302420d6c04e82d9053504861ad82d9002608140aa8bd516c6174c294828306ba012c34989df09c613fc090435d82aa08144c78bd4850708145ea85d50ba62d8c00985e31f0a0e4c21284611619055616d809d06b60b640e8808905060d74509815515fa233c52c807311150d76009844706ba0af406980e5061a2a221aec205154d0d6e16d801306b61af453b435b802610c430d81a309e6178c1028f8d17aa3dfc2e98e7b0146122a1a9c7c50fe90d1e0fe857f109a037c6008e688683186c27b81d2867f06640eb43299066203442188071e0a2142168c897144626dc5438e9113ed0a6e511883105350b3e0e8883117490a7e30d843109e60664397429b950e225c4fb8ed9136d083e44a81a3041d0a0e416885d101a20944198d5310b509960cf81a10379096e0138a350166121212bc03d067d084e0d188b1041f180463141fb97b6348464381091a8507ae41f883683970dc478c4173850a2d0a0a7c5f30c3230b208dc19f034e06ea07ac4f90bc6315c32386011a61018e5f6804717e5008e2688c570926100a009c02301ea004c691806301be3d5a011c09d000e0b6c031801301ea08145df8bd50baa15dc5748d2316c60c8c16c825b1ef2046c31285b90df2053c01188e9114a2ec4534807319e1008e0e5802302e621d44e289bf035a29e20b9c1eb02e6227c1ff889a83d722dc0b988608047261c43e80231305072e416880d10b609245ee414f977e23145158a2f146e0ffc4eb411b800e0b6c04e801301ea15dc574806304b62efc19182d903a2053c08d8b9302ab06cc0d68892823707444628a2f13ae046c7ad414f905a203442f883310a20554124885a81eb001c16d8aa9000e03d40a782db0395053e00382db136e084c0f5800700c6053c07a4173835a0cac62086c709ca1ad46288611047d053e16d89f7112e06b47518c41028605242728a87099e184a07ac09d000e0b6c0318bbf00260b640f580f5153a05cc12188b9176103d600382db152e07ec0f5809d000e0b6c0318bbf06460b641078213136e06cc19586c51cb21b2414d86c70d6a05ac7518c4118a20b3c52e88d105a2050c27280f5029e19e453188c30b2a3c4c4f24213800e0b6c16c885483f7001c16d806313ed07ae04e800705b6288a0b9ca0b10be27340d986ab1ca90556403882513962ef2054c283023606cc44940638152004c154806315ed02a61588013015205541028ae682ab02a403e869b068d02be6188c708153018c2d28013000e0b6405480af040a2d8c7c28ef1193102be00980a900c6001c16c82db013a0d1c0aa8625094a135c0574155954620c455089b71552288c2ca896081530ac400980a90aee2ba406740a9800e0b6c0548173058205520b9c0131e520ac400382d9019e3bc41cb80f08153001c00980a9045e16f2054c00705b60274009876f00c60ac42fb82d913a2033c778882303d605cc230882f015105ce012853b11fe0e942444151904607ac067411b90660a0c44140a983a220c45218979117a0f045984063856217dc0098063015207f451883c51bc62742054c06300260ac403e862511fe1d8a031c01300c602a40fe82a90af60f144e8828100860ac429d85e5074228d447f848a80c7004c15885f7000e0b6403180a903fa0aa42bd828113a21e64021823b0aae20842a887af1e9102a61588823000e0b642fb8e9d04ae3ab46ce8ef080c7004c03182a90b79018e15885f700c63e9c05440cf84ae208a054c01300c6001c16d89b914ed018e158836100c6033c00382db013a0ac41b085610a7617dc2f284471f6202a43548473028618b41a940cf800e0b6416d82b106c214ec25a80a9856223fc43740638026158400382d9056214ec16d8a911d2a157c1ab8f2909a6113c2e3852f11fe193454983488033)) (q (ReplayFast.packedGroup 6 0x31120fac2951536262452841d383d233720e7c0490421072e12a847483933c9c60941bd81021384337818f016a2f920d4c0b3030105ce7398faa82e30074557416988963b720b1c64308d90196003806482ab3cd40754151800e0e520a7c5271ea505260218ece8273163c37541378c4e1912094ccef0ecd040e2e6853c81eb2eec5ea40e5839a136c38940df9a4e009c2eb83a30915036629c85cd0c090246153809081a710ec3318920819717cc26380c188ae0f6c77b409d90920f94421407f892e1982038ca61150e0f945514063941e28bc1f28a188077078426240238be62642009c2511ad1001e009891d0026008c15880071f4a018c03881fd00762ea44e840718046004c14f8063800e008c15880131f4a01c403181fd17fa00ec78c8a7680c7008c158806306c101c601182b1002627440fe82051d3e067453b802313a207f41028bd3013a08bc11980630d7a0744038802317a6001c4e882b11f4a2574102822f0b3601fc78e835a80e32a9446a885514460a740fd406380460ac4776882b004a033a011c00700461ca430b80128047001c2f280130be6008c031844f09f201c406c80cb166a3d2c537407180c6008c16c865f1dbe29da031c02300c63adc16a4063813a001c00980d3069a008c03180dd018629fc03880070bca008c00980c10bae03645d383a3166a02741a680dd05b219447308a13034e27a417583071351030600380d90181034e011806301b2004c003830901833e947c9406380460b6437a865f013a001c00980d3069a037a011c013000e17940318023089e13e407b8bb901ea030407281cf1a0e12d408183a11e42122c4d083da81cb004c27c85f3000e17944ec82411e490306009802309f2113c03180070bca03d416282cb056a25741d182130915008e003802317fa29dc04e800700462ff406080c301c6058a011c0630026001c072802302523d847d28169027212d2094c0230182018c6838a770207001c102859f0ca209d45fb8b0a8047027407280c100c6038c011829a81cb030400984310d7a06640cf8a77040a05c2060c0630cbe030453b40d38dea004c2f98007013a2b3c18b843103460abc0cf80d3056a08dc1d1855912ba08e2069c007058e07d410181508183018c32f86f50026027435e829b1f3a2b1426f8fa317e5018e00985f3000e1794031844f09f203dc06082bd1f4a176457786951e32073c326810302a903060318bb900c6001c00980f701a6073c27c844f0be6179407a84b50742122c0aa819d11620ad410a86010181034e009806301ee13e400384d10cea19cc5b9862d01ca07f406940f78862067c20f40e5800e004c03184f90cea19cc04e86b10c5a2dcc26886bd0252034e09b877080c7001c03182bd01a603dc069800700260d340a440d38026001c22380d301ca2bbc2f04063829e001c009834d00c603da0a7c00700260d340318149813a0522031c013000e179403181fd0592053c56284df112a0dd20a7c00700c62ff404e814f0535018e04e80630253081455288d50252288c4fb8d37136d018e0a78013000e02740b98f6d05362b1426f8b67026e018a0b9c0070a4e05cc5854171800e22743288b0b040e1c64600415190fe349a0a7c013013a001c35e8acf029203de5fe8a7681bf225c55288d502522a5c51189f7136e06c41964023800e08142cf82851615001e009891d0046004c190800680ff15e430c8bd313a208bc2e140078026008c15885090026178c03f8023056217dc00380df03fa3bb42c089d10a7603dc77e8faf09fe18040e940f78bc617dc2238a89056e14c4221835c81bf004c01182b101be20ac0a8887081bf01fc53b80f7002501fe0098023000e08145eb8bab0afa01fc4c684b515e5008e0098007004617cc2f180df03fa38cc6ab844f1e0e209a06fc09d000e008c1f780df029327a44d48a13119e29fc11f8d3681bf001c01180e308422e7c00981871f420dfc50282fb12b9008e011801280ff081450e40238046053c03f886914ed01fe03f802302e2053c2f185f301be05220b8c02300fe0cdc53b814f8046053c003416385a2215206fc0070af208145d58a17062901c651189f7112e2a1c54b81630b223682011c023000e255403f8a77040a167c03880de82c727dc4db8d2d150d008e07b802314ed03de011809d000e0fac35e82ce8047027400382051756287401140df8afa17545d383810a7901fe00380df00fe1864181407f80fe29dc03f809d01be001c2c0898b05b20fac167407f8bc6037c0038581131607f416c85f31756192c50e84b51d163eac7dc807f1e91037e16c8007013a037c102822f1e023e341418a7681bf037c53b80df013a0b6435e828281d30b4c11d40df800e28745d582d9013a178c0118bd50b62058c2e983931ee5008e011844503a20a8c42340239f1a12d2003c0f7000e008c06f82b10a11037e07b8007123a008c07b817103fa2e5c07480df14ed03a601180f702e215540fe856301d105c607b864902e2081453b81710406008c07184df17e505c601180f7172e29dc04e80f700460b0c2ea8bd5172e06a2011c0f702e203dc011800682430ddc7534023923a03dc011812114ee0b8c10541218dea15540fe8c2b01ca3a0407440238bc6008c30c812109f2113c0de819f1a222a4477941499dfa3a2c10182568243) (ReplayFast.packedGroup 6 0x11ac61a80a3018102162f983090c3a3d3c35e85e30042111c18e8023162609941fc83291a2a07d40428d791bea07cc1ae8cfe865315ec1558ab086131af417381d101522e3a0f9c1f51b2100867b6802082c33e2c1404091832a3be201dc32306510086010830906ee0a8a010c00706120de41b4837702c2024424983eb088e16342ef8327006217fc300861712ca2c341e9803b00420acc0f981e904fe26140bf83d7059e0f440d283231226034c28188f7061e23f21e8c323106a08fa01dc30906d20de424980310c0225942ef84470bfe0ddc04883eb172a009c05b803b17050c2634e8601006215c41514161895a0f741b48447153e058406e8e3682c30ddc18484471d6e0fac0b083dd06ee2a7c04881e919ba17fc4d3896282c30da471f83dd06d2111c54f8eb707d6180c2318cdd07a2058412e43dd81220da42238a9f09260f740f08027158e03fc07c8485033604f21eec49307ba03fc0668a29034226d40ca83d302790f761b481fe87af009c59c8c7e8123124c2f985f707d617d42fe869d0ef6003c191844704ea169404840a5981a08cc05243d19f0e0de401343c592ea31120e9c44303ce156c29840359b6200d4687409d899602746fa403b8a6200ec00e81d286bb05bc1ae43c38c0611aa1dec7f706cd03e61e983d7182102a605480f88397072c03e43b78bca3e621d8c48f087e3e3a1d5c3ab1bee0e921d5cf6b01d508ee13c8f0d047508d600380d2809b01340a842178c3e3caa04cc007121501e62fb8ceb09aa0fe2028c007127d00d61d580991c6a00d47258217077a101c1e08e4d19a608d423d8473046637646b28e4f045a36e402884291b8e099c03c43ab9c6a392c2038a3885cf001c17343a789361cca1d0c28507e10e7626d8856853f058c14f42e396c60b8a12bc0bf04ad0e562938c6682e300840b840df8bca037a02cc23300b10e3615f855c86b718cc163c601134d0ad62bb8ae904ba259a0dbc4a70b1904e622386290da212441ad896d0a3e3a3c24240d392b206dc4a880d3054e2a3c10089f481d304246b040d392a2034c4a98bfd036d034e4ac80e901a6185c0db895118d6255c2b487ec81a703a44a8895912b606dc2d6859506f6255c2b489211406034a074c959068203a44ad82b512ae244447a88d7027224840b1895082731cf431e81b702722544569892e856b36bc1a040e992b20ad44ab839512a20e9c4ac85db056a255c30c81b70a821074110820116420aa45bd80e8856b25640db8951056a24bc30b82c6856b0ad4490843b18950ad64968958836f0e344ab8959036e26ec48882b50b5a23d4422895b0c2e269c1a041b792b20e344a985df13fa1c7c48882b5071a255c2d6858712b222ac47a8ee701ae0e1c4ad807d125a200c4908569036d0e361c68340872b2b2c490438d9b5e2562108c577042200120e4c4470391034e1a0892f0b4e25644a8816301a6168c6274387800e24121c0c4dd0cb10dfe0f4827e86f7187c6354367800e0b3a1a6c7991d0e063a167c81f059e206440989a7102e17fc2fc86011f621a3c7a180b70c650b3e1bf881106f620741c08815087e207c40985410ad212542ef8eb3102e203c1a682cf045e0d9c6eb4381864e207a1bfc81f1026058c40b437b902636bc40f43758a0e2baa1b3c29d0402202a1b0cc8f020e31e204bc327000e13d404b862506b625121aec89f111a0f94444409d813a216a1adc4d70b9d0d56003892885b716b42ca8972812f18942bb82db0b86025c28b822f0462023c36c42db83360b6a06cc5290a79025e00385770c4a036428b8513012d0c262ef8962824f049c184434d892a34021a4c79903250d1e1b88f44816b010c05a817f01cd0d06003893a866f370c72585491c750cb66e285471c790ca65df8d8c8437086c3334317896e0ff2144c267051216ac03a43158d0a08c45ea4135826a2fea184c0b305b10c0e25b877a85f7185c48a40d7861e035a163c57f050a08046248c9f140631ac5fe860505f6105c14b827f000e24fc4a182431282161c58087150e460b1c2d942fb8c0a105c140420b841635ac33780b5040218ea105c82715f6082c1fe819b02b90bd61f2856c85db13a439b42eb800e25a2171cb0b0b3905060a083c285b7001c04b428d93de24aa04bc6250a3639f44a24077800e16b2015c02b012e10bc146807685b311845f242d587ca310a168c1e510450b3e24a89a7053e3a9c2ff860106e214e462d85648597001c49e42c9800e248a163c9430ad2247a15bc00712890ad64888957053a22aa159c01d186d0ac617082a3800e258a14ac29505460eec1d98c908547369c1e68c8e842f390410b8e4a853f111c24a85df163e0dc47da405d88e6017214dc007124d083666a83130a9d07e610681f9004d0a564208c928327064c0c780b510a50a2e03e8258850b173463442838646003a13ac3a10bca2c3212bc2f5057509461d28e89165509060cc819b114108fe1b38caa822f2e2c5e38117021631da11cc6211cbd08de3b383f4842b15f472e42139a5632440848d4880e301c4611421186ee2d42107c57f1f55082e20e8027041a18ea103c1ff04f108161218b00837b06f437940838be6185c68d40458106006c022863a8407124463241fb9e622c8a04ac4e10129072624981fb039107f626f80e109de31120fdc0e106f2)))) (q (q (q (ReplayFast.packedGroup 6 0x91c39e8b790f1502be04e8439015701ac037806900da028c3d988010f3e19c4206824d0d75028e035806f00d201b429186e711ba028c3ce87b10ce21ffa051c06f00d2148c373821d00da15ca04ec06b00de01b43d187c90f961f1c32a87250e3a1f04131815f0ce21e52049c7b90f7e1edc3de8041053502460c18091009e1812048c777179217dc12e808f8eee06740368b4b01e606845f440858e8a1dda038c4390819016e425803c80b31b0432a404f800e09aa020c06f00d201b43278522807b001c3c0403784d6035201ac51d0e91009627a80f10922008422384c9032e0092017c5f7050500b61a78aea804b122452084848027004c26f8025031a06fc22380250026137c0c8808100423adc0fe8067003e0b9c44a8b81011e01641e28359118e0b144b14025805a00940108eb70026111c0fe8067003e00ac01782e706ce0c8c5df8de1192e032408c8197007500be22380250f5a008475b801303fa019c00f802f06e2016a017c447002607f40688025004e1eb401081bf1ad610741cb402d888e0094068801303fa00841eb84470f5a3adc0fe806706e200b2012c0e3004a007c26f80211ea2258a012c4610de600940688447002607f41eb801f004212440fa846109be004c22381fd01a200ac5dc802f0b3a221472589ab0afe3c6a017c999074618d2012c4610042137c75b8013088e07f4033802501c6034400f802b005e0c8c01b85ff0afe0a9c01e85e5006a33ec13b8ec3057500f6521845708f23a841d2402f88c2008475b8013088e07f4033802501c6034400f802f006e17fc2bf8a43054e0d140c28457047611e47508338806b111c2f2803519f500de010802508c2004c75b844703fa019c07180d1003e00dc2ea85c7061a290c22b8ea103a60ce4542403788c2007c010853714860084012846100263adc22381fd00ce038c068845708f23a84013833903ce2a12017c46100423adc009844703fa019c071801f00560b9c5df8ddb192e24a41e08dde804b004c75b84df0042111c0128461004a17d42e2834d005e0d0c00786f307f100be07d80ab0bea05ac1c8847b08e63a540a380ef05fa30cc33e812d005e0a92012c5f50b8a331400781a31e71007e00f85f9134d007e58f84df0c66111c2ef8495161a0d3c0688219002607f4010802707ae0ce40f48e3306ea0e5414f401389be111c0ce801301c203440bf817b003e12542ef8b1f090e2d3c1a78023004e0ce42ff837e803f004c071817f01a2038475b8021088e009400f85e51332019c0478d9d02ae0aec0ef81e904fe15fc4b140358576077c571401f8026038475b802100ce009400f801302f63adc0ce802b004200dc01a80250cd900de2ce8ca306cd00d6012801f002605ec75b819d0042118401a89ab036a0d9a01ac01301a215fc1b881f91e65009675b82e7002605fc01089c3054e007c071817b01a200ac01b8703040e09f413c80250bf617fc1128233068a05b412b89ab006a1184016c34f005900d62ce84470f5a00d45f183b8806f3adc173801302fe0a9c0bd819f068a17fc0b0815704b900b60ea82c8803f0aa4009857b02fe058413e801f033e00b40108eb70c3e0b9c2fc80e101a2009c12e82f90e42088457a402d89062aac0074013807a004c00fc62705560242009c447188a01041a7819d005a004c01086d10082061c26f8eb7088e311400f8067069e0dc401e8633033a05ac4d582c9006e05f415382791ca62a1201bc0af064a0a541af81eb1b6e332c6b080370125004e2238c4500820d3c1b88187004200f40ee848d09be18cc3688eb7033a00ac027803f0025013e0ce802d8bca088a009c32502d626ac16480af03ea332c6b0802d0212024c421885110ba013c0094041804200f42238c4509be18cc3688eb700e20a9c02083891ea208040ce8c7300ce05f40fa836700c70d4c1094041807a018c1538447188a137c03d8abd008208ea038c03d054e111c31780810b02018c0b0802714921c0a031c03d09be111c2fb815b00c6160431780810cde2e4419e816080c7056c2fb803d0da2137c010844700c601ec1e280270afe07e412a81cb054209ea031c03d054e056c03181ff0501018e26f802b0c661b4401e813702be15fc038403d804200f202cc4df0c661b44015802114d63d44315403d89be18cc75b82e7033a3dec0be8799077900ae5a3801c80473d3c01088570e21007600e8bb9003a339475b84df02d61af4010844700460b9c01e805903ea0fe404e8df503da018c3d68c451bd606544c28e87069635e467f8401193a005c01584731bf5018e03181971d0e11846a88c9d022237e2031c4df03ba22540998c8880b3160404086d70de60db41fe403d803a3adc01182e719ca137c35e85e3004200f40fa83f903e602746fa806303662a6454183e514bd00f6223858101021b5c33786f308c23312011c023054e187418f8344804706fc00ec01d092e178c22381011f01007622385e30612021402c801d000e006c15d8023007a17cc30e8f4f088e028c023846b0c060a9c55840a3888e0a9c13c86d3157900f6544801f003a012c0248043007a083c29880cb08110216184805f89fe2d7a02cc309054e016402f87ba80b30c2415385f30c3a3d3c2f1844700462ac401085f3000e178c184861d1e9e02142238023151e3bd402c86030e4e) (ReplayFast.packedGroup 6 0x1ea203cc05b0126113c03c807b057223fa03dc07909ca00f42698003010a16045228af90006020403d8fb30fe10206037806d0102109c32a40818eba1f9c0d8851d0cfe097c1258e590e1e1b34305832f0a1d01ee001806f00da1ff43af8681048e1fc42ba81f9012101e62698164800700f402d83270005007e00387728007007c001807c803f01e400f806f064601ec04087a10f0a0c3c60b40818006007c03c807b064600bc035806f00d201b404087690f220c1c1778d7b1a061ae40c180610b5e200430f86d90fe5020600f807900f60c8c037830b182d01ee035806f0f261ed43d4878706263d7c35d8263049e1d0431c860f1ed21e9a03cc06b00f2139403d80810f261e1c7af8f7715a90206003807b00f21394035806d17321daa03dc00300f6007c03c81a10fd61e843b487b50eee01ac034806d06461e4418382ef19be1ae413980610b5e200430f81891ace06cc3a3806b05ca35da03dc01f00f20684035806d00f61ed43d083230f220c1c6b7407b803e01e40d0807b0f2601ac03683230f0e0c4c6b7407b803e01e40d0806b00da01ec1918785061e35ba03dc06b00da0c2c1918d6e80f301b40408079003e01ec04683231ba101ee036808100f2007c03d879306461e141878dd080f701b403c8081003e01ec19187870626374203dc07900da01ac5cc4079810201e404180a300f202ac0c1817f010205f4047801f000601b41918d8b1a5e02bc03d819d1a9a041c1b3407b80da128c16e8dcf04d61414345807a815f0c8c0368dc8815701e40408083003e01a403680a3064633c2051c09d061e0c4c3c9409d8f0e0c2c3c24083803e020c00f818302fe18cc3ea40838f421ed4034806d033e020c678408180f2000c7748f070986177c784407980060a2c03c407b80d601a403687a90fd60e1c3b287e90ce216a42d7407980da01ac5b4401f8be6001c2ed801f006e01e409486a680f3007c2ed80070be613e450340378342027200fc00300d601bc036801f04b235c200fc003003e185c00385f3030609ac302401f80de01a4036825919e5000e037800300d201e458840038006007c03c808112de00dc03d809d833e228203dc06900da2c1403d84bb0b4501ee036806912de2c140644037800600dc561832300d201e40368003158625bc582801f00f6032410587f2811b1ed43d08083860e1e42040c037003e3c1a001c01f00f201ac03485df0342066c0d28a1b1ad6062c66d8cd91d2e338c43b849f026a317c0018ce6806f007c03c803701020ff41a886f28103289436b407b80d201b467b8cf50c1233c201bc079006e055c50d403787f2007e03c801f09aa057c0c7819b09aa057c0c781bb0bae0cfa00fc01f010601e42fa84d519d6082c0ac84d500d601a42d18be719d2337c3f98609006e162403d87b2806f01ac036879d17321ec200fc01f000e185c01b401f803e17d426a8ceb00f201ac0348093068205645f38cdf00f6028c057407b90020c2c3cf407980f2001c30b8037000e1de403d808d01021074035806f00da0fe412e8d7080f701e430b808d010201ac037807b07f22dda03dc4d509f901e6046807b013a187c2bd808100d601bc03680791ae209bc2e1409d80f602343bb861f15ba1f5403d857b183202343bb861f15ba0d043e6806b00de18e4274824f0e7e02743c98ad50f0d0276035806f0c72093c39f86ff04c613a40368671137a1e1203dc07b003e1f5203dc07b013a0204065806f01de1f0439287c6813b01ac03787e90f6620043ef863909d2093c39f80c481230e541b9407b811a020406080910f661f24400807b053610e404e830f0f1d01ee04680c109aa024440087b300d601b403d879f0ce2098c3a0861309ca2b543c7407b811a030404084d50122200403d806f08aa2e7460d87fd09ca0f5c56d83730bba0e7c5ac409d80f601ac6be80ab034e1152048c4d500f60204035806f0122024c04e80d51b0635f4599811a81ab01ac037806d087a1f2c3ca86710d72091c32a87c6813b020404e843d015f1f2c1858794813b01ac0368d7304de168c6ba8d890b56361a049c0070ed9024622a84e5041202443d187b100821ed2048c78300de01b404887c70f120c3c4ee40918ad6010437389e10f190236035806f00da024430b861f012602340af809d0f521f9c3f487eb070e19543608670813b057c040809d01461ecc3cf808100d601b405788010f9615ac37388dd05e502be035806d0ce21ae413182450e8202bc2b58b6b09ca03164de878e815f020404e408d8126024430f861702fa05fc040816b00d601bc034806d015e067404680c50dce03cc29187a30f961e5406a87c081e701ac037806d0f6620043cf87df01ab3ac433840c580d601b446e80c50f4e1f843388796818b1bdc2cc408d811a00040378b9b16ae031459b40af8122187c30b8081015e139400f80d5013a1f543e980ef80d601bc034852300821b9c5e887dc81ab01ac3e187e70fd21fac33b87d6815f024c048861f0c2e17e405780cb803e0d02057c081013a177c00f87d5015e1f7402087de815f056c03d806b00de01b431c84e90df6374c122827105f20bdc12a856b0fe22f8418683191b79024e048861f0c2e020406083f9152206840af84c3015e27ec04940c9833a3a5c2ef88c7046d0306037806d0f521f9c3f487eb0caa)) (q (ReplayFast.packedGroup 6 0x1e6003890e80e7001c425894c80e32c8c294852b07062cfa037c12f0291005600a832706a900561aa8015137602640038073125608d403d806f06ce06cc187801506561b1472c807105362de403b407186aa01645788a3a80df005453a8354802b00540038924802b0054043892300e2005404383550c4601bc1d0891e80e301e40388595002a021c1aa858d00e6150416480590b3a247c253808280e3005404385ac802b01c414d80730a820ee42ce801500f20d54607800705ca0a344858865014e0d9a00ac07700e615041aa806f042e16740038079002a165404082c918d217345c280838046313a040c06f04160b22038c07106a901ee00388ee80f301cc003892a80df0d541648059053601bc03c829d00e6001c47780d7125501e600388a680df01bc04c407380e62d1c1aa4073800e247a00ac355002a0a6c038c0590591005600385ad11de01c448586030bfe17ec1aa82c910ae15f4453829d108a24ac03985850b0e0054492407380e2242c453829d0b4e01cc03c807d0046034c43285b503621caa03cc92b0c062b341aa407380e615fc16440738592180c1aa85fb164e0a6c03880071216240445385ad04920a743cd88ee80e30d5417085ff0dda0d52037c84b06a9008e01180d280db2ff4547820505d501a63148285073901960748cca80c3019419b405d95220f6202cc00700ba270402c806b00d2018202ec05d0aee01b42d2866880db01b402e85770c3e025c2d285bb00de123414b84e50946125416783410a1a01aa02ec06d0c3e15dc0a2805d0dd101b603685770c3e01bc2ef849f0dda25f42e9822f16ca14a41d2848b17de068c450406f8d0608bc2f8406d8c3e1a12023c0470569019619685450a8636fa023c06511fe011a032c5d518d1011e20e8a8b0afe2ff41bd8b2112ce0aa463482011ca6174c2e3852900ca0a041d280470916068c05d406b800e2432034c37b000e16b400388a91576161477383211205018600388f080b70adc02cc5e30b2e15dc3478dbb09fe068c4bf404f8d1e2b1c295804d8a6e071429c404189b20a14398403d83c201340e78468806b15f45ec400180020cca011c6631269007e003894c8023001c4a7400f926e21ac03988ae801b08cc1608df70856012400180eb0566395c75483e10a4e1592001c2c1056601240758e57085637dc230837d000617142fa83fb1e72003a001c2c101d614cc230804901ce2e0c11985e506ee0504494400180b6024c0008003000e1d82001c00d00d201b40038011000616bc352824b0a3a034a001c003000e00f4564877e8007001c00f82cf0022001c01e800304d6034c3bf80350c3e092c3668b61052e170a00fc011001a01a403685af0d4a018412586cb0a3a1cb43a14011864e00f2006c0030081000601e8001168e007a000c0010faa00f400880010fd61884001808500450006008800d00d601bc00087d7009e19fc37b84c0809f0044000804f068200f4035806902f2030c1ad4001807a1884006806b00de01b402c871b049e01e4000875b001a1f62000c00d009e00f431080590e36093438e825f0006021402d809700e21e9c3ef8001042a1f02038c0590e36093c2cc4059807a1884006806f00da016403c86550aea01c41b980971d76129c3e9407980d601bc3ee84bf13261f42038c06f00da01c202cc03d00de01b402c87ef00e315d41b985dd187e0b2a02cc6ff04c600f4310805b00d601b42bf80590f6219c43ce873909ae1f4202cc06f00da15d45fe8372809f000c0088757007a188400180850eaa008e26b80228023000c0088041800e1d22008c0070f06001c006806b00de004428e867f0dee18e43ba401180b61db2006c00d002200f4001805b000e03dc3a4876d01a614740d8824b0d9a164c3854011800e1e0a006c03d00b601ac036800d008200443ce87b10ce21aec125851d064e1f9a008c00d0022010402d806b00da013c038805901061e4c1788c51013901c6035806d0f3e19c43d9405980d601b402c8671117e1ea202cc8bf070d013e0068011008201bc03686b90d76091c125857506e6013c02d8c750f561fc428e88bf0fc5013e001805b0eda1dfc01a8779012e034a020c00300de01b43ae804f0d72091c2ba875906e631d43a44011801a000c037806d002201043ae8059009d0106035806f00da010428e86810cfe091c46e86550ce21e72020c05b00de1e4c3d8856d06260272008c00d00de01b400886550e3a1c6c12f8263049a0104027800100f5013e001805b00d601b43a686710e9d0106020803d0006021402d87a304721ea2020c06f00da1954123873d0e3a098c035867116f21e12008c03d013e1f9a006c03d0006021403c808100e2010400687e7099e013c522400d800601bc03686550e3a1c6c123825f049a1cf45bc87890e960006008800d000201ac0378069081e10340bc8177087606b41b2821b018d0106046804101061d4a046c75d06621f1a038c08100f200f4001808500e21ff467584d10fa101c6038803d011a000c042808f19d6133c2688340811f02143f484cf10ae1fc2046c61f0c421fa2041c06f00da147434082470ae501c6037806d0ae6000c280803d00de01a438e871b04be09343af851d15961d4c0388750810301e401e805b0f621e8c03d87b30c3e15ec63087a480f7016c01e8041013e) (ReplayFast.packedGroup 6 0xdf4016838306e202cc18685cb0ba2065c22381a3033a04040bb804980261c4a01ec197016600b4006800b088e03c42328093033a11dc04e803d0baa13ac09d8dbd0e26046c06085c1057a0aea01ec02d088e119423d80c501e2003400586af17460bac2958221007a15f42bb85a103ea018201ec0b31e6500b600684470c06137c231845f005a3b8c06c85c70a56149c5638f19075500b601680b308c6180c0248f36805b117c2318603001a2eec29b4021888e17947d88b8303c20afc15d401f80ee23ec4578973120e0b6c106400d803e124c01083eb0016001c01683770de2347c769812118f6180c06a8d4500ee017449b800f009e0f940068cfc805b002c151401f80161994151400b86b601342ef8495007a3dac00f802d0e66002a00fc2c71605002e223849509ba31540b48ecd0bbe033c7b580071d8e00f4026858d01ee121444781a301ce004c5ca82af00ce0e4c005801f02cd03de24a8169088e137462a85df1ed63b1c01e83a501ee2e544af821f023903de24a816901ee1374067803d088e3154026858d0342069c5a2883503a220c46cd8d9f028e366207bc5df187d03a666184b91991033e2ef816c807b177c2598acb0042001c02685df092a163422380311ed617e4300803d0d3a0f4c06781c903ce0daa067c4950b1a001c2ef8f6b0062180434e83d3088e013401085f9007a09d456582b3055e35b2026c35b009a3b540b185df092a16342238f6b005e25ac1c685d8809b01344fe81630bbe1254223835b07563dac1c987ac809b177c24a8ebb0a4e0edc2ff85f9009a0d6a062c5fb020502ee03b8ccd192a16545d840a1926e0314069407195b60c5c4b980d502bd01b60fa8cfe803b0adc151806d03de007429c85d500e101b6003801d0bee01b45aa807c80db02ec41482a3014201b4101862a817720a415180a100da18ac36889190546038405d868f167102ee151806d12e224dc05d80e9019e050c07b86ff1cb601da07bc29d04da098407b41398382055c38c40f78d0e09a2074c01d0371033e14e830103ae090c1828b168177039400e80bb0ba617542e386a88177033c07b80e9017503de06f801d01ee2afc00840f7819e037c00e85d71d3e0704151818f082614f2067c01d00f9028600e80a100f90076003801c818307d40bc8df48177039406f80f6811f11c400840698c5201a430881b680d32c74003806902c22512034cb1d018213cc58e8007037601a44b980bb1e220c1403b8971011e24da05dcb1d000e06d40dd894501121a4403d80ca811f0bd40744069800e2c7415381bb011e02ec0348089001e2c22034c1a100d102ee58e80bb000e179409c8944811f08a47c880bb054e0ab40038b1d0b46157c6a5852f019e023a0ddc62909b2071c290408f811e22ba05dcf91017506e600388ae836f2c7415b40bb963a02ec00381b5128a0bac15680070d220646046897081772c7417581b5055a0a5c58e800703221c8c1498945000e0ab415388af0c52135c34880f106c60df479f807b126e104405d886a836b2c74151419192e62dc44b8407b92e201ec49b418b99a221e464241898312369c6d68149192106260c4815902ba324a0c4cc8f029636a20c3c14b02ba0d820b0c1b709ae05820c1ccff1baa099c6d9417f83ce2fc20becd51020e36420bccdfb097235e2017ca91005d05de3208c3482db12bc4e7412f83ee059a03ccdfd05a63284097807881af05646fe408f811e035a0b2c0c90021058601d85f30e620a8a0afc0c90156004200ac3a9002905761d9801482b70ebc00a4159876a00520a8c3c10029052e1e6801482930eec00a4147879200520a2c3bf002905061d68014826f0f1c00a4135887e0052097c3cb002904a61e78014823712dc1fc40fb896e0fea008c1bb002103de0dc801081e7052c00840ef89f60042074c4f1002103960af801081bf135400840d589a20042064c44f0021000621980008147078c168403380660a22034c06901c900d626e803480db0164051405b874e0bea017c5f3005d011e4cc80de808b016c5f74041808a022200ec945003a00ee151804712e22ff401d89730b4e1674100807705d6163c2d389370afe01044a28f89051e020a020c01117960b5201dc973008e25c401d8041123201dc47d830f0ada25141f18eaa8077011c4b88077041621ac2bf897301a6035400884d3128a0fac66b8381019200545638367076200ec036870681af25cc03b8907041a23ea002c05b0009035603b80d5128901b638a806c81ab2cb449b83eb002a10fc1768b5b15fe0a8a065c00f162903262c0836d07e5031e00385f3018d016e064805b00b20b2a064ceff00b5031e283838a80b7016c15140c588720052060c097054502ee0e6842d08c21492047c973011e25c2057c57d06de0362055c4f90021029e0ae801081473384108409f89ba292a04ec99f002101a603482b116f902663e780108127125c21a4091990212e4659403b85ce18ac05481d10e7200ea045c59d05ce022a03cc4911c0101ce07f847f1d89007e55e8150802301cc0084017802e0052008c079000e007c04880110e66125449c4091803e27f400f82cf064e024400a801f01a6123c4a48059129610fc479830f003102464a4801f02c624e2047c5890b5902362b48014810b123c00a40818c020d2203dc43b0029))) (q (q (ReplayFast.packedGroup 6 0x11ec00b402d90960012010c137028232f200ac015029605140ae8cb0802b008465d8015198100ae71d815b1995004e009802b005a00bc09b80e9190500be71384b91afd00b60a58145012100ae015814b028a32e2015ccc9026e38b2009c18b1c520544009402182a20564712400b801637cc0a58dee803f04dc0a8815b1c750076002849f0d2d003e2728164801b0fa444e83848017002c0a4815d1939002e06b8ca0800b001c4a2800380160a8c0068003001e125c6f8807f0c060e0c0028539029e0c32009cd871c9212e472140058006003c03f8eb70cd6080437c800b000a003436881f5000e032a007c4470006003c0068013046600741e1853e803b0e0c0334013801a002c00782e7010e0d9c00186d10cd600140fa812d0026198432d838306e2180c574801d12e2034c0428e45198e0234084802705d6357405e8fb0803b31bc69e81291a81004e00680030da219ac002800b03ea2cec00e800b001e0b9c00680030da219ac00281f506ce004c0318473067604b4043801f05d63ec40978bfd0042137c4518b7f070602fc02340218112032a00ec00b001a000c368866b000a07d41b3801300c6007400f82eb0bca066c792401f801a000c368866b000a002c0fa83670026019400782e7010e0642009c00b001a000c368866b000a07d423b847b002600766378d41029234e2009c19d013a0d9c0098e491b0e332c71d84b902b6390c1818e2e802702740098141029232d4641837101f603a2009ccbd0226065c6d3400f801a002c00186d10cd600f4002c5770006111c00288e3004211aa002c00d0016000c33586d1001e125c00288f9003e001c050400f8706000c368800d0016196c300800f002614cc18a801d0bca00ac0cd8bc08057003400185770d1e196c00985fd088e12140398480803b000c32d8601001a1b442bb868f0016003c0098533062a0e9400e813d004b066c244401d801a000c368800b001e004c07f801c80431804022401d8aee1a3c7a2401397aa04045dd400f800a23e4173802480070034005800f002600740028097004211840018f55004b07440548d951b26051c00f40218aee025c0028beb05ce07440548d8f1b2a051400f401d801e00740108201008200d2010cb53003b002c007802d001a007401280e301a200ac078802f1e3607ec2fd807d00420644175402f8016003401580f103ea37f4005800d005603c40fa802d088e119401280d101c60074007823302e238bc0528ccb00fa056c15d8e3b03f611e42ec402b804a03441a3800e804b002c0098367001e003422381f100560dc423080030a6614d40128b43005e01240a38c090d5e293a017c0b31cca0552015c00f003a04ac009800b001a03c40fa801f010e0172012c00300f207d46fe401d8402003a009c02d01260dc40668f45001f003c00e800d0026118407a401396c6003e00e802d001a002c0078a1d0afa0df44bd8ebf09d602bc17585c7176e01dc79284e5006a3aac05a83e300e1003e015800b001e004c00e802d0186003401281f5003e125c06e80db012630541b884e50016034c47d886b12322ce476d81b1120e25cc183817501550096015800b001e007424880250d7a3054272800711f622bc4b989190d8625c2015c02b00160034003807a805700ac248800f003a0034005802f06ce0b9c024402f801600ac0788013004a1be406e80ca8057003c009801d001a002c0fa801f092e2eec5a1800b003a003c009800d03ea007c24b802b000e22142ce80828057111c75c802f1f61007e17381d101523642007c00f06ce0b7c016800b001e0d9c24b800d010e004c00e8637003e30540158e87099a068401d402b803a003c1b38497038604fa00fc01d001e0d9c016800d092e002c31b81f5001a125c5dd8b430016111c60386af003d003e034800d010e004c005802d088e07d40278c07001e1abc00f802b1dca0172007c00b001a0074027804d08c2021c0098105056637dc22385cb0baa02dc15d845d1b7a010c007806c809f002c00681f5020a021c009804f08c22c2c030805f00aa0b8c44285d51dc236f4021800f1a1901860068105001607d404380130566017463d857f02e501764e180ca80ab002c0278461001a041458580c503ea021c00982b3005a017c171888500aa02d468689c3001d015657681d70afe0cd2027c00b001a021c0fa80d3010a311a026c1f5009100f60fa8c0480270344070801308c239aa00fc8851649004e005800d000a00f406880e1003e004c20d81f5061a3adc1b3801d005a111c2328371004e019c026800b03c6079410f8b4305d622142ce80bb1ac60444723404d84b22b7c60a8bf509fe168c12840499aa237e4088810f193a3a1c6c8403d80d2038406880f106e2002c0068eb7000a009c35e801f088e0c8c173808b177e17945ff817e803f004c03e800b01e20dc40068eb7004e108c17380a317e10076005801f007a0124009801d027201f2024c01f020202cc0ce81a300aa0acc073838302a617546de82fe807b02cc2be84eb061a010c04f403b83ea01b44358d7902de364200fc00b009a00b401e837d0706013c16180b3061a2d0c01d803d06fa00b41c1804d009e0b0c0248123047a002c1c180b3061a2d0c1b88027043e007c1754049832e02cc0ce804901cd013e0cb819d000e0124092404d807a) (ReplayFast.packedGroup 6 0xe40188135001d002600189430006010c00580d3026a14443828e59001218fc0184009871e16b2000c03d000e002c0008005800600ba000c003000e034c02c8003000a002c00085a30332001c06985ad00c200440d389470b122b5a002c003020a00040cc8007002600140de8016800b000c003800b0046003c4a340018006001c0698013020a009c5978a470002021400e8009000a006c70a401d8006008c379820b1d190026001800701a6021402c8046800b000c02b80091a362fdc010400180a6001c59780270026000c0038105003217fc2fc8001003a0674002401d8006013c0038105047e01ac429801d1e5a03e42b840018006001c16b800102f6065c0148fab04ba01a413e402983ae066c60a40278006034c08280eb007e349400fc1b3035e0122009c00700ca007c013803d01a600b400181b31152000c4c086c511e239640148c4114ba004a013c0030016251a00fc065005a00f400180d3008604d40d986310e1e09b44c088a880271394006401181de00360648053003218040278c530021002e0288019006a000c00f8003001a01542f98051009a00dc02f865d00b6002c04a8003009a016c02885f310ae001c0768b5c8017000c02a800b08ee11cc026800d006e017c32e805b000e180c27080ed08b2019c01988128017000c006803700be1974026805b0056004c2f980510016138422083991bba231a009c45108a6009a005c04d001a00dc02a805f0be6001c0c6800317ca291c00583a5140100360018037001a019c3cc805f000e004c36788728027000c00f400d80aa00342378473006e004c1ab83f68027004c079403380de00cc031406f83120d4c0c3835e80db13a404c400180de0002035c22d000101a6117800080cf08cc000401b80360002006c3db001900ce019815d029631b2019cc7102b234ea010c021006605140a88cac806732a409b8e188043381c652814b1c150056001893c801b005401040058c0206a45b6400180660014006800701a604d4000400580ce0014032402d800600b2033c0030595019600380618006250a017c029128d00ae0fb802e80430184010802a80c332d471781491c41016e1c2805b018d01660d9802c800b01640024037806e001202dc05b0009017e120800480bb27ac00240558e660012029c49f0009014630b8004809f177c002404d8bb60012016c02d00d501260168862808b00b4191403f805a074201cc02d122d00c6016891a8037179c002401980620012007c0070052001400c801b001e001c02280011a6a3564024802d015a1404082810b0212041c70a8ca91b3204cc0e88e0702d6066c0ca80391c2e35f433c84e9186500660cb801f0036003c0038045003200a40d28e168033139427480df013200fc00c85028037068c022801b003e012e0168143060a181c19180e509d212f452e401f800e005a00dc007002e003c003804500360b3c00f80df01922e04008401f89d2069c69f8d5f020e06646d5401b805a05ac00780450c0e041419182e9003613a40d38d5f029a361200dc0df1691003e0028001000e0124016800f000e0114303810501d6006c027832301be03940cc8181034e029a00dc105091a021400285df05ae291c791801b034e096a007c005005a001c022804d020a003c246808500d606cc565894300523c8c05c8275063624fa007c007009a04140758045009e037c00f803f1c2a00646ac800f032a02d46cc8193021a32a2007c007003e00fc026810501d6011402780df001e0c4200fc007009a041407580450186013c06f82d7148e2f8402580e503ae3a142eb81ab002214443848299023e00a40028e151c0e127c239801e809f00a440d404d800a001c000804985ca0b3a023c2530a210116003803d01a500fe01688eb11d900a6016806b061e23c200cc19d08ee023a00bc01910cd0006002839b0001003637180048003001c00082ce80170b6468980b70d5d00060028001007e322400380171b221b8c0018029030a04145238195006601240988c9d1bfa002c376813708e611bc1d285ff1bd6004400683170dad00fe002803300061b8c01f8df9008702141a0403f80023274019847b0015005e01980070002327408c81131e3e37e46998127002d00ce50a8004805300b40038001193a04140e880eb1b22044c6994001800a001c000802902fa34cc01981050006127c07580810dd900a601680050066001c0008d91020a00a42ef849b093e034c3cc81af0366218c4fc85ea8067001c0008d91020a37e408781151aa234cc014c0b30006214a000c0050dc600140828001142a1e62000c005020a00040148a1500cd0006002802d19fe04140cc8ddf03a205ac1208001178a089c1158dfd1b6637540c18033050e01d46ff85a70b45000600281971aa200046fc810b1a6628540244001832e354408281991bbe0b3414881951af202c40cd8dfb008636cc118803f01360f540008dee80870b3407e80528033001c4788019006a01060038812806b27f40024019859600ec016800500d606b401a830f0dfa0c6c36280511cb2234419385850682076c0428135003100d601e802d000a0d042ef806b035a169c00380350c2e1ccc496848d026a24cc31f829d060a22a4100839503b100f61938004807700141658059000e250a01ac007128d00be4488170802f)) (q (ReplayFast.packedGroup 2 0xc00480010186002c01e801901a6180400681150216005c4a38b6d112a012c6a3400d8012006401e80d300a60004061800b001a2db400780310366067c6cd400f8186180444a8b6d01a6003c083819f1ab5003e6cd861500da0112006c003128e007c30a84e509d20032004c03d0006034c00580090366) (ReplayFast.packedGroup 1 0x600042d3803a800300d40018041000e002c002800d0012000406180530332065c012811707a6019c02e8014801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29872 : (runProg 6 (evenMask 217) (s29872,get4 s29872 0) p29872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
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
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h79 h84 h91 h94 h104 h107 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s29872 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4727,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),Z5580,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1925,(R Z6544 u28 28),Z1925,Z1925⟩,⟨(R u126 Z3202 126),(R (R Z7764 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z293,(R Z4985 u50 50),Z293,Z293⟩,⟨(R Z1128 u94 94),(R (R Z5788 u42 42) u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2236 107),Z6771,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3455⟩,⟨⟨(R u107 (R u79 Z526 79) 107),(R Z5328 u26 26),(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨(R Z1498 u94 94),Z6048,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2454,(R Z6997 u28 28),Z2454,Z2454⟩,Z3754⟩,⟨⟨Z685,(R Z5426 u91 91),Z685,Z685⟩,⟨Z1757,(R Z6288 u116 116),Z1757,Z1757⟩,⟨(R u126 Z2818 126),(R Z7375 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4307 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4799 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5637,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R Z1974 u104 104),Z6592,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z3302 126),(R Z7798 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5053 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R (R Z5855 u50 50) u60 60),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2277 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3527⟩,⟨⟨Z573,(R Z5356 u26 26),Z573,Z573⟩,⟨(R u79 Z1595 79),Z6108,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2504 u104 104),Z7071,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3826⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5459 u91 91),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u107 Z1799 107),(R u58 Z6333 58),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z7461,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4419⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4856,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5691 u60 60),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2052,(R Z6668 u116 116),Z2052,Z2052⟩,⟨Z3341,(R Z7832 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z436,Z5234,Z436,Z436⟩,⟨Z1328,(R u58 Z5894 58),Z1328,Z1328⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z6867 u116 116),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3610⟩,⟨⟨Z598,(R (R (R Z5378 u26 26) u42 42) u117 117),Z598,Z598⟩,⟨(R Z1654 u94 94),Z6168,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2613,(R (R Z7165 u104 104) u116 116),Z2613,Z2613⟩,Z3886⟩,⟨⟨(R u79 Z788 79),(R Z5502 u91 91),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1831,Z6404,Z1831,Z1831⟩,⟨(R (R Z2929 u104 104) u116 116),Z7622,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,Z4523⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4935 u60 60),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1077,(R (R Z5741 u50 50) u60 60),Z1077,Z1077⟩,⟨Z2177,Z6716,Z2177,Z2177⟩,Z3390⟩,⟨⟨Z484,(R (R Z5308 u60 60) u117 117),Z484,Z484⟩,⟨(R u84 Z1438 84),(R Z5992 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2394 126),Z6924,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩,⟨⟨(R u79 Z637 79),(R (R Z5405 u26 26) u50 50),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1706,Z6232,Z1706,Z1706⟩,⟨(R Z2662 u116 116),(R (R Z7285 u104 104) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4191 u26 26)⟩,⟨⟨(R u65 Z847 65),(R Z5538 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6464,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z3055 121),(R Z7737 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4750,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z907,(R Z5584 u60 60),Z907,Z907⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6556 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3231,Z7772,Z3231,Z3231⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5010 u60 60),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1139 7),(R Z5828 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2240 107),(R Z6783 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3470⟩,⟨⟨Z548,(R Z5339 u26 26),Z548,Z548⟩,⟨Z1555,(R u58 (R Z6061 u28 28) 58),Z1555,Z1555⟩,⟨Z2472,(R Z7014 u116 116),Z2472,Z2472⟩,Z3760⟩,⟨⟨Z693,(R Z5430 u91 91),Z693,Z693⟩,⟨Z1761,Z6300,Z1761,Z1761⟩,⟨Z2827,(R Z7391 u104 104),Z2827,Z2827⟩,(R Z4327 u91 91)⟩⟩,⟨⟨⟨Z35,Z4813,Z35,Z35⟩,⟨(R u84 Z1001 84),Z5644,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1986 7),Z6620,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3306 126),(R Z7806 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5198 u26 26) u42 42),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),(R (R Z5862 u50 50) u60 60),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2281,(R Z6851 u104 104),Z2281,Z2281⟩,Z3545⟩,⟨⟨Z581,(R (R Z5361 u26 26) u60 60),Z581,Z581⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6124,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z7075,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3831⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5471 u42 42) u60 60) u91 91),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1819,Z6348,Z1819,Z1819⟩,⟨Z2884,(R Z7472 u116 116),Z2884,Z2884⟩,Z4443⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4881 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5701,Z1032,Z1032⟩,⟨(R u121 Z2115 121),(R Z6680 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,(R (R Z7846 u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R Z5256 u60 60),(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨(R (R Z1339 u94 94) u122 122),(R u58 (R Z5914 u28 28) 58),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2345,(R Z6875 u104 104),Z2345,Z2345⟩,Z3616⟩,⟨⟨Z609,(R (R Z5391 u26 26) u50 50),Z609,Z609⟩,⟨Z1659,Z6184,Z1659,Z1659⟩,⟨Z2632,(R Z7197 u104 104),Z2632,Z2632⟩,(R Z4059 u26 26)⟩,⟨⟨Z796,(R (R Z5506 u60 60) u91 91),Z796,Z796⟩,⟨Z1835,Z6416,Z1835,Z1835⟩,⟨(R u121 Z2956 121),(R Z7643 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4543⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4945 u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5752 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2186 u122 122),(R Z6738 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3422⟩,⟨⟨Z488,(R Z5312 u60 60),Z488,Z488⟩,⟨Z1447,Z6008,Z1447,Z1447⟩,⟨Z2404,Z6931,Z2404,Z2404⟩,Z3672⟩,⟨⟨(R Z650 u69 69),(R (R Z5410 u26 26) u60 60),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1740,(R u58 Z6245 58),Z1740,Z1740⟩,⟨Z2672,Z7299,Z2672,Z2672⟩,Z4251⟩,⟨⟨(R u65 Z854 65),(R (R Z5549 u42 42) u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z6484,Z1888,Z1888⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7742 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4787 u26 26),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,(R (R Z5611 u42 42) u50 50),Z915,Z915⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6568 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3258,(R Z7780 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u7 Z313 7),(R Z5036 u50 50),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1146 7),(R (R Z5833 u60 60) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2269 107),(R Z6788 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3498⟩,⟨⟨Z555,(R Z5345 u26 26),Z555,Z555⟩,⟨Z1564,(R u58 Z6077 58),Z1564,Z1564⟩,⟨(R (R Z2480 u46 46) u64 64),Z7042,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3787⟩,⟨⟨(R Z703 u94 94),(R (R Z5437 u50 50) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,(R Z6312 u28 28),Z1765,Z1765⟩,⟨Z2831,(R (R Z7448 u28 28) u104 104),Z2831,Z2831⟩,(R Z4367 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4832 u50 50),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),(R Z5649 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1993 7),Z6644,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3320,(R Z7813 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),(R Z5208 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5867,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2287,Z6856,Z2287,Z2287⟩,Z3575⟩,⟨⟨Z585,(R (R Z5367 u26 26) u50 50),Z585,Z585⟩,⟨Z1637,Z6136,Z1637,Z1637⟩,⟨(R Z2556 u117 117),(R Z7128 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3866⟩,⟨⟨Z774,(R Z5487 u91 91),Z774,Z774⟩,⟨Z1823,(R Z6364 u28 28),Z1823,Z1823⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7488 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4887 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5705 u60 60),Z1047,Z1047⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6688 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3375⟩,⟨⟨Z473,(R Z5288 u117 117),Z473,Z473⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5956,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u126 Z2380 126),(R Z6881 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3620⟩,⟨⟨(R Z623 u15 15),(R (R Z5397 u26 26) u50 50),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u65 Z1692 65),Z6200,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R (R Z7252 u28 28) u104 104),Z2652,Z2652⟩,Z4075⟩,⟨⟨(R Z810 u72 72),(R Z5515 u50 50),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1846,(R Z6432 u104 104),Z1846,Z1846⟩,⟨(R u121 Z2960 121),Z7657,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4575 u42 42) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4955 u91 91),Z247,Z247⟩,⟨Z1108,(R (R Z5772 u42 42) u60 60),Z1108,Z1108⟩,⟨(R u107 Z2219 107),(R Z6746 u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3434⟩,⟨⟨Z492,(R (R (R Z5317 u26 26) u42 42) u91 91),Z492,Z492⟩,⟨(R (R Z1471 u30 30) u61 61),Z6028,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),Z6973,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3689⟩,⟨⟨Z657,(R (R Z5415 u26 26) u60 60),Z657,Z657⟩,⟨Z1746,Z6260,Z1746,Z1746⟩,⟨(R (R Z2743 u54 54) u61 61),Z7337,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4271 u26 26)⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z5570 u60 60),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1897,Z6500,Z1897,Z1897⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7750 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,(R Z4683 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4794 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R Z5630 u60 60),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1969,Z6580,Z1969,Z1969⟩,⟨(R u126 Z3292 126),(R (R Z7789 u104 104) u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u7 Z336 7),Z5048,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,(R (R Z5848 u60 60) u117 117),Z1184,Z1184⟩,⟨(R u107 Z2273 107),(R Z6840 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3505⟩,⟨⟨Z564,(R (R Z5350 u26 26) u60 60),Z564,Z564⟩,⟨(R Z1577 u15 15),Z6092,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2499,(R Z7051 u116 116),Z2499,Z2499⟩,Z3806⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5442 u91 91),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1790 u43 43),Z6324,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2839,(R Z7456 u104 104),Z2839,Z2839⟩,Z4403⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4842,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5661 u60 60),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2041,(R Z6656 u104 104),Z2041,Z2041⟩,⟨Z3325,(R Z7823 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z422 65),(R Z5221 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5872 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z6860,Z2310,Z2310⟩,Z3594⟩,⟨⟨Z590,(R (R Z5374 u26 26) u42 42),Z590,Z590⟩,⟨Z1641,Z6148,Z1641,Z1641⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7153 u104 104),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3881⟩,⟨⟨(R Z782 u15 15),(R (R Z5498 u50 50) u91 91),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1827,Z6380,Z1827,Z1827⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7566 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,Z4487⟩⟩,⟨⟨⟨Z159,(R Z4896 u60 60),Z159,Z159⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5715 u42 42) u60 60),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2164,(R (R u58 Z6709 58) u116 116),Z2164,Z2164⟩,Z3384⟩,⟨⟨Z480,Z5304,Z480,Z480⟩,⟨(R u84 Z1434 84),Z5976,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2388 126),Z6901,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3645⟩,⟨⟨(R u79 Z629 79),(R (R Z5401 u26 26) u60 60),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1700 65),Z6212,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z7260 u104 104),Z2658,Z2658⟩,(R Z4099 u50 50)⟩,⟨⟨(R u1 Z823 1),Z5520,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6452,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7732 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4627 u50 50)⟩⟩,⟨⟨⟨Z270,Z4966,Z270,Z270⟩,⟨(R Z1123 u94 94),(R (R Z5778 u42 42) u50 50),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2223 107),Z6757,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3445⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R (R (R Z5323 u26 26) u91 91) u117 117),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1490,(R u58 Z6037 58),Z1490,Z1490⟩,⟨(R u107 Z2439 107),(R Z6982 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3735⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5420 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1753,Z6272,Z1753,Z1753⟩,⟨(R u126 Z2812 126),(R (R Z7357 u28 28) u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4291 u26 26) u50 50)⟩,⟨⟨Z897,(R Z5576 u50 50),Z897,Z897⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6524,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3195 126),(R (R Z7759 u28 28) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4703 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4735 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),(R Z5581 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1928,(R Z6548 u28 28),Z1928,Z1928⟩,⟨(R u126 Z3207 126),(R Z7765 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4989 u60 60),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1132 7),(R Z5821 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2237 107),(R Z6774 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3456⟩,⟨⟨(R u107 (R u79 Z532 79) 107),(R (R Z5330 u26 26) u42 42),(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1499,Z6052,Z1499,Z1499⟩,⟨Z2459,Z7003,Z2459,Z2459⟩,Z3756⟩,⟨⟨Z687,(R (R Z5427 u91 91) u117 117),Z687,Z687⟩,⟨Z1758,(R u58 Z6289 58),Z1758,Z1758⟩,⟨(R Z2821 u117 117),(R Z7383 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4311 u26 26)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4800 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),(R (R Z5641 u50 50) u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1976 u104 104),(R Z6596 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z3303 126),Z7799,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z341 7),Z5055,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1206,(R (R (R Z5858 u50 50) u60 60) u117 117),Z1206,Z1206⟩,⟨(R u107 Z2278 107),(R Z6847 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3531⟩,⟨⟨Z574,(R (R Z5357 u26 26) u50 50),Z574,Z574⟩,⟨(R (R Z1601 u87 87) u91 91),Z6112,(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R Z2505 u104 104),(R Z7072 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3827⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5462 u60 60) u91 91),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u107 Z1805 107),Z6340,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),(R Z7463 u104 104),(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,Z4427⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4857 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z5696 u50 50) u60 60),Z1023,Z1023⟩,⟨Z2053,(R u58 Z6669 58),Z2053,Z2053⟩,⟨Z3351,(R (R Z7835 u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z440,Z5239,Z440,Z440⟩,⟨(R (R Z1336 u94 94) u122 122),(R u58 Z5902 58),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2339,(R Z6869 u104 104),Z2339,Z2339⟩,Z3613⟩,⟨⟨Z599,(R (R Z5379 u26 26) u42 42),Z599,Z599⟩,⟨(R Z1655 u94 94),Z6172,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2619,Z7191,Z2619,Z2619⟩,Z4023⟩,⟨⟨(R u79 Z790 79),(R (R Z5503 u91 91) u117 117),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1832,Z6408,Z1832,Z1832⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7625 u104 104) u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,Z4527⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4939 u26 26),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1079,Z5744,Z1079,Z1079⟩,⟨Z2180,Z6732,Z2180,Z2180⟩,Z3413⟩,⟨⟨Z485,(R Z5309 u117 117),Z485,Z485⟩,⟨Z1439,Z5996,Z1439,Z1439⟩,⟨Z2396,Z6925,Z2396,Z2396⟩,Z3666⟩,⟨⟨(R u79 Z638 79),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1712,Z6236,Z1712,Z1712⟩,⟨(R Z2663 u116 116),(R Z7286 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4221⟩,⟨⟨(R u65 Z849 65),(R Z5540 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6468,Z1871,Z1871⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7738 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R Z4651 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4768 u26 26),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,(R Z5586 u60 60),Z908,Z908⟩,⟨(R Z1946 u46 46),(R Z6560 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7774 u116 116),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z5019 u42 42) u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1141 7),Z5829,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2241 107),Z6784,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3471⟩,⟨⟨Z550,(R Z5340 u26 26),Z550,Z550⟩,⟨Z1557,Z6068,Z1557,Z1557⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7029 u104 104) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R Z699 u94 94),(R Z5432 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1762,Z6304,Z1762,Z1762⟩,⟨Z2828,Z7425,Z2828,Z2828⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4822 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),(R Z5645 u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1987 7),Z6628,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3315,(R Z7808 u104 104),Z3315,Z3315⟩⟩,⟨⟨Z387,(R Z5201 u26 26),Z387,Z387⟩,⟨Z1223,(R Z5863 u117 117),Z1223,Z1223⟩,⟨Z2282,Z6852,Z2282,Z2282⟩,Z3546⟩,⟨⟨Z582,(R Z5362 u26 26),Z582,Z582⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6128,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z7077 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3832⟩,⟨⟨Z758,(R Z5481 u91 91),Z758,Z758⟩,⟨Z1820,Z6352,Z1820,Z1820⟩,⟨Z2885,(R Z7480 u104 104),Z2885,Z2885⟩,(R Z4447 u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,(R Z5702 u117 117),Z1038,Z1038⟩,⟨(R u121 Z2117 121),(R (R (R u58 Z6681 58) u104 104) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,(R (R Z7848 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z469,(R Z5266 u60 60),Z469,Z469⟩,⟨(R (R Z1340 u94 94) u122 122),(R u58 Z5918 58),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2346,(R (R Z6876 u104 104) u116 116),Z2346,Z2346⟩,Z3617⟩,⟨⟨Z618,(R Z5394 u26 26),Z618,Z618⟩,⟨(R u1 Z1666 1),Z6188,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z7200 u116 116),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,(R Z4063 u91 91)⟩,⟨⟨Z797,(R Z5507 u91 91),Z797,Z797⟩,⟨Z1836,Z6420,Z1836,Z1836⟩,⟨(R u121 Z2957 121),(R Z7648 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4551⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4950 u26 26) u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5762 u42 42) u50 50),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2187 u122 122),Z6739,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3425⟩,⟨⟨Z489,(R (R Z5313 u26 26) u91 91),Z489,Z489⟩,⟨Z1461,(R Z6012 u104 104),Z1461,Z1461⟩,⟨Z2415,Z6937,Z2415,Z2415⟩,Z3675⟩,⟨⟨Z652,(R (R Z5412 u26 26) u117 117),Z652,Z652⟩,⟨Z1741,Z6248,Z1741,Z1741⟩,⟨Z2735,Z7300,Z2735,Z2735⟩,(R Z4259 u26 26)⟩,⟨⟨(R u65 Z856 65),Z5559,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z6488 u116 116),Z1893,Z1893⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7743 u28 28) u104 104),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4789 u26 26) u42 42),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R Z5615 u42 42) u60 60),Z917,Z917⟩,⟨Z1957,Z6572,Z1957,Z1957⟩,⟨Z3259,Z7781,Z3259,Z3259⟩⟩,⟨⟨(R u7 Z316 7),(R Z5040 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5834 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2270 107),(R Z6791 u116 116),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3500⟩,⟨⟨Z557,(R (R Z5346 u26 26) u50 50),Z557,Z557⟩,⟨Z1566,Z6080,Z1566,Z1566⟩,⟨Z2484,(R Z7043 u28 28),Z2484,Z2484⟩,Z3801⟩,⟨⟨(R Z704 u94 94),(R Z5438 u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1787 u43 43),(R u58 Z6313 58),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2833,(R Z7449 u28 28),Z2833,Z2833⟩,Z4371⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4836 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),(R Z5650 u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1995 7),(R Z6648 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3321,(R Z7815 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R Z5209 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5868 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2288,Z6857,Z2288,Z2288⟩,Z3589⟩,⟨⟨Z586,(R (R Z5369 u26 26) u117 117),Z586,Z586⟩,⟨Z1638,Z6140,Z1638,Z1638⟩,⟨Z2596,(R (R Z7132 u28 28) u104 104),Z2596,Z2596⟩,Z3868⟩,⟨⟨Z777,(R (R Z5492 u60 60) u91 91),Z777,Z777⟩,⟨Z1824,Z6368,Z1824,Z1824⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7526 u28 28) u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4459⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4888,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z5706,Z1049,Z1049⟩,⟨(R u121 (R u107 Z2125 107) 121),(R u58 Z6697 58),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3376⟩,⟨⟨Z476,(R Z5290 u60 60),Z476,Z476⟩,⟨(R u84 Z1431 84),Z5964,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2382 126),(R Z6883 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3641⟩,⟨⟨(R Z625 u15 15),(R Z5398 u26 26),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1694 65),Z6204,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R Z7253 u28 28),Z2655,Z2655⟩,Z4079⟩,⟨⟨Z811,(R Z5517 u117 117),Z811,Z811⟩,⟨Z1848,Z6440,Z1848,Z1848⟩,⟨(R u121 Z2961 121),Z7675,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4579 u42 42)⟩⟩,⟨⟨⟨Z267,(R Z4961 u91 91),Z267,Z267⟩,⟨Z1112,(R (R (R Z5775 u42 42) u50 50) u117 117),Z1112,Z1112⟩,⟨(R u107 Z2220 107),Z6753,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3439⟩,⟨⟨Z493,(R (R Z5319 u26 26) u91 91),Z493,Z493⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R u58 Z6029 58),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R u107 Z2433 107),Z6976,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3691⟩,⟨⟨Z663,(R (R Z5417 u26 26) u60 60),Z663,Z663⟩,⟨Z1749,Z6264,Z1749,Z1749⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),(R Z7338 u104 104),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,(R (R Z4275 u26 26) u42 42)⟩,⟨⟨(R u84 Z891 84),Z5571,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1902,Z6508,Z1902,Z1902⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7752 u28 28) u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4691 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4795 u26 26) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),Z5631,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1971 u104 104),(R Z6584 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z3293 126),Z7791,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5049 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R Z5850 u60 60),Z1196,Z1196⟩,⟨(R u107 Z2274 107),(R Z6841 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3517⟩,⟨⟨(R Z569 u28 28),(R Z5351 u26 26),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1578 u15 15),(R u58 Z6097 58),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2501 u104 104),Z7059,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3808⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5447 u91 91),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1791 u43 43),(R u58 Z6325 58),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2856,Z7457,Z2856,Z2856⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4846,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5666 u42 42) u50 50),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2042,(R u58 Z6657 58),Z2042,Z2042⟩,⟨Z3326,(R (R Z7825 u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),Z5222,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),(R u58 Z5874 58),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z6861 u116 116),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3595⟩,⟨⟨Z593,(R (R Z5375 u26 26) u42 42),Z593,Z593⟩,⟨Z1649,(R (R u58 Z6149 58) u104 104),Z1649,Z1649⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7156 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3882⟩,⟨⟨(R Z783 u15 15),(R (R Z5499 u91 91) u117 117),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1828,Z6392,Z1828,Z1828⟩,⟨(R Z2926 u116 116),(R Z7593 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4495⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4899 u60 60) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5730 u60 60),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2166,(R Z6712 u116 116),Z2166,Z2166⟩,Z3385⟩,⟨⟨Z481,(R Z5305 u60 60),Z481,Z481⟩,⟨(R u84 Z1435 84),Z5980,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2390 126),Z6917,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3647⟩,⟨⟨Z631,(R Z5402 u26 26),Z631,Z631⟩,⟨(R u65 Z1701 65),(R Z6216 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z7261,Z2659,Z2659⟩,Z4103⟩,⟨⟨(R u65 Z840 65),(R Z5526 u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6456 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z3045 121),(R Z7733 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4631⟩⟩,⟨⟨⟨Z290,Z4968,Z290,Z290⟩,⟨(R Z1124 u94 94),(R (R Z5781 u42 42) u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2224 107),(R Z6759 u104 104),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3446⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R (R (R Z5325 u26 26) u60 60) u91 91),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨(R Z1495 u94 94),Z6040,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z6993 u28 28),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,Z3738⟩,⟨⟨Z679,(R Z5423 u91 91),Z679,Z679⟩,⟨Z1754,(R Z6276 u104 104),Z1754,Z1754⟩,⟨(R u126 Z2813 126),Z7364,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4295 u26 26)⟩,⟨⟨Z899,(R Z5577 u117 117),Z899,Z899⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6528 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 Z3197 126),(R (R Z7760 u28 28) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4745 u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R (R Z5582 u60 60) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1931,(R (R u58 (R Z6549 u28 28) 58) u104 104),Z1931,Z1931⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7769,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4990,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1135 7),Z5822,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2238 107),(R Z6777 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3458⟩,⟨⟨Z546,(R Z5333 u26 26),Z546,Z546⟩,⟨Z1553,Z6056,Z1553,Z1553⟩,⟨Z2461,(R Z7004 u104 104),Z2461,Z2461⟩,Z3758⟩,⟨⟨Z689,(R Z5428 u91 91),Z689,Z689⟩,⟨Z1759,Z6292,Z1759,Z1759⟩,⟨Z2825,(R Z7389 u104 104),Z2825,Z2825⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4811 u60 60) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),(R Z5642 u50 50),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1981 7),(R u58 Z6597 58),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3304 126),(R Z7801 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5056 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u20 20),(R (R Z5860 u50 50) u60 60),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2279,Z6848,Z2279,Z2279⟩,Z3533⟩,⟨⟨Z575,(R Z5358 u26 26),Z575,Z575⟩,⟨Z1606,Z6116,Z1606,Z1606⟩,⟨(R Z2506 u104 104),Z7073,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3829⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5463 u91 91),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R u58 Z6341 58) u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R Z7466 u116 116),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,(R Z4431 u42 42)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4862 u42 42) u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R Z5698 u117 117),Z1025,Z1025⟩,⟨Z2055,Z6672,Z2055,Z2055⟩,⟨Z3352,(R (R Z7844 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z462 u42 42),(R Z5245 u60 60),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1337 u94 94) u122 122),(R u58 Z5906 58),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2342,(R Z6872 u116 116),Z2342,Z2342⟩,Z3614⟩,⟨⟨Z605,(R (R (R Z5380 u26 26) u42 42) u60 60),Z605,Z605⟩,⟨(R Z1656 u94 94),Z6176,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2620,(R Z7192 u28 28),Z2620,Z2620⟩,Z4031⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5504 u60 60) u91 91) u117 117),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1833,(R u58 (R Z6409 u28 28) 58),Z1833,Z1833⟩,⟨(R u121 Z2954 121),(R Z7626 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4535⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4940 u26 26),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1082,(R (R Z5748 u60 60) u117 117),Z1082,Z1082⟩,⟨(R Z2183 u122 122),Z6733,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3415⟩,⟨⟨Z486,(R Z5310 u60 60),Z486,Z486⟩,⟨(R u84 Z1440 84),Z6000,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,Z6926,Z2401,Z2401⟩,Z3670⟩,⟨⟨(R u79 Z641 79),(R (R Z5407 u26 26) u50 50),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1736 u42 42) u50 50),Z6240,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R Z2664 u116 116),(R Z7292 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4227⟩,⟨⟨(R u65 Z851 65),Z5541,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6472,Z1879,Z1879⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7740 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4782 u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5596 u60 60),Z909,Z909⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6564 u28 28) u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z7777 u104 104),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z5034 u60 60),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),Z5831,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z6785,Z2242,Z2242⟩,Z3472⟩,⟨⟨Z551,(R (R Z5342 u26 26) u42 42),Z551,Z551⟩,⟨Z1558,Z6072,Z1558,Z1558⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7030 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3763⟩,⟨⟨(R Z701 u94 94),(R Z5435 u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1763,Z6308,Z1763,Z1763⟩,⟨Z2829,(R Z7444 u28 28),Z2829,Z2829⟩,(R (R Z4355 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4824 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),(R Z5647 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1990 7),Z6632,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3318,(R Z7809 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5202 u26 26) u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R (R Z5864 u60 60) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2283,(R Z6854 u116 116),Z2283,Z2283⟩,Z3547⟩,⟨⟨Z583,(R (R Z5363 u26 26) u42 42),Z583,Z583⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6132 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z7080 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩,⟨⟨Z770,(R (R Z5482 u50 50) u91 91),Z770,Z770⟩,⟨Z1821,Z6356,Z1821,Z1821⟩,⟨Z2888,(R (R Z7481 u104 104) u116 116),Z2888,Z2888⟩,Z4451⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4883 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R (R Z5703 u60 60) u117 117),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,(R Z7851 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z470,(R (R Z5271 u42 42) u50 50),Z470,Z470⟩,⟨Z1358,(R u58 Z5930 58),Z1358,Z1358⟩,⟨Z2347,(R Z6877 u104 104),Z2347,Z2347⟩,Z3618⟩,⟨⟨(R Z620 u15 15),(R (R Z5395 u26 26) u60 60),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1672 1),Z6192,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2635 u49 49) u59 59),Z7229,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,Z4067⟩,⟨⟨Z800,(R (R Z5508 u60 60) u91 91),Z800,Z800⟩,⟨Z1837,Z6424,Z1837,Z1837⟩,⟨(R u121 Z2958 121),(R Z7655 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4559 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4952 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z5766 u42 42) u60 60),Z1103,Z1103⟩,⟨(R Z2188 u122 122),Z6741,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3427⟩,⟨⟨Z490,(R (R Z5314 u26 26) u91 91),Z490,Z490⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6020,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R Z2425 u15 15),Z6938,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3677⟩,⟨⟨Z653,(R (R (R Z5413 u26 26) u60 60) u117 117),Z653,Z653⟩,⟨Z1743,Z6252,Z1743,Z1743⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z7305 u116 116),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,(R Z4263 u26 26)⟩,⟨⟨Z859,(R Z5562 u117 117),Z859,Z859⟩,⟨Z1894,Z6492,Z1894,Z1894⟩,⟨(R Z3120 u122 122),(R (R Z7746 u28 28) u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4675 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4792 u26 26),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R Z5628 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1960,Z6576,Z1960,Z1960⟩,⟨Z3260,(R Z7787 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5041,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1149 7),Z5836,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2271 107),(R Z6824 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3501⟩,⟨⟨Z559,(R (R Z5348 u26 26) u117 117),Z559,Z559⟩,⟨Z1571,(R (R u58 Z6081 58) u104 104),Z1571,Z1571⟩,⟨Z2487,Z7044,Z2487,Z2487⟩,Z3803⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5439 u91 91) u117 117),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1788,Z6316,Z1788,Z1788⟩,⟨Z2836,(R (R Z7451 u28 28) u116 116),Z2836,Z2836⟩,Z4379⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),Z5651,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1996 7),Z6652,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3322,(R Z7817 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5218 u91 91) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R Z5869 u60 60) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2294,(R Z6858 u104 104),Z2294,Z2294⟩,Z3591⟩,⟨⟨Z587,(R Z5370 u26 26),Z587,Z587⟩,⟨Z1639,Z6144,Z1639,Z1639⟩,⟨Z2605,(R Z7140 u104 104),Z2605,Z2605⟩,Z3875⟩,⟨⟨(R Z779 u15 15),(R Z5493 u91 91),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1825,Z6372,Z1825,Z1825⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7534 u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4467⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4892 u50 50) u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R Z5707 u60 60),Z1054,Z1054⟩,⟨(R u121 Z2126 121),(R Z6704 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨Z478,(R (R Z5301 u50 50) u60 60),Z478,Z478⟩,⟨Z1432,Z5968,Z1432,Z1432⟩,⟨(R u126 Z2384 126),Z6892,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3642⟩,⟨⟨(R u79 Z626 79),(R (R Z5399 u26 26) u117 117),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u65 Z1695 65),Z6208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,(R (R Z7255 u28 28) u116 116),Z2656,Z2656⟩,(R Z4083 u42 42)⟩,⟨⟨(R u1 Z814 1),Z5518,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1853,(R Z6444 u116 116),Z1853,Z1853⟩,⟨(R u121 Z2962 121),(R (R Z7692 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4587 u42 42)⟩⟩,⟨⟨⟨Z268,(R (R Z4964 u60 60) u91 91),Z268,Z268⟩,⟨Z1114,(R (R Z5776 u42 42) u50 50),Z1114,Z1114⟩,⟨(R u107 Z2221 107),(R Z6754 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3441⟩,⟨⟨Z496,(R (R Z5320 u26 26) u91 91),Z496,Z496⟩,⟨Z1485,Z6032,Z1485,Z1485⟩,⟨(R u107 (R u79 Z2434 79) 107),Z6979,(R u107 (R u79 Z2434 79) 107),(R u107 (R u79 Z2434 79) 107)⟩,Z3696⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5418 u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1750,Z6268,Z1750,Z1750⟩,⟨(R (R Z2745 u49 49) u61 61),(R Z7348 u104 104),(R (R Z2745 u49 49) u61 61),(R (R Z2745 u49 49) u61 61)⟩,(R Z4283 u26 26)⟩,⟨⟨(R u84 Z892 84),(R (R Z5573 u50 50) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6512,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7754 u28 28) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4796 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5632 u50 50),Z943,Z943⟩,⟨(R Z1972 u104 104),(R u58 Z6585 58),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z3294 126),Z7793,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z338 7),Z5050,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,(R Z5852 u60 60),Z1197,Z1197⟩,⟨(R u107 Z2275 107),(R (R Z6843 u28 28) u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3519⟩,⟨⟨(R Z570 u28 28),(R Z5352 u26 26),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1583,Z6100,Z1583,Z1583⟩,⟨(R Z2502 u104 104),Z7060,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3809⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5452 u60 60) u91 91),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u107 Z1793 107),Z6328,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2872 u103 103) u117 117),Z7458,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4847 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5670 u42 42) u60 60),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2044,Z6660,Z2044,Z2044⟩,⟨Z3335,(R Z7826 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z427 65),Z5227,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R u58 Z5886 58),Z1317,Z1317⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z6864 u104 104),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3596⟩,⟨⟨Z594,(R (R (R Z5376 u26 26) u42 42) u50 50),Z594,Z594⟩,⟨Z1652,(R Z6152 u104 104),Z1652,Z1652⟩,⟨(R Z2611 u122 122),(R Z7163 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3884⟩,⟨⟨(R u79 Z785 79),(R Z5500 u91 91),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1829,(R Z6396 u116 116),Z1829,Z1829⟩,⟨(R (R Z2927 u104 104) u116 116),Z7612,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,(R Z4499 u117 117)⟩⟩,⟨⟨⟨Z163,(R Z4901 u60 60),Z163,Z163⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5731,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2171,Z6713,Z2171,Z2171⟩,Z3386⟩,⟨⟨Z482,Z5306,Z482,Z482⟩,⟨Z1436,Z5984,Z1436,Z1436⟩,⟨(R u126 Z2391 126),Z6920,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3649⟩,⟨⟨Z632,(R (R Z5403 u26 26) u50 50),Z632,Z632⟩,⟨(R u65 Z1703 65),Z6224,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u116 116),(R Z7283 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z843 65),Z5534,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u116 116),(R u58 Z6457 58),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z3046 121),(R Z7735 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨Z291,(R Z4977 u60 60),Z291,Z291⟩,⟨(R Z1126 u94 94),(R (R (R Z5784 u42 42) u60 60) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2225 107),(R Z6762 u116 116),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3449⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R Z5326 u26 26) u91 91),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨(R Z1496 u94 94),(R u58 Z6041 58),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u79 Z2443 79),(R Z6995 u28 28),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3739⟩,⟨⟨Z680,(R Z5424 u91 91),Z680,Z680⟩,⟨Z1755,Z6280,Z1755,Z1755⟩,⟨(R u126 Z2815 126),(R Z7365 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4299 u26 26) u117 117)⟩,⟨⟨(R u84 Z901 84),Z5578,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6532,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3198 126),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4711 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4749 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),(R Z5583 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1937,(R (R Z6552 u28 28) u104 104),Z1937,Z1937⟩,⟨Z3211,(R Z7771 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5000 u60 60),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1137 7),(R (R Z5826 u50 50) u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2239 107),Z6782,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3469⟩,⟨⟨Z547,(R (R Z5338 u26 26) u60 60),Z547,Z547⟩,⟨Z1554,Z6060,Z1554,Z1554⟩,⟨Z2463,(R Z7011 u104 104),Z2463,Z2463⟩,Z3759⟩,⟨⟨Z691,(R (R Z5429 u60 60) u91 91),Z691,Z691⟩,⟨Z1760,Z6296,Z1760,Z1760⟩,⟨Z2826,(R (R Z7390 u104 104) u116 116),Z2826,Z2826⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4812 u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z999 84),(R Z5643 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),Z6600,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3305 126),(R Z7803 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5196 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),(R Z5861 u50 50),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2280,Z6849,Z2280,Z2280⟩,Z3534⟩,⟨⟨Z576,(R Z5360 u26 26),Z576,Z576⟩,⟨Z1614,Z6120,Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z7074,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3830⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R (R Z5467 u42 42) u50 50) u91 91),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1818,(R Z6344 u116 116),Z1818,Z1818⟩,⟨Z2878,(R Z7469 u104 104),Z2878,Z2878⟩,Z4439⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4866 u42 42) u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,Z5699,Z1027,Z1027⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R u58 Z6673 58) u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3353,(R Z7845 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z5246,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1338 u122 122),(R u58 Z5910 58),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2344,(R Z6874 u104 104),Z2344,Z2344⟩,Z3615⟩,⟨⟨Z606,(R (R Z5381 u26 26) u42 42),Z606,Z606⟩,⟨(R Z1658 u94 94),Z6180,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2623,Z7193,Z2623,Z2623⟩,Z4047⟩,⟨⟨(R u79 Z794 79),(R (R Z5505 u91 91) u117 117),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1834,(R Z6412 u28 28),Z1834,Z1834⟩,⟨(R u121 Z2955 121),(R Z7632 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z4942 u26 26) u42 42),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1088,(R Z5750 u60 60),Z1088,Z1088⟩,⟨(R Z2185 u122 122),Z6737,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3420⟩,⟨⟨Z487,Z5311,Z487,Z487⟩,⟨(R Z1443 u91 91),Z6004,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2403,(R Z6927 u104 104),Z2403,Z2403⟩,Z3671⟩,⟨⟨Z644,(R (R Z5408 u26 26) u117 117),Z644,Z644⟩,⟨Z1739,Z6244,Z1739,Z1739⟩,⟨Z2665,Z7298,Z2665,Z2665⟩,Z4235⟩,⟨⟨(R u65 Z853 65),(R (R Z5545 u42 42) u50 50),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,(R Z6476 u104 104),Z1885,Z1885⟩,⟨Z3116,(R Z7741 u28 28),Z3116,Z3116⟩,(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4786 u26 26),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z910,(R Z5606 u60 60),Z910,Z910⟩,⟨(R (R Z1949 u46 46) u54 54),(R u58 (R Z6565 u28 28) 58),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7778,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z5035,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5832 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2260,Z6786,Z2260,Z2260⟩,Z3488⟩,⟨⟨Z553,(R Z5344 u26 26),Z553,Z553⟩,⟨Z1560,Z6076,Z1560,Z1560⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7036 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3764⟩,⟨⟨(R Z702 u94 94),(R Z5436 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1764,(R u58 (R Z6309 u28 28) 58),Z1764,Z1764⟩,⟨Z2830,(R Z7445 u28 28),Z2830,Z2830⟩,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),(R (R Z5648 u60 60) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1992 7),(R Z6636 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,(R (R Z7810 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5206 u26 26) u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5866 u60 60),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2284,Z6855,Z2284,Z2284⟩,Z3550⟩,⟨⟨Z584,(R Z5366 u26 26),Z584,Z584⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u58 Z6133 58),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z7109,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3861⟩,⟨⟨Z771,(R Z5483 u91 91),Z771,Z771⟩,⟨Z1822,Z6360,Z1822,Z1822⟩,⟨Z2897,Z7487,Z2897,Z2897⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5704 u117 117),Z1046,Z1046⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R u58 Z6685 58) u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3373,(R Z7852 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z472,(R (R Z5275 u42 42) u60 60),Z472,Z472⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R u58 Z5942 58),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u126 Z2377 126),(R Z6879 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3619⟩,⟨⟨(R Z621 u15 15),(R Z5396 u26 26),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1689 65),(R Z6196 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z7248 u28 28),Z2651,Z2651⟩,Z4071⟩,⟨⟨Z803,Z5513,Z803,Z803⟩,⟨Z1838,Z6428,Z1838,Z1838⟩,⟨(R u121 Z2959 121),Z7656,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4571 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4953 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5768 u42 42) u50 50),Z1105,Z1105⟩,⟨(R u107 Z2217 107),(R Z6743 u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3428⟩,⟨⟨Z491,(R (R Z5315 u26 26) u91 91),Z491,Z491⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z6024 u116 116),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R (R Z2427 u15 15) u43 43),Z6939,(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,Z3679⟩,⟨⟨Z654,(R (R Z5414 u26 26) u117 117),Z654,Z654⟩,⟨Z1744,(R Z6256 u28 28),Z1744,Z1744⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z7334,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,(R Z4267 u26 26)⟩,⟨⟨Z864,Z5565,Z864,Z864⟩,⟨Z1895,(R Z6496 u28 28),Z1895,Z1895⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7749 u28 28) u104 104),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R (R Z4679 u50 50) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4793 u26 26) u50 50),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),Z5629,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1968,(R u58 Z6577 58),Z1968,Z1968⟩,⟨(R u126 Z3291 126),(R Z7788 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5045 u50 50) u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R Z5841 u50 50) u60 60),Z1182,Z1182⟩,⟨(R u107 Z2272 107),(R Z6839 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3503⟩,⟨⟨Z561,(R Z5349 u26 26),Z561,Z561⟩,⟨(R Z1574 u15 15),(R Z6084 u104 104),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2493,(R Z7048 u104 104),Z2493,Z2493⟩,Z3805⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5441 u60 60) u91 91),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1789 u43 43),Z6320,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2837,(R Z7452 u28 28),Z2837,Z2837⟩,Z4391⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4838,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),(R Z5652 u60 60),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1997 7),(R (R u58 Z6653 58) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3324,Z7822,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5220 u60 60) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5871 u60 60) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6859,Z2295,Z2295⟩,Z3593⟩,⟨⟨Z588,(R (R Z5371 u26 26) u60 60),Z588,Z588⟩,⟨Z1640,(R u58 Z6145 58),Z1640,Z1640⟩,⟨(R (R Z2607 u116 116) u122 122),Z7141,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3880⟩,⟨⟨(R Z780 u15 15),(R (R (R Z5497 u50 50) u60 60) u91 91),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1826,Z6376,Z1826,Z1826⟩,⟨Z2913,(R (R Z7559 u104 104) u116 116),Z2913,Z2913⟩,Z4471⟩⟩,⟨⟨⟨Z141,Z4895,Z141,Z141⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5711 u42 42) u50 50),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u121 Z2128 121),Z6708,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨Z479,(R Z5303 u117 117),Z479,Z479⟩,⟨Z1433,Z5972,Z1433,Z1433⟩,⟨(R u126 Z2386 126),Z6894,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3644⟩,⟨⟨(R u79 Z628 79),(R Z5400 u26 26),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1698 65),(R u58 Z6209 58),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,(R Z7256 u28 28),Z2657,Z2657⟩,Z4095⟩,⟨⟨(R u1 Z817 1),(R Z5519 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,Z6448,Z1859,Z1859⟩,⟨(R u121 Z2963 121),(R (R Z7725 u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4623⟩⟩,⟨⟨⟨Z269,(R Z4965 u91 91),Z269,Z269⟩,⟨Z1121,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1121,Z1121⟩,⟨(R u107 Z2222 107),Z6755,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3443⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5321 u26 26) u50 50) u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1487,Z6036,Z1487,Z1487⟩,⟨(R u79 Z2437 79),Z6981,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3733⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5419 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1752,(R u58 Z6269 58),Z1752,Z1752⟩,⟨(R u126 Z2809 126),(R Z7353 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4287 u26 26)⟩,⟨⟨(R u84 Z894 84),(R (R Z5575 u50 50) u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6516 u104 104),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7755 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4797 u26 26) u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z5636 u60 60),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1973 u104 104),Z6588,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z3301 126),(R Z7796 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5052 u60 60) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R Z5854 u50 50),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2276 107),(R Z6844 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3521⟩,⟨⟨(R Z572 u28 28),(R (R Z5353 u26 26) u42 42),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u79 Z1589 79),Z6104,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2503,Z7061,Z2503,Z2503⟩,Z3823⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5456 u91 91),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1794,(R Z6332 u104 104),Z1794,Z1794⟩,⟨(R (R Z2873 u87 87) u117 117),(R Z7459 u116 116),(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,Z4411⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4852,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5685 u60 60),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2047,Z6664,Z2047,Z2047⟩,⟨Z3337,(R Z7828 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),(R Z5231 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R u58 Z5890 58),Z1322,Z1322⟩,⟨(R (R Z2319 u46 46) u61 61),Z6865,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3609⟩,⟨⟨Z597,(R (R Z5377 u26 26) u42 42),Z597,Z597⟩,⟨(R Z1653 u94 94),Z6160,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7164 u104 104),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3885⟩,⟨⟨(R u79 Z787 79),(R (R Z5501 u60 60) u91 91),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1830,Z6400,Z1830,Z1830⟩,⟨(R Z2928 u104 104),(R Z7613 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z4511⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4903 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,(R Z5736 u60 60),Z1076,Z1076⟩,⟨Z2175,Z6715,Z2175,Z2175⟩,Z3388⟩,⟨⟨Z483,(R Z5307 u117 117),Z483,Z483⟩,⟨(R u84 Z1437 84),Z5988,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2393 126),Z6923,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3661⟩,⟨⟨Z635,(R (R (R Z5404 u26 26) u50 50) u117 117),Z635,Z635⟩,⟨(R u65 Z1704 65),(R Z6228 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),(R Z7284 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4111⟩,⟨⟨(R u65 Z845 65),Z5537,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6460,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7736 u28 28) u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4639⟩⟩,⟨⟨⟨Z292,Z4978,Z292,Z292⟩,⟨(R Z1127 u94 94),(R (R Z5786 u42 42) u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2235 107),Z6764,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3451⟩,⟨⟨(R u107 Z523 107),(R Z5327 u26 26),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1497 u94 94),Z6044,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u107 (R u79 Z2446 79) 107),(R (R Z6996 u28 28) u104 104),(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,Z3741⟩,⟨⟨Z683,(R (R Z5425 u50 50) u91 91),Z683,Z683⟩,⟨Z1756,Z6284,Z1756,Z1756⟩,⟨(R u126 Z2816 126),(R Z7372 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4303 u26 26)⟩,⟨⟨(R u84 Z902 84),(R Z5579 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1924,(R Z6536 u28 28),Z1924,Z1924⟩,⟨(R u126 Z3201 126),(R (R Z7762 u28 28) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4719 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29872 ok29872)
