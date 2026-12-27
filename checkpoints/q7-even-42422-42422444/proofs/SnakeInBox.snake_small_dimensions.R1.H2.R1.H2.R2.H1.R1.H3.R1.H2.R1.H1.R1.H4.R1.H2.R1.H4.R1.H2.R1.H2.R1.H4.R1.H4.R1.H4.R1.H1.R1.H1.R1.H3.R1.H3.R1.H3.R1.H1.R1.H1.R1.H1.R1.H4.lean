import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34398 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900819990092513334) (lf 108862389141536) (lf 155653)) (node (lf 8338730055520019054755) (lf 1116998271174115392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 12885426234) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121147479) (lf 1130507970007253012) (lf 8121147479) (lf 8121147479))) (node (node (lf 7379382255801213173892) (lf 16107044871) (lf 130855172161606) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 1026915279751823404) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 15033958464) (lf 5839151123) (lf 5839151123)) (node (lf 3326217) (lf 1130534359494672422) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 119857237655576) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 9150404814656219037748) (lf 3691421747) (lf 3691421747)) (node (lf 2105569) (lf 125358687682646) (lf 2105569) (lf 2105569)) (node (lf 3350935) (lf 666607518621007880) (lf 3350935) (lf 3350935))) (node (node (lf 85772310036618) (lf 8855401009271242670104) (lf 85772310036618) (lf 85772310036618)) (node (lf 12886466742) (lf 864791188308705334) (lf 12886466742) (lf 12886466742)) (node (lf 1630363545429098538) (lf 15033417834) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506553) (lf 792710507210866700) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335431) (lf 100064887291958) (lf 792723701350400036) (lf 1335431)) (node (lf 15369347237) (lf 16107405424) (lf 15369347237) (lf 15369347237)) (node (lf 1646789) (lf 109959619084346) (lf 1646789) (lf 1646789)) (node (lf 206716307161192) (lf 1130512368188047382) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6346382602072256233604) (lf 14630838378) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 9150485875051465343020) (lf 1433647) (lf 1433647)) (node (lf 16577716439) (lf 1080987068757049408) (lf 16577716439) (lf 16577716439)) (node (lf 3293463) (lf 1130512369932877872) (lf 3293463) (lf 3293463))) (node (node (lf 99516339626117) (lf 774702707247513624) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387137825643986964) (lf 1008911881727377460) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1876069) (lf 16107962480) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 720650714149552136) (lf 3342667) (lf 3342667))) (node (node (lf 846764701413228684) (lf 9150666008041444212760) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1153027620096835744) (lf 1008911881861595190) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 132507192058063) (lf 1080990362862747750) (lf 132507192058063) (lf 132507192058063)) (node (lf 10201653272) (lf 91269397528596) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 2483200005) (lf 136348770959418) (lf 7453376409769309945894) (lf 2483200005)) (node (lf 12282355879) (lf 136349911810154) (lf 12282355879) (lf 12282355879)) (node (lf 6375989323) (lf 126458467762234) (lf 6375989323) (lf 6375989323)) (node (lf 1153058959936815292) (lf 137999044902938) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1433739) (lf 1080989263955099748) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 963864886713696300) (lf 12819226795) (lf 12819226795)) (node (lf 16711753881) (lf 125357748158536) (lf 16711753881) (lf 16711753881)) (node (lf 3162407) (lf 1130511271360757822) (lf 3162407) (lf 3162407))) (node (node (lf 118209782161559) (lf 10201022488) (lf 118209782161559) (lf 118209782161559)) (node (lf 855784546461073558) (lf 14631206964) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 61029942616103) (lf 16107159664) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457381) (lf 107761266884616) (lf 3457381) (lf 3457381))) (node (node (lf 10625612834976808763408) (lf 1026919681556774964) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8338874188302428700867) (lf 15033876534) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175194289) (lf 1103490769484300296) (lf 16175194289) (lf 16175194289)) (node (lf 14631010443) (lf 7010528442413815775254) (lf 14631010443) (lf 14631010443)))) (node (node (node (lf 319495) (lf 1026930675263766600) (lf 8781541985277836836906) (lf 319495)) (node (lf 32438747504683) (lf 7084369473998944649260) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174932169) (lf 131948912394298) (lf 16174932169) (lf 16174932169)) (node (lf 3219847) (lf 1103489671851704356) (lf 3219847) (lf 3219847))) (node (node (lf 1187981) (lf 131950724382826) (lf 1187981) (lf 1187981)) (node (lf 11879702701) (lf 8855473077860397006892) (lf 11879702701) (lf 11879702701)) (node (lf 1576329145188204574) (lf 8486529204579442917448) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3375413) (lf 138002266128458) (lf 3375413) (lf 3375413))) (node (node (lf 84122774184073) (lf 981894680130682904) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 1080987067951743028) (lf 12685058205) (lf 12685058205)) (node (lf 62129454243941) (lf 125358956167268) (lf 62129454243941) (lf 62129454243941)) (node (lf 3285391) (lf 81373255860236) (lf 3285391) (lf 3285391))) (node (node (lf 1008911880453062800) (lf 105563585773626) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687899719) (lf 119858982273078) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 1103489670241091596) (lf 2023651) (lf 2023651)) (node (lf 94566456066055) (lf 7010510430214329516058) (lf 94566456066055) (lf 94566456066055))))) (node (node (node (node (lf 286731) (lf 119858982379574) (lf 7453376406470775062560) (lf 286731)) (node (lf 55528894341157) (lf 123158725361736) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1026926274868150330) (lf 1646665) (lf 1646665)) (node (lf 8523800631) (lf 134700107366420) (lf 8523800631) (lf 8523800631))) (node (node (lf 352267) (lf 16643981323) (lf 7305793463174249873470) (lf 352267)) (node (lf 95119232770189) (lf 94566456180780) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 131954281152576) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 1130507971483648042) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 85772108382232) (lf 14161240211) (lf 14161240211)) (node (lf 3691405331) (lf 12080070708) (lf 3691405331) (lf 3691405331)) (node (lf 6913040483) (lf 136353804124246) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 7010438362724686807048) (lf 3522881) (lf 3522881))) (node (node (lf 88521223397525) (lf 1026943870544150552) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 119858981716022) (lf 1581121) (lf 1581121)) (node (lf 15906676909) (lf 9150621013826612281444) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 130851279847436) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 117656804573242) (lf 999889284209819684) (lf 1597579)) (node (lf 125906229502117) (lf 1080981568782991446) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 15301640250) (lf 1663051) (lf 1663051)) (node (lf 17249018103) (lf 1130491477735243802) (lf 17249018103) (lf 17249018103))) (node (node (lf 774704907278172292) (lf 14630838398) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 15033794604) (lf 7449485359) (lf 7449485359)) (node (lf 118211661586583) (lf 9150611986836148224064) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195163) (lf 1130534360165761072) (lf 3195163) (lf 3195163))) (node (node (lf 810731505810817156) (lf 8855247886883911794712) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098981675319574692) (lf 8855301945472603127860) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1603338648727339044) (lf 15301689444) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3539285) (lf 6272640657369000624136) (lf 3539285) (lf 3539285))) (node (node (lf 2214846487) (lf 819749700650844204) (lf 2214846487) (lf 2214846487)) (node (lf 5570601027) (lf 8855301946572114755638) (lf 5570601027) (lf 5570601027)) (node (lf 1080995317645164718) (lf 136347898544234) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1026904286984699928) (lf 108861583835156) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 10000343173) (lf 12886007872) (lf 792726999885283370) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 136349911859320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 14630764602) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563509310) (lf 16442982432) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1695919) (lf 1117018061242564708) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 1080983768879988780) (lf 16040583343) (lf 16040583343)) (node (lf 136353804779672) (lf 136352864600136) (lf 136353804779672) (lf 136353804779672)) (node (lf 3309863) (lf 138001460822078) (lf 3309863) (lf 3309863))) (node (node (lf 7896026202252887867526) (lf 1080947480969297944) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107989974220062870) (lf 12080463924) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 108203214782563847118798886) (lf 119861129592918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 130851011411976) (lf 3408231) (lf 3408231))) (node (node (lf 1297071879269580816) (lf 1116991674104348724) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 6778560517) (lf 131953610063926) (lf 6778560517) (lf 6778560517)) (node (lf 974947) (lf 134699302060040) (lf 974947) (lf 974947)) (node (lf 864785695783780396) (lf 108861718052886) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1368199) (lf 1117002668079775816) (lf 130853695766576) (lf 1368199)) (node (lf 58827831861283) (lf 981884785868062764) (lf 58827831861283) (lf 58827831861283)) (node (lf 16174882961) (lf 131949851967546) (lf 16174882961) (lf 16174882961)) (node (lf 3293443) (lf 1130496976098770982) (lf 3293443) (lf 3293443))) (node (node (lf 11879587985) (lf 1117024658312331376) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 94566456573996) (lf 132504104607919) (lf 132504104607919)) (node (lf 123710025162959) (lf 1026930674659786824) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522869) (lf 134706147213416) (lf 3522869) (lf 3522869))) (node (node (lf 10268893321) (lf 117657945423896) (lf 10268893321) (lf 10268893321)) (node (lf 35738356244535) (lf 9150611980239078457396) (lf 35738356244535) (lf 35738356244535)) (node (lf 62129454243913) (lf 126458467958886) (lf 62129454243913) (lf 62129454243913)) (node (lf 3441009) (lf 7305631306099873546252) (lf 3441009) (lf 3441009))) (node (node (lf 2885984291) (lf 14631010362) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 1026920777712959542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056403) (lf 1130525561656688652) (lf 2056403) (lf 2056403)) (node (lf 12080021515) (lf 130852219371546) (lf 12080021515) (lf 12080021515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927978913873974) (lf 999887085186564128) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 1117002669220626504) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 1116998268757737530) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 1130491477466808342) (lf 16712130791) (lf 16712130791))) (node (node (lf 1400971) (lf 1035945568885194759) (lf 909831585313407038) (lf 1400971)) (node (lf 130304007577741) (lf 8412580083304722071596) (lf 130304007577741) (lf 130304007577741)) (node (lf 565269) (lf 963875880487796800) (lf 565269) (lf 565269)) (node (lf 3293455) (lf 1130514568553513002) (lf 3293455) (lf 3293455))) (node (node (lf 3556974613) (lf 6715389545532692463640) (lf 3556974613) (lf 3556974613)) (node (lf 12148170915) (lf 1035926877187293236) (lf 12148170915) (lf 12148170915)) (node (lf 7181459523) (lf 15436824678) (lf 7181459523) (lf 7181459523)) (node (lf 3227975) (lf 8781325793804024987656) (lf 3227975) (lf 3227975))) (node (node (lf 103914386186389) (lf 8855464059666025971736) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 100062672142390) (lf 175926222913568) (lf 175926222913568)) (node (lf 69826572574827) (lf 125352782151780) (lf 69826572574827) (lf 69826572574827)) (node (lf 3441023) (lf 7305586274501646270484) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7158066364012550996100) (lf 125351036928007) (lf 96768163708966) (lf 7158066364012550996100)) (node (lf 1368103) (lf 14631010430) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 16643981370) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056429) (lf 1130500273828397082) (lf 2056429) (lf 2056429))) (node (node (lf 385055) (lf 125359359090788) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 131952938975276) (lf 4228243495) (lf 4228243495)) (node (lf 16711950551) (lf 1035933475868033088) (lf 16711950551) (lf 16711950551)) (node (lf 3326235) (lf 16443293766) (lf 3326235) (lf 3326235))) (node (node (lf 30238247673875) (lf 7084369463003828371480) (lf 30238247673875) (lf 30238247673875)) (node (lf 1098981675319459988) (lf 981894682009731124) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 125909316706469) (lf 15435907174) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244383) (lf 7453232278088559411208) (lf 3244383) (lf 3244383))) (node (node (lf 4228112411) (lf 1035922482765021228) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 8412616117599299239990) (lf 13624713411) (lf 13624713411)) (node (lf 1974385) (lf 1130485978969063432) (lf 1974385) (lf 1974385)) (node (lf 83571944439832) (lf 1071938082557460500) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 11074117765) (lf 1035933476740448320) (lf 122057199960106) (lf 11074117765)) (node (lf 11879620745) (lf 98967589650476) (lf 11879620745) (lf 11879620745)) (node (lf 1958095) (lf 1035953265466703930) (lf 1958095) (lf 1958095)) (node (lf 17249018049) (lf 1130514567882424352) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731789) (lf 1080990363466727526) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446959) (lf 1080987067414872108) (lf 62126769446959) (lf 62126769446959)) (node (lf 1126021967331868874) (lf 1026940575230492744) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260715) (lf 134703328591940) (lf 3260715) (lf 3260715))) (node (node (lf 18143619768341) (lf 7896071238244798824472) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629418) (lf 8412679166894570913844) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131407143297191) (lf 8486529212276024311894) (lf 131407143297191) (lf 131407143297191)) (node (lf 3228009) (lf 855758702970912776) (lf 3228009) (lf 3228009))) (node (node (lf 106113677893777) (lf 12215091254) (lf 106113677893777) (lf 106113677893777)) (node (lf 109964384813188) (lf 8486466144289054965814) (lf 109964384813188) (lf 109964384813188)) (node (lf 679987) (lf 1130488178260787212) (lf 679987) (lf 679987)) (node (lf 119858310512647) (lf 855766399552307222) (lf 119858310512647) (lf 119858310512647)))) (node (node (node (lf 79791760533807327459983364) (lf 1785995) (lf 111063425695806) (lf 79791760533807327459983364)) (node (lf 783720904639398026) (lf 8855256905078282829868) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 131955221397648) (lf 981894682815037504) (lf 131955221397648) (lf 131955221397648)) (node (lf 3514795) (lf 1130507971215212582) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 774704908015599640) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 819754092120686644) (lf 132504104607917) (lf 132504104607917)) (node (lf 123160269373646) (lf 1035937873914544200) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506487) (lf 7305541231908302716936) (lf 3506487) (lf 3506487))) (node (node (lf 10805780617) (lf 126454038577176) (lf 10805780617) (lf 10805780617)) (node (lf 35738356211743) (lf 9150620987438333214772) (lf 35738356211743) (lf 35738356211743)) (node (lf 66527500738633) (lf 1035953273654001764) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 7010501415318493364236) (lf 3359091) (lf 3359091))) (node (node (lf 11476967587) (lf 10469851194) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 1035927976967716918) (lf 118211393167559) (lf 118211393167559)) (node (lf 1728691) (lf 1130485979774369812) (lf 1728691) (lf 1728691)) (node (lf 1026919677798285323) (lf 8781559990880253329434) (lf 1026919677798285323) (lf 1026919677798285323))))) (node (node (node (node (lf 1335429) (lf 1080963975187660854) (lf 7010528450110397169700) (lf 1335429)) (node (lf 125905692565667) (lf 1835164) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1026930672914726970) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781943) (lf 16442900502) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206973497100812292) (lf 15034171531) (lf 999910174930747466) (lf 1206973497100812292)) (node (lf 8707655931444491223180) (lf 109962706092076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104422856248672278) (lf 119859653197888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162391) (lf 1130534359763107882) (lf 3162391) (lf 3162391))) (node (node (lf 99516339626131) (lf 8486276976612030644248) (lf 99516339626131) (lf 99516339626131)) (node (lf 819754100241744018) (lf 7379562419573154644020) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15369789603) (lf 1785982) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 6125039683181291503624) (lf 3457353) (lf 3457353))) (node (node (lf 103914654638221) (lf 1035911485635477528) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231151792) (lf 7379562420672666271798) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 69826438324303) (lf 1080990361923174502) (lf 69826438324303) (lf 69826438324303)) (node (lf 85772108652568) (lf 87970862596116) (lf 85772108652568) (lf 85772108652568)))) (node (node (node (lf 2483101701) (lf 9329000506) (lf 111061815083046) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 1080989265364385892) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119860392116362) (lf 1080981565829988410) (lf 119860392116362) (lf 119860392116362)) (node (lf 2105533) (lf 1130511268944838682) (lf 2105533) (lf 2105533))) (node (node (lf 1187979) (lf 136354475368568) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 8412679162496524402732) (lf 11879702695) (lf 11879702695)) (node (lf 16711868569) (lf 1116998269160849472) (lf 16711868569) (lf 16711868569)) (node (lf 3277089) (lf 2007144) (lf 3277089) (lf 3277089))) (node (node (lf 84022336846697872777953286) (lf 8855256894083166552088) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 8855337974269622157364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003074083391570215076) (lf 16107044970) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 7305676339897124077576) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 864790094971142196) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 9150485880549023481910) (lf 14161600707) (lf 14161600707)) (node (lf 202317723713584) (lf 16442785800) (lf 202317723713584) (lf 202317723713584)) (node (lf 98966516621364) (lf 90170020102166) (lf 98966516621364) (lf 98966516621364)))) (node (node (node (lf 13221798021) (lf 105562445430848) (lf 7453340383171314171946) (lf 13221798021)) (node (lf 11141415048) (lf 8855247897879028072492) (lf 11141415048) (lf 11141415048)) (node (lf 14966972615) (lf 125352782102586) (lf 14966972615) (lf 14966972615)) (node (lf 1157561459784024256) (lf 1130496975964553252) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 3288604689) (lf 126452897923174) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446929) (lf 8855464070661142249516) (lf 62126769446929) (lf 62126769446929)) (node (lf 1826911) (lf 1026943873765376072) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 138001997692998) (lf 3211569) (lf 3211569))) (node (node (lf 1261025489527685140) (lf 864774698452910104) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953559221) (lf 1026940573888315444) (lf 12953559221) (lf 12953559221)) (node (lf 1071983720075411622) (lf 1035945570495938646) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391851) (lf 8781541966586139164680) (lf 3391851) (lf 3391851))) (node (node (lf 123708011454609) (lf 1026920781068402742) (lf 123708011454609) (lf 123708011454609)) (node (lf 125357748953220) (lf 123159933534262) (lf 125357748953220) (lf 125357748953220)) (node (lf 2007267) (lf 1130500272888872972) (lf 2007267) (lf 2007267)) (node (lf 94565113888779) (lf 909809595080851478) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 10268778629) (lf 15301640203) (lf 108864805060676) (lf 10268778629)) (node (lf 1417261) (lf 900814488306401324) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 8855337980866691924032) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 1130514568285077542) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 864776900563173400) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 7896026217641687826484) (lf 16174686353) (lf 16174686353)) (node (lf 17248821471) (lf 9150666034429723279432) (lf 17248821471) (lf 17248821471)) (node (lf 3440955) (lf 81372987424776) (lf 3440955) (lf 3440955))) (node (node (lf 1270031589404983306) (lf 10201579544) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 69823216705591) (lf 98964503085108) (lf 69823216705591) (lf 69823216705591)) (node (lf 13282196222757368004680) (lf 126458870448230) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408249) (lf 7010528436916257636364) (lf 3408249) (lf 3408249))) (node (node (lf 12013854883) (lf 1026926278626541632) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 100064014712886) (lf 127007486173379) (lf 127007486173379)) (node (lf 2007221) (lf 1130496974890811412) (lf 2007221) (lf 2007221)) (node (lf 98965375664180) (lf 7305658338692754096160) (lf 98965375664180) (lf 98965375664180)))))) (node (node (node (node (node (lf 286725) (lf 12214919222) (lf 122056528871456) (lf 286725)) (node (lf 1351717) (lf 105563586281536) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 963875879145439290) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121147447) (lf 1130512368053829652) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 16107266160) (lf 13556842570) (lf 1138699)) (node (lf 1351106279510409228) (lf 1035922479140782124) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698602707) (lf 125357211287616) (lf 14698602707) (lf 14698602707)) (node (lf 3178765) (lf 1130500274902138922) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 123155772538904) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 819754096684089396) (lf 3959857203) (lf 3959857203)) (node (lf 1843361) (lf 126458199326806) (lf 1843361) (lf 1843361)) (node (lf 3375425) (lf 8781316786604770230280) (lf 3375425) (lf 3375425))) (node (node (lf 119857237680266) (lf 963853891597418520) (lf 119857237680266) (lf 119857237680266)) (node (lf 12886466734) (lf 900819985864540214) (lf 12886466734) (lf 12886466734)) (node (lf 1630361895557480490) (lf 131956428750960) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539321) (lf 104463000387596) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597575) (lf 105562444922938) (lf 104464611000356) (lf 1597575)) (node (lf 12148056197) (lf 16644276344) (lf 12148056197) (lf 12148056197)) (node (lf 13490495625) (lf 14362001466) (lf 13490495625) (lf 13490495625)) (node (lf 206716307161192) (lf 1130514567211335702) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 702640716170477700) (lf 14630871146) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 900814491930394668) (lf 3288719403) (lf 3288719403)) (node (lf 14967038103) (lf 8486529200181396406336) (lf 14967038103) (lf 14967038103)) (node (lf 3326231) (lf 1130514568956166192) (lf 3326231) (lf 3326231))) (node (node (lf 6641530511650192507012) (lf 98966247473176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347742228) (lf 8412580087702768582708) (lf 169328347742228) (lf 169328347742228)) (node (lf 57731139264549) (lf 16644833400) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391829) (lf 8781370829800298774536) (lf 3391829) (lf 3391829))) (node (node (lf 846763051944411276) (lf 1080947481909264408) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 8412580088802280210486) (lf 1597507) (lf 1597507)) (node (lf 132507192058031) (lf 1117019159881777254) (lf 132507192058031) (lf 132507192058031)) (node (lf 10200743947) (lf 93468420816916) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 4630683653) (lf 9060728890) (lf 8781559997477323096102) (lf 4630683653)) (node (lf 15503581351) (lf 10470015082) (lf 15503581351) (lf 15503581351)) (node (lf 7449731147) (lf 14630600762) (lf 7449731147) (lf 7449731147)) (node (lf 69826438225983) (lf 1130534358689366042) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695883) (lf 1080989262411497483) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 123159933452332) (lf 16040452267) (lf 16040452267)) (node (lf 136354475983048) (lf 126457259802696) (lf 136354475983048) (lf 136354475983048)) (node (lf 3211559) (lf 1130512370872401982) (lf 3211559) (lf 3211559))) (node (node (lf 118209782145171) (lf 963853888912834584) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 15033860148) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 57731273252903) (lf 16644030584) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506533) (lf 108860778528776) (lf 3506533) (lf 3506533))) (node (node (lf 1297054836638023696) (lf 1035926880811532340) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1613893) (lf 125356540198966) (lf 1613893) (lf 1613893)) (node (lf 16175177905) (lf 1130512367248523272) (lf 16175177905) (lf 16175177905)) (node (lf 136349911933048) (lf 96767089967126) (lf 136349911933048) (lf 136349911933048)))) (node (node (node (lf 581639) (lf 1035937874518523976) (lf 104465416306736) (lf 581639)) (node (lf 58827831877675) (lf 7379517379178834346028) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079631) (lf 136347495776314) (lf 16175079631) (lf 16175079631)) (node (lf 3227907) (lf 1130525563267301412) (lf 3227907) (lf 3227907))) (node (node (lf 10805715081) (lf 136348770959466) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 1035922480751755308) (lf 132503030849709) (lf 132503030849709)) (node (lf 12913288357382309134366) (lf 1026930673317609544) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3391797) (lf 1130534361910591562) (lf 3391797) (lf 3391797))) (node (node (lf 10268893333) (lf 8412616101106624823320) (lf 10268893333) (lf 10268893333)) (node (lf 12684992669) (lf 123157382938676) (lf 12684992669) (lf 12684992669)) (node (lf 66527500755045) (lf 125358956331108) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309935) (lf 5903633720499123699724) (lf 3309935) (lf 3309935))) (node (node (lf 1008911880453030032) (lf 109961632350266) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 56630687948871) (lf 1026943872557416502) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023635) (lf 1103490769752735756) (lf 2023635) (lf 2023635)) (node (lf 94567329153068) (lf 8781415875692177211418) (lf 94567329153068) (lf 94567329153068))))) (node (node (node (node (lf 286739) (lf 1026920777309929479) (lf 8191246169420499304480) (lf 286739)) (node (lf 55528894275589) (lf 1026930676673052744) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259987013) (lf 1035933474257109050) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798679) (lf 137998642249748) (lf 7986798679) (lf 7986798679))) (node (node (lf 614411) (lf 16644137080) (lf 882809987549134910) (lf 614411)) (node (lf 97318390243469) (lf 7379562415175108132908) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 136352327729216) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 1103489672254357546) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 1080949682677350424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 963869282075623476) (lf 3959840803) (lf 3959840803)) (node (lf 7181475939) (lf 14362329174) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 7305586267904576503816) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397517) (lf 1080987066072694808) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 123157516599350) (lf 35738356162593) (lf 35738356162593)) (node (lf 131957302001836) (lf 1035953267077333092) (lf 131957302001836) (lf 131957302001836)) (node (lf 3359103) (lf 891789699013197836) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 14630838330) (lf 93469628776486) (lf 1335443)) (node (lf 125905692565637) (lf 15034171548) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486230763019452426) (lf 15435874362) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 140754200477940) (lf 1130493676758532122) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 253969) (lf 14630871166) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 125355869110316) (lf 3154468903) (lf 3154468903)) (node (lf 122609976533143) (lf 1026926276613275712) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 16443228222) (lf 3244315) (lf 3244315))) (node (node (lf 810733704834072708) (lf 9150395792063801491480) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098981675319574676) (lf 9150449850652492824628) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1603336999258325028) (lf 131956697071716) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 91268592222216) (lf 3359063) (lf 3359063))) (node (node (lf 4228128799) (lf 900814493943660588) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 9150449851752004452406) (lf 5033746499) (lf 5033746499)) (node (lf 131957436039342) (lf 1117024657439916144) (lf 131957436039342) (lf 131957436039342)) (node (lf 1035911486239457304) (lf 122055723565076) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 11074084997) (lf 119859653468224) (lf 104465013653546) (lf 11074084997)) (node (lf 11879637157) (lf 6715425585324827770924) (lf 11879637157) (lf 11879637157)) (node (lf 1695947) (lf 125359358771258) (lf 1695947) (lf 1695947)) (node (lf 1720444884026638398) (lf 16845635616) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 927837190414745734) (lf 125353654730852) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 8781505959783715651750) (lf 119858311184428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136354475868312) (lf 13422805064) (lf 136354475868312) (lf 136354475868312)) (node (lf 3162411) (lf 1103512763341062206) (lf 3162411) (lf 3162411))) (node (node (lf 963870386017198214) (lf 1116976278525132824) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653868811560468630) (lf 131953475846196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214755541699262988326) (lf 1080983771698561110) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424615) (lf 7231979435594699227144) (lf 3424615) (lf 3424615))) (node (node (lf 88521223381137) (lf 98966516514868) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907571876035) (lf 136351656640566) (lf 125907571876035) (lf 125907571876035)) (node (lf 974899) (lf 137997836943368) (lf 974899) (lf 974899)) (node (lf 11543830572) (lf 122055857782806) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1630343) (lf 109960223506504) (lf 891809490222497840) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 8412535047308448284716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16175079569) (lf 136347898544186) (lf 16175079569) (lf 16175079569)) (node (lf 3318163) (lf 1130500274633703462) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 131950724497520) (lf 1319057) (lf 1319057)) (node (lf 12953460909) (lf 9150666019036560490540) (lf 12953460909) (lf 12953460909)) (node (lf 122610245099727) (lf 1035937872572366920) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359031) (lf 138004682096744) (lf 3359031) (lf 3359031))) (node (node (lf 88520954912905) (lf 14630977560) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356244527) (lf 1026919679543509044) (lf 35738356244527) (lf 35738356244527)) (node (lf 66527500755017) (lf 131956025983082) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457393) (lf 7453205258689818394636) (lf 3457393) (lf 3457393))) (node (node (lf 3422855203) (lf 15033663546) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768159698950) (lf 8855464076158700388406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056371) (lf 134699570495500) (lf 2056371) (lf 2056371)) (node (lf 12080734260) (lf 7305766421785276301338) (lf 12080734260) (lf 12080734260))))) (node (node (node (node (lf 1106053) (lf 1035927979182309430) (lf 1071944679627227168) (lf 1106053)) (node (lf 12148056227) (lf 109961632792648) (lf 12148056227) (lf 12148056227)) (node (lf 1477237857281687620) (lf 105561572507706) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16712130775) (lf 1130494776001740822) (lf 16712130775) (lf 16712130775))) (node (node (lf 1663115) (lf 1035945568885194763) (lf 1071961172301643838) (lf 1663115)) (node (lf 130303739076749) (lf 864785693569187884) (lf 130303739076749) (lf 130303739076749)) (node (lf 186922480205844) (lf 8855401031261475225664) (lf 186922480205844) (lf 186922480205844)) (node (lf 3326223) (lf 1130525563669954602) (lf 3326223) (lf 3326223))) (node (node (lf 10182836929063844724740) (lf 94568200896536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 1080962874132086836) (lf 12148170899) (lf 12148170899)) (node (lf 7181459491) (lf 1785962) (lf 7181459491) (lf 7181459491)) (node (lf 3260743) (lf 6125012661583527231496) (lf 3260743) (lf 3260743))) (node (node (lf 103914386186381) (lf 9150611964845915668504) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691323553) (lf 1080963973643714614) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929871) (lf 9150666049822886068324) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473791) (lf 675621314945531924) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1089541) (lf 125351036928011) (lf 104464745218086) (lf 1089541)) (node (lf 56628540203047) (lf 126458870857830) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 1032250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056381) (lf 16442933274) (lf 2056381) (lf 2056381))) (node (node (lf 647199) (lf 126458870718566) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 15101255833) (lf 1080969471202246720) (lf 15101255833) (lf 15101255833)) (node (lf 3178785) (lf 16845946950) (lf 3178785) (lf 3178785))) (node (node (lf 30238650343447) (lf 100065759117336) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 1008916279773954100) (lf 1499191) (lf 1499191)) (node (lf 1099008066820260036) (lf 131956831289446) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277151) (lf 8781397851398063046664) (lf 3277151) (lf 3277151))) (node (node (lf 6375596059) (lf 1080958479038808108) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 8486403093894271664182) (lf 14161584323) (lf 14161584323)) (node (lf 62129856913457) (lf 1130494775062216712) (lf 62129856913457) (lf 62129856913457)) (node (lf 98966515908615) (lf 87970996813846) (lf 98966515908615) (lf 98966515908615)))) (node (node (node (lf 13221601413) (lf 105562445267008) (lf 11409358890) (lf 13221601413)) (node (lf 96768164659336) (lf 7896017206044386557996) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893198023) (lf 125351439925306) (lf 13893198023) (lf 13893198023)) (node (lf 17248952545) (lf 1130525562998865952) (lf 17248952545) (lf 17248952545))) (node (node (lf 3288473613) (lf 1080990363735162982) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 123156846067756) (lf 35737416605713) (lf 35737416605713)) (node (lf 1126021967331868826) (lf 1035947774485250120) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309867) (lf 1130514570432561222) (lf 3309867) (lf 3309867))) (node (node (lf 13745439023113) (lf 981890282084106264) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629402) (lf 8486466143189543338036) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135805189808295) (lf 8855464093750886432854) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309929) (lf 8781505937789120135176) (lf 3309929) (lf 3309929))) (node (node (lf 123708011454621) (lf 963870386285101110) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026930679425286276) (lf 963870382929657910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1666396739890462770) (lf 1130491476795719692) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 119858311290924) (lf 7453376400973216923670) (lf 119858311290924) (lf 119858311290924)))) (node (node (node (lf 9740205138888510980100) (lf 1835143) (lf 122058542137406) (lf 9740205138888510980100)) (node (lf 95669055742090) (lf 9150404810258172526636) (lf 95669055742090) (lf 95669055742090)) (node (lf 131956429406352) (lf 1008916280579260480) (lf 131956429406352) (lf 131956429406352)) (node (lf 3547567) (lf 1103489671985922086) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 810733705034629144) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 7084369478396991160372) (lf 132503030833297) (lf 132503030833297)) (node (lf 123160269340878) (lf 1080973869248757832) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522871) (lf 7453115184498247565320) (lf 3522871) (lf 3522871))) (node (node (lf 720660063086346376) (lf 10201415704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956087) (lf 1035926878798266420) (lf 69823350956087) (lf 69823350956087)) (node (lf 66528037642313) (lf 125359358820452) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391859) (lf 738667311682322444) (lf 3391859) (lf 3391859))) (node (node (lf 12013838499) (lf 131951865233466) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 8855473083357955145782) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224480056518695862450) (lf 1130488178797658132) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1035926879670681652) (lf 90170691190816) (lf 1035926879670681652) (lf 1035926879670681652))))) (node (node (node (node (lf 1597573) (lf 1116992772206690358) (lf 765702103586127908) (lf 1597573)) (node (lf 125906229436579) (lf 15302099044) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646791) (lf 1035937872303685690) (lf 1646791) (lf 1646791)) (node (lf 16577650871) (lf 16845553686) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887652990688889487364) (lf 126458468032614) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 1008916279237083180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104419007622332438) (lf 1080983770222166080) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211543) (lf 16443113520) (lf 3211543) (lf 3211543))) (node (node (lf 86321931657349) (lf 774702705905336344) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 15504007363) (lf 15302656100) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 87970057289736) (lf 3162443) (lf 3162443))) (node (node (lf 103914386137229) (lf 1080947480969691160) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151776) (lf 105565330604086) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 69826438324271) (lf 1117019159479009382) (lf 69826438324271) (lf 69826438324271)) (node (lf 810731504870522904) (lf 7305631310497920057364) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 4630585349) (lf 131948912001031) (lf 122056931524646) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 125354795581540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 117656200593466) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007277) (lf 1130512368456482842) (lf 2007277) (lf 2007277))) (node (node (lf 1187975) (lf 15033524350) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 8486466138791496826924) (lf 12819243183) (lf 12819243183)) (node (lf 16711950537) (lf 117661166649416) (lf 16711950537) (lf 16711950537)) (node (lf 3178789) (lf 2056296) (lf 3178789) (lf 3178789))) (node (node (lf 84023517438318590189256710) (lf 819738703521300504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 9150485879449511854132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1099008066820014244) (lf 16643981418) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375461) (lf 8781415865796572561416) (lf 3375461) (lf 3375461))) (node (node (lf 1318945) (lf 900818891990171700) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 900819989488533558) (lf 15235342531) (lf 15235342531)) (node (lf 202317723664432) (lf 16845438984) (lf 202317723664432) (lf 202317723664432)) (node (lf 10470121530) (lf 738672809240461334) (lf 10470121530) (lf 10470121530)))) (node (node (node (lf 7231862348606289805445) (lf 13422878792) (lf 855777394668585002) (lf 7231862348606289805445)) (node (lf 11812520072) (lf 9150395803058917769260) (lf 11812520072) (lf 11812520072)) (node (lf 16040714439) (lf 126450951569466) (lf 16040714439) (lf 16040714439)) (node (lf 3162371) (lf 16443015204) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 126452293746699) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 9150611975841031946284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825364418639) (lf 1035951073020133448) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 1103512763877933126) (lf 3244337) (lf 3244337))) (node (node (lf 1261021641035644936) (lf 8855301930079440338968) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559213) (lf 119858848055348) (lf 12953559213) (lf 12953559213)) (node (lf 1108012517094375590) (lf 1080981566769725526) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3441003) (lf 8191264170624869285896) (lf 3441003) (lf 3441003))) (node (node (lf 864779649611399312) (lf 1035927980323160118) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1630279) (lf 1035947773277290550) (lf 1630279) (lf 1630279)) (node (lf 2007251) (lf 16442818572) (lf 2007251) (lf 2007251)) (node (lf 94567328989228) (lf 999881587628425238) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 13490004101) (lf 15301959780) (lf 122058944790596) (lf 13490004101)) (node (lf 26941055131685) (lf 11543199788) (lf 26941055131685) (lf 26941055131685)) (node (lf 712787) (lf 900825487046672448) (lf 712787) (lf 712787)) (node (lf 3227913) (lf 1130525563401519142) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 900805697582202904) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 8412535051706494795828) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101321377) (lf 1080973870188331080) (lf 15101321377) (lf 15101321377)) (node (lf 3473723) (lf 7305577260705321746440) (lf 3473723) (lf 3473723))) (node (node (lf 1270046982769172490) (lf 981902376712192024) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 96111964126363120197550110) (lf 9150666023434607001652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13282196226605860028488) (lf 1080990369439416422) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424633) (lf 765688909446594572) (lf 3424633) (lf 3424633))) (node (node (lf 15235080355) (lf 1035933477881299008) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 1080963974583681078) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023543) (lf 1130500273425743892) (lf 2023543) (lf 2023543)) (node (lf 100064618299446) (lf 93469226123296) (lf 100064618299446) (lf 100064618299446)))))) (node (node (node (node (node (lf 548869) (lf 12214255627) (lf 10738270240) (lf 548869)) (node (lf 55528357404707) (lf 13423050824) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466157489772093574) (lf 119859652853818) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523800679) (lf 1130514567077117972) (lf 8523800679) (lf 8523800679))) (node (node (lf 106507) (lf 16643981319) (lf 14899019870) (lf 106507)) (node (lf 97318390292645) (lf 94565114003500) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 126456722931776) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 16443064362) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 1026906487148806168) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 864790088797077556) (lf 3959873587) (lf 3959873587)) (node (lf 17248821409) (lf 14362165334) (lf 17248821409) (lf 17248821409)) (node (lf 3408193) (lf 6124994647185017716744) (lf 3408193) (lf 3408193))) (node (node (lf 981870491076804746) (lf 123159933288472) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565935550638) (lf 12214288438) (lf 105565935550638) (lf 105565935550638)) (node (lf 16175177957) (lf 1035953265735155812) (lf 16175177957) (lf 16175177957)) (node (lf 3187075) (lf 108861046964236) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 475147) (lf 11006705700) (lf 1204363)) (node (lf 15369412773) (lf 1278078) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 1785914) (lf 13490495625) (lf 13490495625)) (node (lf 25233924214) (lf 1130525562327777302) (lf 25233924214) (lf 25233924214))) (node (node (lf 774698310208405636) (lf 131956026204272) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 117659287601196) (lf 3288719399) (lf 3288719399)) (node (lf 14430036119) (lf 1026926275271098432) (lf 14430036119) (lf 14430036119)) (node (lf 3490073) (lf 1130525564072607792) (lf 3490073) (lf 3490073))) (node (node (lf 702645114753925252) (lf 8412526029114077249560) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 99517816152213) (lf 8486367063997741006900) (lf 99517816152213) (lf 99517816152213)) (node (lf 57731139018789) (lf 1835134) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 90169080578056) (lf 3473749) (lf 3473749))) (node (node (lf 846764701413179532) (lf 1116976278928293912) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4765294659) (lf 8486367065097252634678) (lf 4765294659) (lf 4765294659)) (node (lf 131957436235982) (lf 1117024657037197418) (lf 131957436235982) (lf 131957436235982)) (node (lf 963853892201398296) (lf 104463537258516) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 4630814725) (lf 9329164346) (lf 96768432144426) (lf 4630814725)) (node (lf 15503646887) (lf 1117024659453182064) (lf 15503646887) (lf 15503646887)) (node (lf 6375989319) (lf 131956025983034) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640414) (lf 1130496975696117792) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1433735) (lf 1080989264223535204) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1035947772606201900) (lf 12819226791) (lf 12819226791)) (node (lf 123159665246360) (lf 13422641224) (lf 123159665246360) (lf 123159665246360)) (node (lf 3227943) (lf 1130514569895690302) (lf 3227943) (lf 3227943))) (node (node (lf 819738705199775878) (lf 1026904284635545624) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1107989974220161174) (lf 125356405981236) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 61029808136231) (lf 1026940576170016854) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 122054918258696) (lf 3539301) (lf 3539301))) (node (node (lf 1297071879269629968) (lf 98966516351028) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 6778560579) (lf 126456051843126) (lf 6778560579) (lf 6778560579)) (node (lf 17248952497) (lf 1130514566271811592) (lf 17248952497) (lf 17248952497)) (node (lf 136349911965816) (lf 104463671476246) (lf 136349911965816) (lf 136349911965816)))) (node (node (node (lf 1122439) (lf 1080973870792310856) (lf 108863462883376) (lf 1122439)) (node (lf 32438747488291) (lf 100067101294636) (lf 32438747488291) (lf 32438747488291)) (node (lf 16175079625) (lf 8456585274) (lf 16175079625) (lf 16175079625)) (node (lf 3252619) (lf 134701181108260) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 9329164394) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 1080958476085968940) (lf 12953460911) (lf 12953460911)) (node (lf 123710025195735) (lf 8855464086054305038408) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424565) (lf 138003608305758) (lf 3424565) (lf 3424565))) (node (node (lf 88520954929289) (lf 8855337958876459368472) (lf 88520954929289) (lf 88520954929289)) (node (lf 864795044384964764) (lf 8486529193584326639668) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 57731273498697) (lf 126458467795046) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375473) (lf 82472767504396) (lf 3375473) (lf 3375473))) (node (node (lf 1335331) (lf 1278010) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1080987068085960758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023603) (lf 1130512367516958732) (lf 2023603) (lf 2023603)) (node (lf 900818890580885556) (lf 104463939911706) (lf 900818890580885556) (lf 900818890580885556))))) (node (node (node (node (lf 548883) (lf 1026920779659116598) (lf 891800694129475616) (lf 548883)) (node (lf 10773132750418740527108) (lf 1035937875927810120) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 105560230330426) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798647) (lf 1130534358286712852) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155211) (lf 1106046) (lf 891817186803892286) (lf 1155211)) (node (lf 130304007577765) (lf 105564659515436) (lf 130304007577765) (lf 130304007577765)) (node (lf 680005) (lf 12885934144) (lf 680005) (lf 680005)) (node (lf 3244303) (lf 1130511270018580522) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 1116978479696379928) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 123157382381620) (lf 3959840787) (lf 3959840787)) (node (lf 6778806339) (lf 1835226) (lf 6778806339) (lf 6778806339)) (node (lf 3162439) (lf 7453160220494521352200) (lf 3162439) (lf 3162439))) (node (node (lf 103914654638235) (lf 8486529178191163850776) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028272) (lf 1026920777309962294) (lf 175926223028272) (lf 175926223028272)) (node (lf 1957999) (lf 1080989262411546724) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 6124994653782087483412) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 14630871098) (lf 7305676356389798494246) (lf 1597587)) (node (lf 125906229436549) (lf 14631010410) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486246156383641610) (lf 868410) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2056411) (lf 1130494776270176282) (lf 2056411) (lf 2056411))) (node (node (lf 385041) (lf 125359358771207) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 126455380754476) (lf 4228243499) (lf 4228243499)) (node (lf 9076798001593970114710) (lf 1035933474525855808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277083) (lf 16845881406) (lf 3277083) (lf 3277083))) (node (node (lf 810733705035423876) (lf 810731504266543128) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1098977826827436180) (lf 864790092957876276) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1603338648727093284) (lf 136354743648356) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408215) (lf 7010510420318724866056) (lf 3408215) (lf 3408215))) (node (node (lf 6375612447) (lf 11544002604) (lf 6375612447) (lf 6375612447)) (node (lf 5570650179) (lf 864791192469504054) (lf 5570650179) (lf 5570650179)) (node (lf 1080995317645164718) (lf 1103458883646619656) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1080947482513244184) (lf 9932963860) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 13221568645) (lf 123158188351552) (lf 107763548586026) (lf 13221568645)) (node (lf 11208532105) (lf 7084360466799689891884) (lf 11208532105) (lf 11208532105)) (node (lf 1695943) (lf 131956428636218) (lf 1695943) (lf 1695943)) (node (lf 17249018097) (lf 1130507970812559392) (lf 17249018097) (lf 17249018097))) (node (node (lf 1187857) (lf 126453166194790) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1026943871886327852) (lf 1450033) (lf 1450033)) (node (lf 122610245066907) (lf 8412679177889687191624) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 1130534361105285182) (lf 3195179) (lf 3195179))) (node (node (lf 963870385950048390) (lf 83571339903000) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576115755) (lf 136351522422836) (lf 34638576115755) (lf 34638576115755)) (node (lf 127008828350631) (lf 119861129756758) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457383) (lf 7305766411889671651336) (lf 3457383) (lf 3457383))) (node (node (lf 106113677893785) (lf 100066027585590) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907571875973) (lf 12214845494) (lf 125907571875973) (lf 125907571875973)) (node (lf 811091) (lf 1130534357481406472) (lf 811091) (lf 811091)) (node (lf 11543863340) (lf 10067181590) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1122313) (lf 109960491941960) (lf 107764890763326) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8486322023603420708908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429406408) (lf 109964048269376) (lf 131956429406408) (lf 131956429406408)) (node (lf 3449251) (lf 16443031590) (lf 3449251) (lf 3449251))) (node (node (lf 1450129) (lf 136348502573176) (lf 1450129) (lf 1450129)) (node (lf 11879686289) (lf 1080958477025542188) (lf 11879686289) (lf 11879686289)) (node (lf 1008928926708973774) (lf 8855473093253559795784) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3408183) (lf 5903588682303826657288) (lf 3408183) (lf 3408183))) (node (node (lf 10805780629) (lf 15033630744) (lf 10805780629) (lf 10805780629)) (node (lf 35738356244511) (lf 1035926877456089140) (lf 35738356244511) (lf 35738356244511)) (node (lf 66528037642341) (lf 14630764650) (lf 66528037642341) (lf 66528037642341)) (node (lf 3482023) (lf 8191075021639542636556) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 125354795368506) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497987) (lf 9150611981338590085174) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859795) (lf 137998105378828) (lf 1859795) (lf 1859795)) (node (lf 119858848161844) (lf 8781505947684724785178) (lf 119858848161844) (lf 119858848161844))))) (node (node (node (node (lf 1138821) (lf 100064887128118) (lf 91270471270436) (lf 1138821)) (node (lf 15369281699) (lf 14362574934) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 13422362682) (lf 13490512069) (lf 13490512069)) (node (lf 16712130743) (lf 1130496975025029142) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 1117010364392734806) (lf 909835983359918150) (lf 1155085)) (node (lf 6936768500368374268044) (lf 8855301941074556616748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761367) (lf 963875881829974080) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 134701583761450) (lf 3178773) (lf 3178773))) (node (node (lf 86321931657363) (lf 7895981166252251250712) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388643) (lf 1116991671687921716) (lf 12282388643) (lf 12282388643)) (node (lf 15504023779) (lf 16107913328) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 7010456377123196321800) (lf 3293511) (lf 3293511))) (node (node (lf 88521223348365) (lf 1026904286380720152) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 1116992771199549494) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826572574823) (lf 1080989263351119972) (lf 69826572574823) (lf 69826572574823)) (node (lf 3539327) (lf 84672327663636) (lf 3539327) (lf 3539327)))) (node (node (node (lf 872488965) (lf 125353654517818) (lf 107763280150566) (lf 872488965)) (node (lf 10846928735012479320070) (lf 131956428996720) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113263322349706) (lf 1026938369496236090) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105589) (lf 16845586458) (lf 2105589) (lf 2105589))) (node (node (lf 647215) (lf 15033524330) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 11543756844) (lf 7449600047) (lf 7449600047)) (node (lf 16711868617) (lf 105561572851776) (lf 16711868617) (lf 16711868617)) (node (lf 3211553) (lf 16845979722) (lf 3211553) (lf 3211553))) (node (node (lf 47832447000599) (lf 7896026202248525037592) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 8412616116499787612212) (lf 34638307581975) (lf 34638307581975)) (node (lf 1099008066820260004) (lf 136354877866086) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3318163) (lf 93467615510536) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 819754098697355316) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 900819988146356278) (lf 15235326147) (lf 15235326147)) (node (lf 202317723713640) (lf 1130496974085505032) (lf 202317723713640) (lf 202317723713640)) (node (lf 98966516588596) (lf 7305631311597431685142) (lf 98966516588596) (lf 98966516588596)))) (node (node (node (lf 11074183301) (lf 1080969473014235200) (lf 130853293113386) (lf 11074183301)) (node (lf 11812520100) (lf 8412526040109193527340) (lf 11812520100) (lf 11812520100)) (node (lf 14966972619) (lf 1080989262411497530) (lf 14966972619) (lf 14966972619)) (node (lf 17248952513) (lf 1130534359092019232) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214731785) (lf 1117019160485757030) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 8486529189186280128556) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126021967331803290) (lf 1080983770759037000) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3375405) (lf 1130525565549002822) (lf 3375405) (lf 3375405))) (node (node (lf 18143619768329) (lf 1008911879848329240) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814563866) (lf 8855401024664405458996) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1108016365720846534) (lf 1026938371241181270) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342697) (lf 7453376393276635529224) (lf 3342697) (lf 3342697))) (node (node (lf 106113677861009) (lf 119858982518838) (lf 106113677861009) (lf 106113677861009)) (node (lf 1026930679425286276) (lf 8855401025763917086774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023669) (lf 1130494775330652172) (lf 2023669) (lf 2023669)) (node (lf 123156846174252) (lf 8191246163922941165590) (lf 123156846174252) (lf 123156846174252)))) (node (node (node (lf 9740205143286557491204) (lf 1835147) (lf 12751536190) (lf 9740205143286557491204)) (node (lf 94569476931722) (lf 819749698637578284) (lf 94569476931722) (lf 94569476931722)) (node (lf 1080987069697294480) (lf 8412616123096857378880) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3383707) (lf 1103490771497566246) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 819740904289386520) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 7379517383576880857140) (lf 12953460881) (lf 12953460881)) (node (lf 122610177982670) (lf 1117002666804592712) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359035) (lf 5534689829625983565832) (lf 3359035) (lf 3359035))) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (node (lf 69823350956079) (lf 1080962874132480052) (lf 69823350956079) (lf 69823350956079)) (node (lf 13282196226605860044900) (lf 1080989269927788644) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3252619) (lf 91268860657676) (lf 3252619) (lf 3252619))) (node (node (lf 15235063971) (lf 12886179904) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 1035927978309894198) (lf 127008023060679) (lf 127008023060679)) (node (lf 2040053) (lf 1130491477332590612) (lf 2040053) (lf 2040053)) (node (lf 1080962875944468532) (lf 7305649331493499338784) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 1138823) (lf 1116992772475125814) (lf 96768029491236) (lf 1138823)) (node (lf 12148121765) (lf 15436316774) (lf 12148121765) (lf 12148121765)) (node (lf 13490512009) (lf 1080973869248479290) (lf 13490512009) (lf 13490512009)) (node (lf 1117028512710705334) (lf 1130507970141470742) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 95118293082253) (lf 126458468065382) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 8486403088396713525292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134423) (lf 119859653361728) (lf 14430134423) (lf 14430134423)) (node (lf 3227927) (lf 16845766704) (lf 3227927) (lf 3227927))) (node (node (lf 99516339658901) (lf 8855211858086892765208) (lf 99516339658901) (lf 99516339658901)) (node (lf 169328347856932) (lf 7896071253637961613364) (lf 169328347856932) (lf 169328347856932)) (node (lf 15504007331) (lf 15436873830) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 7305631303900850290696) (lf 3195211) (lf 3195211))) (node (node (lf 720662262378037388) (lf 1116976278525526040) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595480224) (lf 7896071254737473241142) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826438291535) (lf 126452293779558) (lf 69826438291535) (lf 69826438291535)) (node (lf 819738704125280280) (lf 720657311219318804) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1409392645) (lf 131950724382778) (lf 11140923430) (lf 1409392645)) (node (lf 12282290339) (lf 1080990364876013670) (lf 12282290339) (lf 12282290339)) (node (lf 1695823) (lf 15034171450) (lf 1695823) (lf 1695823)) (node (lf 2007229) (lf 1130514567479771162) (lf 2007229) (lf 2007229))) (node (node (lf 1433745) (lf 1035953267681312868) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 963864885371519020) (lf 16040468655) (lf 16040468655)) (node (lf 15101141145) (lf 14631370824) (lf 15101141145) (lf 15101141145)) (node (lf 3227941) (lf 16443621486) (lf 3227941) (lf 3227941))) (node (node (lf 84023517546408279781031942) (lf 864774695634288664) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 900818889976905780) (lf 105015642841239) (lf 105015642841239)) (node (lf 1892455) (lf 1032298) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 7010555456314998652936) (lf 3391845) (lf 3391845))) (node (node (lf 35736342749209) (lf 12080873524) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161633475) (lf 117659958689846) (lf 14161633475) (lf 14161633475)) (node (lf 16175194349) (lf 1130507969201946632) (lf 16175194349) (lf 16175194349)) (node (lf 109961632866376) (lf 91269531746326) (lf 109961632866376) (lf 109961632866376)))) (node (node (node (lf 73735) (lf 963880280480464968) (lf 8781505956480817807402) (lf 73735)) (node (lf 11812503688) (lf 810742499382820908) (lf 11812503688) (lf 11812503688)) (node (lf 16040845519) (lf 1080990361923141690) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 16845668388) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 126453166358630) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 1026915281496997932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 69825364418591) (lf 1080987069293920328) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260721) (lf 1130534361642156102) (lf 3260721) (lf 3260721))) (node (node (lf 1261025489527685128) (lf 864774699795087384) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953559197) (lf 1026943872423198772) (lf 12953559197) (lf 12953559197)) (node (lf 1108016365720617126) (lf 15034171498) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457387) (lf 909801898499457032) (lf 3457387) (lf 3457387))) (node (node (lf 1008894837687255184) (lf 100066027978806) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 47834058006599) (lf 119858982109238) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007219) (lf 16845471756) (lf 2007219) (lf 2007219)) (node (lf 1080958477897957420) (lf 90170288537626) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 10268844169) (lf 15435874315) (lf 13154189380) (lf 10268844169)) (node (lf 26941055131661) (lf 963864884029112364) (lf 26941055131661) (lf 26941055131661)) (node (lf 680003) (lf 117660629778496) (lf 680003) (lf 680003)) (node (lf 3260681) (lf 137999850209318) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 10470227992) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 8486322028001467220020) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 17248821471) (lf 1117002667207360584) (lf 17248821471) (lf 17248821471)) (node (lf 3522875) (lf 7453151213295266594824) (lf 3522875) (lf 3522875))) (node (node (lf 10404224882845061103626) (lf 8412679151501408124952) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691372719) (lf 1080962875072053300) (lf 106115691372719) (lf 106115691372719)) (node (lf 61030076604459) (lf 126458870612070) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 96766418878476) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 105563586117696) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 1116992771602710582) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523817079) (lf 16442884116) (lf 8523817079) (lf 8523817079)) (node (lf 100064886734902) (lf 104464342564896) (lf 100064886734902) (lf 100064886734902)))))) (node (node (node (node (node (lf 286727) (lf 963870384875814966) (lf 130852622024736) (lf 286727)) (node (lf 55528894275619) (lf 963880281889751112) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489704943750) (lf 123158187737146) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523800663) (lf 1130525562193559572) (lf 8523800663) (lf 8523800663))) (node (node (lf 221195) (lf 16644104312) (lf 15972810856) (lf 221195)) (node (lf 97318390292621) (lf 1080958476085575724) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 12885770304) (lf 14430134419) (lf 14430134419)) (node (lf 3244301) (lf 16845717546) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 1035913686403563544) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 900818886352912436) (lf 3691405347) (lf 3691405347)) (node (lf 1859683) (lf 131955757547606) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 82472499068936) (lf 3440961) (lf 3440961))) (node (node (lf 119857170497674) (lf 1035947771264024600) (lf 119857170497674) (lf 119857170497674)) (node (lf 12819284142) (lf 963870381587251254) (lf 12819284142) (lf 12819284142)) (node (lf 16175177901) (lf 8855473108646722584676) (lf 16175177901) (lf 16175177901)) (node (lf 3219847) (lf 9396092940) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 1138746) (lf 891802893152731172) (lf 1335435)) (node (lf 15369281669) (lf 1035945572509204566) (lf 15369281669) (lf 15369281669)) (node (lf 1646729) (lf 1835066) (lf 1646729) (lf 1646729)) (node (lf 25233924200) (lf 1130534358420930582) (lf 25233924200) (lf 25233924200))) (node (node (lf 774704907479523466) (lf 136354072715384) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228259887) (lf 14631141420) (lf 4228259887) (lf 4228259887)) (node (lf 16577650839) (lf 8855464081656258527296) (lf 16577650839) (lf 16577650839)) (node (lf 3162395) (lf 138000521297968) (lf 3162395) (lf 3162395))) (node (node (lf 810733705035423890) (lf 8486313005409049673752) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 103915996881045) (lf 864790091615698996) (lf 103915996881045) (lf 103915996881045)) (node (lf 1603338648727339076) (lf 126459138850916) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490133) (lf 7305649318299359805448) (lf 3490133) (lf 3490133))) (node (node (lf 2214846491) (lf 810742501396086828) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 864791191127326774) (lf 5033730115) (lf 5033730115)) (node (lf 131957436235950) (lf 131949851967594) (lf 131957436235950) (lf 131957436235950)) (node (lf 1026904284635267079) (lf 107762072190996) (lf 1026904284635267079) (lf 1026904284635267079)))) (node (node (node (lf 9463472261) (lf 900825487919087680) (lf 7010555475006696325162) (lf 9463472261)) (node (lf 127005875298467) (lf 131951865348208) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 136354072559674) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563640382) (lf 1130500274231050272) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695879) (lf 1117018060974129252) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 119858311020588) (lf 16040452263) (lf 16040452263)) (node (lf 136354475983000) (lf 131954818023496) (lf 136354475983000) (lf 136354475983000)) (node (lf 3260711) (lf 1130525565012131902) (lf 3260711) (lf 3260711))) (node (node (lf 963853893275631750) (lf 83569997725720) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107986125593821334) (lf 126455917625396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 108203214782563847118798918) (lf 1035947775424774230) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359079) (lf 9127657480) (lf 3359079) (lf 3359079))) (node (node (lf 10625612834976808763408) (lf 1080962877085319220) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6778593349) (lf 12214681654) (lf 6778593349) (lf 6778593349)) (node (lf 1153054011731837104) (lf 1130525561388253192) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 94567328596012) (lf 107762206408726) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1237127) (lf 1117002667811340360) (lf 11812012080) (lf 1237127)) (node (lf 58827831894059) (lf 7896026213243641315372) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101141137) (lf 1117024657037197370) (lf 15101141137) (lf 15101141137)) (node (lf 3260675) (lf 1130534359360454692) (lf 3260675) (lf 3260675))) (node (node (lf 1187977) (lf 1117024658043895920) (lf 1187977) (lf 1187977)) (node (lf 16174686383) (lf 1116987273641803820) (lf 16174686383) (lf 16174686383)) (node (lf 123710025195727) (lf 9150611991234194735176) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 1130534363252768862) (lf 3473717) (lf 3473717))) (node (node (lf 10805780631) (lf 900803496814116888) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 8855464075059188760628) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 1080990369036763238) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408241) (lf 8781343810401557757964) (lf 3408241) (lf 3408241))) (node (node (lf 2617548835) (lf 117658213859386) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 8486529194683838267446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056419) (lf 1130514566540247052) (lf 2056419) (lf 2056419)) (node (lf 900818890849321012) (lf 122056126218266) (lf 900818890849321012) (lf 900818890849321012))))) (node (node (node (node (lf 548899) (lf 1026920777309929483) (lf 909815092638990368) (lf 548899)) (node (lf 10773348923200854310916) (lf 1080973872201597000) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 1080969471201902650) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986667575) (lf 1130488178931875862) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 1138814) (lf 8781541996272953114686) (lf 1269899)) (node (lf 103915728511117) (lf 981890283426283564) (lf 103915728511117) (lf 103915728511117)) (node (lf 679957) (lf 8412679173491640680512) (lf 679957) (lf 679957)) (node (lf 3260687) (lf 1130512369530224682) (lf 3260687) (lf 3260687))) (node (node (lf 3556941843) (lf 85772108546072) (lf 3556941843) (lf 3556941843)) (node (lf 12282405043) (lf 1026919677798334516) (lf 12282405043) (lf 12282405043)) (node (lf 7181492323) (lf 15302606948) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 675614717875765256) (lf 3211591) (lf 3211591))) (node (node (lf 86322065875085) (lf 1026904285038542872) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 1035927976698921014) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129856929895) (lf 1117018059967381604) (lf 62129856929895) (lf 62129856929895)) (node (lf 3408255) (lf 82473304375316) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 15033524282) (lf 8781415882289246978086) (lf 1597603)) (node (lf 8412526040113556504708) (lf 136354072854648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175328513094792527882) (lf 16107044922) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105595) (lf 1130496975293464602) (lf 2105595) (lf 2105595))) (node (node (lf 385031) (lf 125359358771211) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 11543593004) (lf 7449468971) (lf 7449468971)) (node (lf 15101255881) (lf 8855473088855513284672) (lf 15101255881) (lf 15101255881)) (node (lf 3293467) (lf 16443277380) (lf 3293467) (lf 3293467))) (node (node (lf 1237015) (lf 819738698957897752) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 109963242962996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 130307497681093) (lf 15301853284) (lf 130307497681093) (lf 130307497681093)) (node (lf 3211615) (lf 7305658325498614562824) (lf 3211615) (lf 3211615))) (node (node (lf 2080595991) (lf 963864888726962220) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 109963377180726) (lf 13356277955) (lf 13356277955)) (node (lf 131407076245678) (lf 1130480481410842632) (lf 131407076245678) (lf 131407076245678)) (node (lf 1116976279532273688) (lf 909808495569223700) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 10000375941) (lf 1026926277485690944) (lf 108863060230186) (lf 10000375941)) (node (lf 11879637129) (lf 7379508371979579588652) (lf 11879637129) (lf 11879637129)) (node (lf 1827023) (lf 15033417786) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 1130512368859136032) (lf 17249018081) (lf 17249018081))) (node (node (lf 1140957193) (lf 1080990361923141639) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 123156845903916) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245001371) (lf 8855401035659521736776) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 1103490773510832196) (lf 3244331) (lf 3244331))) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 12080627764) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805726941351) (lf 1080987070233444438) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178857) (lf 7453340364479616499720) (lf 3178857) (lf 3178857))) (node (node (lf 123705863938201) (lf 900819991501799478) (lf 123705863938201) (lf 123705863938201)) (node (lf 125357748953282) (lf 981902378725457974) (lf 125357748953282) (lf 125357748953282)) (node (lf 811059) (lf 1130484879725854732) (lf 811059) (lf 811059)) (node (lf 963864884028997639) (lf 130851950936086) (lf 963864884028997639) (lf 963864884028997639)))) (node (node (node (lf 9739988966106397196292) (lf 14362435670) (lf 108864402407486) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 819749697295401004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123159128375440) (lf 7896107289032050409536) (lf 123159128375440) (lf 123159128375440)) (node (lf 3482023) (lf 16845684774) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 136348771008632) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 1116987274044571692) (lf 16174686381) (lf 16174686381)) (node (lf 123160269373654) (lf 9150620998433449492552) (lf 123160269373654) (lf 123160269373654)) (node (lf 3424567) (lf 7010393326728413020168) (lf 3424567) (lf 3424567))) (node (node (lf 10268876937) (lf 125354526933016) (lf 10268876937) (lf 10268876937)) (node (lf 69823350956091) (lf 8855473082258443518004) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129454227529) (lf 131956026097776) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539313) (lf 90169349013516) (lf 3539313) (lf 3539313))) (node (node (lf 11208532131) (lf 126454307012666) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 1026920779055136822) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859763) (lf 1130534357749841932) (lf 1859763) (lf 1859763)) (node (lf 1026919677798285319) (lf 8781541976481743814682) (lf 1026919677798285319) (lf 1026919677798285319))))) (node (node (node (node (lf 1204357) (lf 1080963973643681799) (lf 93469494558756) (lf 1204357)) (node (lf 99517413499043) (lf 1786012) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 123158724673594) (lf 13490512069) (lf 13490512069)) (node (lf 16577781975) (lf 1130500273559961622) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652990688889487364) (lf 1117010364661170262) (lf 8781560015069509140550) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 864785694911365164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 1026940574693621824) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 138000118644778) (lf 3195157) (lf 3195157))) (node (node (lf 99516071190675) (lf 8412490000317058220056) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 98964502691892) (lf 12282388627) (lf 12282388627)) (node (lf 15369789635) (lf 16644784248) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 7305604282303086018568) (lf 3342663) (lf 3342663))) (node (node (lf 103914654638229) (lf 8855473066865280729112) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305052832) (lf 100064014319670) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 69826438324327) (lf 1117018060370149476) (lf 69826438324327) (lf 69826438324327)) (node (lf 85772108619800) (lf 6125039689778361270292) (lf 85772108619800) (lf 85772108619800)))) (node (node (node (lf 1409359877) (lf 126453166161978) (lf 108862791794726) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 1035953269090599012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860593516682) (lf 1035945568885194810) (lf 119860593516682) (lf 119860593516682)) (node (lf 2105581) (lf 1130507970409906202) (lf 2105581) (lf 2105581))) (node (node (lf 81605370723245044590002182) (lf 131956428857456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 981902378054369324) (lf 11879702699) (lf 11879702699)) (node (lf 14430052505) (lf 1080969472141819968) (lf 14430052505) (lf 14430052505)) (node (lf 3244321) (lf 16846143582) (lf 3244321) (lf 3244321))) (node (node (lf 47832447049751) (lf 8412535036313332006936) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 8486403092794760036404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1099004218327990436) (lf 15436071014) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342687) (lf 7010528434717234380808) (lf 3342687) (lf 3342687))) (node (node (lf 6375596055) (lf 98966515957812) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 8855337975369133785142) (lf 13624729795) (lf 13624729795)) (node (lf 1657386792662138928) (lf 1130500272620437512) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 98966515908619) (lf 720658410730946582) (lf 98966515908619) (lf 98966515908619)))) (node (node (node (lf 13221666949) (lf 1116998270033264704) (lf 7305766430581369323562) (lf 13221666949)) (node (lf 96768164659336) (lf 8486313016404165951532) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040714443) (lf 1117018059967332410) (lf 16040714443) (lf 16040714443)) (node (lf 17248821441) (lf 1130494776941264932) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473609) (lf 1117019160754192486) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 1026915280154820652) (lf 62125695672337) (lf 62125695672337)) (node (lf 1126020317460381850) (lf 119860190232648) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178801) (lf 134703462809670) (lf 3178801) (lf 3178801))) (node (node (lf 18143619751945) (lf 8412580072309605793816) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414162721943142426) (lf 963869284760207412) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108016365720846502) (lf 1035945569153761366) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359083) (lf 891787499989942280) (lf 3359083) (lf 3359083))) (node (node (lf 123708011454617) (lf 123157517402166) (lf 123708011454617) (lf 123708011454617)) (node (lf 125357547602052) (lf 963870384271835190) (lf 125357547602052) (lf 125357547602052)) (node (lf 2056437) (lf 1130496974353940492) (lf 2056437) (lf 2056437)) (node (lf 1035922481624170540) (lf 8191264178321450680342) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 9740205143287027277830) (lf 15301640199) (lf 130854635290686) (lf 9740205143287027277830)) (node (lf 95668988559498) (lf 864785690750566444) (lf 95668988559498) (lf 95668988559498)) (node (lf 131956429357200) (lf 8486403099391829803072) (lf 131956429357200) (lf 131956429357200)) (node (lf 3178761) (lf 1130512369261789222) (lf 3178761) (lf 3178761))) (node (node (lf 5570224147) (lf 85772107989016) (lf 5570224147) (lf 5570224147)) (node (lf 16174817457) (lf 100067638165556) (lf 16174817457) (lf 16174817457)) (node (lf 1843423) (lf 109959619362888) (lf 1843423) (lf 1843423)) (node (lf 3391803) (lf 6124985639985762959368) (lf 3391803) (lf 3391803))) (node (node (lf 10404224882845061103626) (lf 136349643374616) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956063) (lf 1116991671688314932) (lf 69823350956063) (lf 69823350956063)) (node (lf 13282160193960349040712) (lf 125359358984292) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375481) (lf 93467883945996) (lf 3375481) (lf 3375481))) (node (node (lf 11476983971) (lf 119859653607488) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 1080963973644107830) (lf 118211393151171) (lf 118211393151171)) (node (lf 2007269) (lf 1130494775867523092) (lf 2007269) (lf 2007269)) (node (lf 1116991672963498036) (lf 91270202834976) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 1204359) (lf 100064618856502) (lf 7010555471708161441828) (lf 1204359)) (node (lf 11611185285) (lf 1278058) (lf 11611185285) (lf 11611185285)) (node (lf 13490512009) (lf 1117002666804314170) (lf 13490512009) (lf 13490512009)) (node (lf 2039929) (lf 1130511268676403222) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 14630600711) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 8855337969871575646252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967038151) (lf 1026943873228505152) (lf 14967038151) (lf 14967038151)) (node (lf 3277079) (lf 1130507971886301232) (lf 3277079) (lf 3277079))) (node (node (lf 99516071190661) (lf 9150359763266782461976) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856916) (lf 981890283963154484) (lf 169328347856916) (lf 169328347856916)) (node (lf 1035953273856082082) (lf 1835114) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244363) (lf 7453205256490795139080) (lf 3244363) (lf 3244363))) (node (node (lf 846764701413228692) (lf 83571340296216) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1153027620231053472) (lf 981890284097372214) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 110620845065368920025317422) (lf 9150666050922397696102) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 900803497418096664) (lf 7305649324896429572116) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 2483134469) (lf 136348502523962) (lf 130853024677926) (lf 2483134469)) (node (lf 15503515811) (lf 131951865233514) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 125358956118074) (lf 5302214727) (lf 5302214727)) (node (lf 1941693) (lf 1130525562596212762) (lf 1941693) (lf 1941693))) (node (node (lf 1695889) (lf 1080989262411497479) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 8855401020266358947884) (lf 11745452199) (lf 11745452199)) (node (lf 16711950489) (lf 15034024008) (lf 16711950489) (lf 16711950489)) (node (lf 3309861) (lf 16846274670) (lf 3309861) (lf 3309861))) (node (node (lf 100615582834835) (lf 900803493190123544) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 117659824472116) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029942616135) (lf 136355548954736) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424613) (lf 104462731952136) (lf 3424613) (lf 3424613))) (node (node (lf 35736342700049) (lf 119858848301108) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 14631223350) (lf 15235375299) (lf 15235375299)) (node (lf 17248952559) (lf 1103489669972656136) (lf 17248952559) (lf 17248952559)) (node (lf 1278091) (lf 93468555034646) (lf 1278091) (lf 1278091)))) (node (node (node (lf 188423) (lf 119860190306376) (lf 891806191687614506) (lf 188423)) (node (lf 1400875) (lf 819749694074175532) (lf 1400875) (lf 1400875)) (node (lf 15101190345) (lf 126452293746746) (lf 15101190345) (lf 15101190345)) (node (lf 3195139) (lf 1130507971080994852) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 131948912394251) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 1035922479409578028) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1576312102153994270) (lf 123158725115976) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3309873) (lf 1130525565817438282) (lf 3309873) (lf 3309873))) (node (node (lf 88520954929301) (lf 109961363914776) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685058221) (lf 1035951071677956148) (lf 12685058221) (lf 12685058221)) (node (lf 9076870067985174806694) (lf 15034171518) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244399) (lf 999873891047030792) (lf 3244399) (lf 3244399))) (node (node (lf 1008911880453062808) (lf 1080963976596946998) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 56630151028807) (lf 1080983769551077430) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056439) (lf 1130507969470382092) (lf 2056439) (lf 2056439)) (node (lf 1116987274916986924) (lf 91269800181786) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 13490135177) (lf 1138794) (lf 13288407110) (lf 13490135177)) (node (lf 24741897609229) (lf 119858310627372) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 14631305280) (lf 5839151171) (lf 5839151171)) (node (lf 3293449) (lf 1103512761730449446) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 963856092365504536) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 8855256909476329340980) (lf 1466419) (lf 1466419)) (node (lf 15101321377) (lf 14631485526) (lf 15101321377) (lf 15101321377)) (node (lf 3244351) (lf 8191020976244990836744) (lf 3244351) (lf 3244351))) (node (node (lf 120407060603027) (lf 8486466127796380549144) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935550638) (lf 1116991672091082804) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630363545429098570) (lf 131956428636266) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473785) (lf 7010555458514021908492) (lf 3473785) (lf 3473785))) (node (node (lf 15235113123) (lf 1080969474155085888) (lf 15235113123) (lf 15235113123)) (node (lf 7896134315035445444742) (lf 900825483422728250) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121147495) (lf 16845537300) (lf 8121147495) (lf 8121147495)) (node (lf 864791193341919286) (lf 107762877497376) (lf 864791193341919286) (lf 864791193341919286)))))))
set_option maxRecDepth 524288 in
private def p34398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc11b8677001e197438683e6a343102436585df0bce157c75f8e9d0c5a109c8d091bf8126112c21b4ae395c6164457051bd88121b2c2ef85e70abe3a7475f8427236e46848cfc44b233d4686154862d2376468406b91b91b8946ee22184471da546868d3862d234246e476951a1a376468c36480050cd6371438a91a0a37718b473c91b98afa3592002c6c10d92197433586770e2a00128dbc6cb235e02348d38ebf1d3a0aa47348e8f1b6a111c06b80e1236a03248cf8e9107560f9c38687150cba19ac33b86c900e6000c11b51b5a25238bc8bb8067070e032c199844f04723a4c8d9c6c5036619948d8c68d016d46be04682c104e60a2412951ad816e1a24346865d0cca19dc3888005800a01ca8d5c7750e2146a636487350e29469e03080631ced46960f28276a34707b411b51a187560f9a8cfc08d0c5a10da8cec6330c5e17ac2ef834707420e028cdc3ab092e0faa255c62d095546660158276a32f4574723519583a613c2255c4ab09e93a9e2a08ea6a32718b4221844723233a8c86e8ea0a31b03ac8abc50303c544a60479128a22b13ec27846cb9d7e0b1488a9153231a455c1c18387067e091474e862f0c660e841c480ab055e0224034862d1bba09f48c882db0dae1b6432e86610d961a1485b80eb22f6032c8a581890896025c001803d04da15f470251579d7e463488a9153225e0b14034915707060e1c19f82451d3a37741c4827d000e10f48c880eb019546463f187db0b2e1f5a8abc2c522ad001e044827d01a6001a8c7d0dd1da9463688a9153225e3a1a8c5c0ef01ea443c71751899c76437471e518780de000409c5185812e0b6c8c1c68523031e1c36c517f8126112c065517d8eea1a728bcccb71966165c65751758c6218bc2e351678d3a44de3ba868ca22b0b1488a9137011a459c0348ebf0c6618bc1c1838701960e241d0833f22ba45d413c91788dbf19ac36f51798c5a45e485b917ba2f638fc0db8e0ea2f706bc0d98e24a2f345e474e4005800a0f9a8bcd177087a001c22680d70c6218bc316824d048a370c2e38dcb0b6614fc6b34007855218b416d91270dae001c02f80630cba385471086cb21ba09b42be8e22a2ef021c0448e2ea2eb01448b9c08d014944de162808d22ce01a475f86330c6218bc14b8383070e0e2419f91150742032c8ae91731d0e386c74e8e35055e06bc043843d011a017c89380d7226e36ea8b9ce9d22e6397288fc08d032a447a8b9c27b1d0d45c63c28698a2df017c8a2512180de02dc8908676a2db125c09e516b8b663a5a8b4c7610d594456319862f01ba44528b3c1f704ed459620a83d2a2b70ccc1c4915aa2c70bac1c15161854a018405b91270d1a0e2433283810d8a0ccc11a515f811a028a8aec18b2295456e16d90d3046945663c286c0a2af18cc3179114a2ab1e1c35451538c6618c414d829f01220b040f88276a2a31e14386514f8f0e1a2a8a6c2bb07260e0a88bc6330c5e445a359c38301960e2421e81c1016e4484359514b8c5a023c0c15149870e0aec1d051198bd6177c0338069068e44628a3c65d0cee01ba8a2c0b70d1219748a1c6b30385450607c8144a27f1a7c3b086c6a27b04e403786990f0a19da864c047219144ee3c68770a273125c560512f812244ba89bc047014944d635081ed046a44ce33586c8a2631e3c3acc7890eb11a4636480b70cd61a42894c62d225144be1608272a25b023c894512b83da08d2894c101030d449e16d9125816e448e36b91218f0a1a2288fc04f0141447631684450882446e76e90dd1dc5446606283868ed702f41c3466f8cde1daa88bc0bd01ca44561d08382a15342a431051138bce177c1228556a223089486c510f8c5a44360478186a15b17f4856510b85920e0a884c6310c5e0df417b85c70de711442d746738ce61bca876d0ed0de907ee0fc81fb0be519c63388780a20f43d433ac6750f1544160a083468c9317f432450e7a1ce1bd2881c3032203189487fc31f21fb1de4371c7890dc543ee2fc90fa8cdb1dec3368707071919d633a87770c4943ee187832aa1f317d4326862aa1ef17f431247038cea1c0a87ac6090c9143ce1c7833921e31c0c375c78d0dd543be3c590ed8f1a1b82875c301063d43a609a83388d4b19c435250e78f1a1dda395c66d0dde0ce2372c78d0e550bee3be86e485d30bec17480caa1cb00ac016851e84df0b0413750e385b206fc1c84477857e09c2236c46d017e11da870c60906e60cda86fc017005a0f4286ec09308a60edc21d50d98bf20d6419450d7a1ae43642b090db8ada34d286ccd3f0ac634ca86bcd2d1a56159c69350d5985230c42b68c2ea1a71b043c286d6a1a302fc0ee50cf80ca038c0b58080a19b1d8434f41f58186031c01841f383e607d42f950cb80d6114c1ff50c980ca03ac0b890c7884e0202862c0e302ca0772211c0e300ca05c421150c381f20492860c4ff217f113c23a44fd89fa190285ec5f9044a14ea85dc093076210ca85cc44d00d610541d78400a16f13fc22784f0a16b0194073842388460202219c44b0865086e116821b006142ce1ae8640a1630b0c13950af8c4614a439ec77908cf1e2439e445f88be119c06550ad8c4642ae32390a98eee429e3c6878aa14b180431250a38c061892850c6250b960c7284fc2d50b754276182836906a1426e0fb82bf0491) (ReplayFast.packedGroup 6 0xde41a9511f81ba447a6e7c15502a637d48ae8dce8f171e343c58648a3c738bc2be8e3ca22f038c88b489f859a001c164838723c60b3400382c9223218cc2f585df0c5e0d1c1c183a123da096c12a80e302ca012c44f51ed88a247ae2f385df23d3156c2d751e788a2032a8f2c2a3054a39a28f1c2cd000e0b24885838723170914884d1090b4d45b602f8e931d1e462c0db916c8cd71114220866aa3c303ec88751df9ca206a471151d78606475a8cad1951c1e069c70851dd9c8a069c0d48e2f225238522cec0610d1e1b1c05b859d0475476e3168e9121ba3a3a8b0c091058209cc13b827903ca45828ecc061225608e42a28e8ea3971dd436251c39c2a37e46da91b582a604e28cec7750cf5387e3168dc521ba370a6eec061239536c62be8e788cd739e486e8e768cc3017c05b9167027919763168db0800f1b2c75f8e9d0cba198433580071cf136c624a849709ea39ea003c62d21ba39dc2238e130bd6177c1a3919d07023b841c480c90582470c7348007236919ae32e8ebf1d3a0aa4365862d0bd6177c0309119068e46741c0876b1dc2030406482c123b2437421d801b005a0e8c1d8910f1bba388470f8e15088e15148d186c90cd61c541f38409081a36c40b880809bbb18b486e83891d0e3acc71a8447035e001c8cf8ddca3b3198475a51d7863a43b41a951d58f1a1bd28e9c62d1b5d45e665691790b2a32d28e8c31d239b43f43115195835206bc71450c98d9a460416e46618cba386c365865d233a3b8406485df0bd60d1c1c08661035e06dc3168e35232a3ada330c6cb0cba467477082c10bbe17ac1a383810712473475f844301163a741548e87000e37748ae8e3501ea198406b90c91b75198603080b70d1619843548178a19f012486751cf97f22fdc2ca8bf0a39b1b2c73751cb806e01ba8e1c62d035e06dc7168e7b232b46548a551b3860643fe87f86229dc317ac2ef8347070d197636591b30cb91c3673c85451da5197638686cb0cba3b848e18e788d0b1e1c3425125a24a0b728e1c6cb1d7e18b486e91b99cee39f629f8e7ca36b467c6ea4ee19d7e1c3432e862d0a8246d486e8ee0a36b3afc76cc5450a823b6289dc333225519963168e2d1c7a151486e8e3a814b0234052465d9d7e19742be870d0c6218bc3168664a26f429c39d475f8ba644ec39d46659ada16542e38d6a8cbb44a48bb870d1d7e3a7415486cb0c5a39a471780610a8a3a3c86e84ab226e3a447498443036602dc344868b0d1a197433086650dae1aa436291b5046a0ccc1c0838905be16542c78d6c81430144050470da2523afc74e82a90d9618b438690dd09561d7c8d98e691d2638bc7488449236f022c89b806109563a4c0d991b7016e449c34683890cca0e043628333047144de03380cd01b2035c0698e451b6a44dc6eb51b789563a4c0d9808b00c244a413c91b7016e033406b80d31b6a375c8e4841d238146de04580610d161a3433086650d521b1411b91b5801605e28d9c091058209cc13b821104a946be044806103da468c136916b8d861e1c366475f9d7e1b2c74e870d0ebe45ac2be862d0bce177c8d3c5571ac945ae04484ab0c5a437489480671c7a39e476f81b303da11248b080cd01b2035c0698e511b8a379c89bc165008e227e20e80808ebf0224255862d21ba44a4154827904f609f43af85b305aa0b5c44f8e3d1cf23b7c0d98061234611243484e63a26e1b1244fc62d0afa227c221857d1cc602248d7916b0cca1b148d18e7ca2eb074c1d0516b811a18b434680b7036606b47158d5d1c52326402880e103a60282731cde91cc643160468051014b0384052475f8ebe15f4862515380c2468a862c6310c5e171c3168d6a8ebf09f413c8089095618b486e82a91bce39e476f80612346112436186c50cc21994354868d0ebe167c13190c48957116425550c58c5a43748948e3d0552038422684ab1dbe11240d980b702ee03640798e51223e3812746c5911ad11c36746870d0d96177c2f3855f1d7e3a748cf9175218a470c2d98ee0a18b18b48dc470d9d1a1b2c8d385df0bce157c8948ebf1d3a0aa48a9870d218a45ac0448dd51ba2374c8d180d9034e1a42862c62d087a46ec6d7c093086d1c363868e9d1d7e18b46d791b30892111c85b8ed49b5f44a406680d701a636bc8e08503218946ce8a98e8d0d96177c2f3855f1d3a3afc8d39129055218b485b91af22d709f48b551af811237546e88de92366468a8b5c62d15893a3636591a70bbe179c2af91291d7e3a74154862d22d646bc7348e8f1b6a111c06b8e8d1bae00d48db80eb239622748da51b79bae38bc8bb91b71c89472e89480670c66059c28181e303ba0df48a081a2a36f069c05b80990d121e143414e8da39645ac36591af1b6a3a3c04691b7081a3a3407080530149472e8b586cb235e36d4747870d0c6618c48a98297044246dc028840d07b23a328d7c091058209cc8d79152a2d71c3403386330c5e45ac04882c104e609dc1c191530032036c0408165074145ae36585df0bce157c75f8e9d0c6218bc8b585c72385472604680470141471e4d889c3041228da8e2cc5f0b22316a8e1c62d1acd47060338633237a02040b28161033d46f631991a1808e01240d1470d8d96469c75f8e9d055210248de9153225e46846eb8e691d1e034c223870d084e36d2386c035000a)) (q (ReplayFast.packedGroup 6 0x35406b924d1ca149f677185e70bbe157c3868c5ea4f7115c8e9527981ae10fc8d650d385be434c8954dd981ae033c6ec527781ae11142a191aca49b453475147c788a216ac2e0926f249a1f1c065806900d647aa3e3cea30c6618c43e3526f812209dc010926e8f8f02346f3829b04fa1f1a926cea31d220d9c319862f0c6203ac0708e51073a379c14d827d249949be3198631012209cc13b80cb03e249ba93ac3e500e212540a78146a4e7008c06552719b5e3b12937c0e1053d49b604882c304ee00bc3168457087549ae29e8690a4d311442f385df01220afc16191e8a4cf16ac91685c11d41499677384971c4d3b367138ecd01ea0d3c0be5263a4263a1a930c64324551a4e34980b6a4bf476c2218e98a4bb489c92e511b8c5a446a92ece89055e3b3292dc0b70d121e1433b8072a4b3054c09d525780ba055409d52558226478c721442f8afa10ba913c2ad244d494e1a7800d02f946b6207805d2359494686e8ede9b9f05546e7520f82aa483a8ddd1bb1dba10fc771524f8d1202da926c38b069e29da925d22f054e3a22891d123016d49260f68690a31318b422084452311448e89182dea48f18b422084451d8a491686e8ec2a4870bbc1395241a4820acc15a8e70a4833a041588ecca31f463c76f4c9d8716327291fc557080948f63168e890c8635a291dc545234548e63168643069e312291bc57d18851a463488236a44318b4221844724411e262be8e888ee71e243b985d2a44b18b4912836906e631225cfc62d173e32741bc8c04a46b0ebc1e8523380ba48ca1bdc34f06f501de02e8076a46700e40374e679d320a14733523180ba4482917c2ad05463a7a8a3c05d228d48b62a885aea45715f476f4185806a00dc6ea81851bed48a602e803b082201c2335c62d0cd5489e15a8e98a27b01748c387350d9208d400580032279461e02e867f0d42461a88ec4492239398e7318238a44b18b45f0922386de2e22910ce5121ba393a8a3d1470d11487e74f83351c2d487615d838682ef03d40d78089069e0cd40bb920f22fa1aaa8a7c011016e453c32f46d38e6a1b4a142c1f10509486e03384a3028d486615b8e688e2f1c0438b5217811a0a1c13952158d1602da909c091057d0a16048828504e947f62f385df23f948460a98dfe8d0f4674343520f81ea04e2906c2bb0705482e044826aa413443c07d81a4a40f0dbc1c652058f1e1bde3c486f69b9f017406a81a9038204e48be86b68da31d8436841838c66023c3168183221e03ec0d280952252373c6f881571c21028604680df05160282901d14d1c6127163bd8706857f07dc15f8276921327140888908a4031cd433451ff8b8216aa338c6710e4d47ee2fe86228ef71df43bd51ef9c6e44a470e47239c361c0e8948e348dab1e24391428386060c7a089c113050638d475691290c6618bc38186d50bd6177c1a247038bd6177c1a283890e0647ec63246d587321b528b1c24106851b563818c0c85070a0c089c1130bd6177c36a91f122c638d489491f307060d1c17582f7048a2b942d391ef15bd45e68f88382a2c71b548f8916315d11b5636a85d70bd6179c2ef863123fe38dc90082ef05d61c0c8bc836f1b4e0d0c12582451c8214d46ce85611b2145e636a91ff1c6e4804175870305c20bbc2f585df22f209141a151798b4e45e47215201a3fe38dc36a85d70bd6179c2ef863115d20dbc1bc8a9314de0bdc572834304960914720853515be158456b47038e060da41bc8cb48e072fe41b78ba68deb0e3438186f4a3ff44a436a85eb0bbe0d148ff82eb15d2480453751ff8bd6177c1a286d523fe2e9c65a920186f23ab28ffc5eb0bbe0d1436a8ead06de0da45fc46d58bd6177c6328a8505d60b8460683831c6a44a41a286d4a3fb155c2ad845b0b55044e0899108a3f70dcc5c851098c5a310a5bcc44f1d6d2dd687e831c8dab2e441b98eac8d2b0b7c2d885a4850738d48c58e9c822718cc2eb85eb0bbe044c37a878d0daa1b8434a91f11c6a44a48f991e1068e0cac1c18245050644240034283811e18b40c191f3048a47c41c1918b23c218cc2eb85e70c62453412582f7034a14d42d380951d7e0a0c5ba91f9041236142ca8d8c85072de46c8820905051a5634a8eaca3f30c0c18e51f79d8a110c76651c9811e47228f9d1f1070d472613a802b221d044e34a81128d2f104401d80728d2b38d434a83790c5a35b234ac367225218b42f585df068a2f72130c31d0dd21c2c3c18624822718cc2eb85eb06a60d541868305060609840898b790656478471a41138d2e47cc13c8e371b7a44a470e91f71bbe036c8e481850316380472681512252387406d91c9031639340d481851c02017c09c86990d3e1e143b086950d8e044c89580411ce2093472f51f784fe09f472f82511d3d1a5e31691f31c6e023c8948e1d23ee39340c3915d01f6377c70080cf02a61a5a8fbd1291c3a03540aa8697a3ea017403786770cf21e143c386c10d2e44ac73881131bbe09fc13e8e5f04963a7a089c185022638020c2c08f0c5a06128fac08f0c5a00d401b8ddf1c02061607d818f030947ce71a8b75a3e2462c5ba8382a3e30b2415d800696eb44a48f086330bae17ac2ef8e9d05ee0b941c3832b068e09145ba85a716da47be2ca8ebea31744a42f585df059a001c16483870706462c1a351ed860a) (ReplayFast.packedGroup 6 0x352415780b70d1a1dd434e844d1c9d446627082f30572484c03482cd1d6a499c3c4911922363ada3c4cebf01da49cc3c480caa23718b49074eb78c5a3a64744864301da22ac0654eb5889e11445bc8d491cce48e476a4e67889a3b0a6a4c451089a3b725bcc44d1d1d138617982b909c20e1c199833f16f247fc75f8e671a924a7c75b4b7989c20bcc15c8387067e0ccc2288ebf1cce2de46a4c3db0bbe17a426c84ad1a91399e27082f305720e1c19f9213010e017470a9273055e388c05b889d25be1a2a6a4c0870c5a03d424b8d491a9a166c33044e185e60ae4909808700ba399c8ff925d016e1a2c3c3871d22363ad4043805d05e6484c15c8e6723fe497405b80690c5a1384907c34f105a4862733c2f32426021c02e8e6708a2497405b868b0f0e1c7422882f32426113c7594e6785e60ae4909808700ba114492e80b70d161e1c38e8e6722373a2475f9273113a3b12733c08700ba02dc34587870d524b8c270c68f0ec21ccc733864309c11e263c48ec4a233484c3168ed509ea4a9c8e99119069e310c2be929b1da5446624f8e8e9dab18b476a8e931dce43741a792371dbd3ad634587870e3a0bcc90992971d67021c7738e93250a227476f4e4f9c42483c727489d875610ba271c1b103663b1a179c5eb0bbe0bcc15d8387068e227427182bb1d7e44742219273237612ac76f489d85e60aec88c862d22362274076927323fe032c73c8ebf0122228c2be8e68913b0bcc88d91ff1d7e0aec88c862d113a3acc86e80ed1d6a032c04888a30afa3a1a44ed11b05e60aec88c862d0bce177c1ed92a51d7e157c2a2889d243303b4065511b85e6453490c844f2235486690c844d1d65392e8a68e4aa433114475f8e6f05e60aec1c38333010e017415985451cc7398c05b511b8366069c729442d855644aa179c62d05e603b4216843d23fe47dc5629244885b0bcc076808700ba18b42168ec72592113c0d391ff09ea49045628495016e3b0c34684ab0eea387434e9256885b0bcc076808700ba18b40d9911b23fe490475f80b70d161e1c38e8ac51d8601ac86e8ec50f12032c15b8e890afa10b23c4c62d01221e244514ac59d7e39c431685e70bbe0f6c2a2855f113622746b28c411ad2032c2c882b71ace3a2417182631589446e1798e71010e0174225844d08a23b1476192411d7e0eac2a280b70d1a1dd438883e7081e3b22179c62d05e610f488d84f52556127c8d2c62d087a36bc8dd511b887a18b4271911d1dce111c221925125ad138e21e91fe85e74a5c31691a523fe0bcc73d8e810c8603b462488a91156032c1a7921885e706c4043805d234a47fc92080b70d1e1d84399862d05e60f6c86e911b09c60d3c62192611891138e03584e324a73a4c91fc0ed25b9138e03581b123fe179c2ef864309c612549298409247d494e316841b19ad446e0d8808700ba02dc34587870e3a1aa4733911b24a610aa179c62d0bce177c2af92d725ca151444d8d65188235a41a786430b223a4c1798d66a5cb1a2c3c386a90362021c97251ff857a47fa8d2c451248246942269242a34b18b42f385df07b6157c8d28e7b1d0239f63218e7d1ad146960d8808700ba02dc34687750d8a0324061862d25ce15146208d69069e0de43218e93234a08ea973c1b1010e017405b868b0f0e1aa4972ce6725c70d3c0bd52e18e1e4b7e3c3871ca5bb024415b80caa5b703a406552d9894a051a96bc62d0bce177c76a8edd0abe190c6b48c491ada22a42c7834f1ade3a3c179c2b705e54b5602e80b70d121e1433b807300061a42179c09104e60bcc06544e38c86138a921c0c9018618b42f385df1daa3b742af8643189235b46b4834f0b1e3a3c9218d6e9bab39a490b8dd4a5a749fc74052d19bbe485c74452cf805a10e292bc0f524ad4b3675f82c9070618b4319862f216e0e82965c0b722ce04ea964c62d1c9947ae1ed91eaa3d3179c2ef82a123d1393685b8e4ca58f05d40d391951c9a4b1619f8386a5870aec93952c18c5a42da95fc62d257b024c21d52bba232032a95cd1c518b94ade6168c33256b165c61552b380d20ae40654e478c5a42dc7234dd38c5a42dc72292171ba54ac674c92171bdd4a962f385df25494abe24f8ed2a55b0b1c91652ab8bce177c15e85af2536156a954c62d087a4a32953c62d254e13d424f8edca4d7017493552898362021c94452a788b2117476e52498e1a4922952c2bd23d14a8e0498436a543024c316843788aa10da94fc62d25194a7631692991ced395e048868b0f0e197c34487850d7619dc043805d04e609dc13c8019005607940f88e5700720044037820d01e6053c18d81291bed4a6e316929988b24a1e24f84f487d7017494342b5856a021c0d8805d016e1a343ba87110c5a3a4473483eb1d1e12ac22c92991c290fae02e862d075615141f58495089e13d294cc4f501ea0cd424a8660a52f18b494ac44f2519399e34687750d8a1a243c286771d32024415f8e8106ce490402e8e67056e079c9198277046a053c010802b06660cd40a28e26a5170f6c21f928aa5270a9c1588e6aa5230b0c937528f8c5a1174946c4f709e14a2e9348e90a51303d419a8660a50f151434852858c5a46fa941ce7b1dce179c2ef8ed50abe4a062a28c5aa42f0adc90b5273812618b422580ed24e610ea93fc5431dd5026e01a809aa49b))) (q (q (ReplayFast.packedGroup 6 0x421e86a9255a49ec64e8ec3087e3b1264ec62d069e3092354c001087a18b43548c9d248e3b1c9438ec2993b0bcc5cfc6330c5e1f1c44ec5eb0bbe0d0a3e3c3990e391aa635482b5000210f4316843f24e20004222843f05e60d3c954825f0c6618b43188edf233e0a6c6f4827d14fd1aa6000843d05e61aa4163926724f610fc75146a985e63a7c00086330c5a17ac2ef862f0d523a848c884411d4a42dc255839d06961c769128b9e8d530004179843f088a3a8c9508ea4856b000421e82f30c6618b42f585df0c5e0ad488e82df085e111c221925f01220afc34b90b7234a0e7491090dd09560d2c762838b173d1a5e316918e885f18b49468ee685bf464c75442b580020bcc13582b523b611049478e92856b111494592a11d2509ae21e929080174a44741400185e60004003800105920e1c22885af048a000416482f324ba002c151826b08a216ac2d8838307121634043805d259a39ec0d9912284d7497400582a3000205f6164838706660e0c1c4805d22561b043c286d705be16c40bdc4510b55002e00082c9070e0ccc179805d08a249ec9308e97001648b419f929f1d1e103c6b3400ba4ba0bcc00082c908a249842d7853d24f63a441c383330b1a021c0ba805d0bce177c73492cd0ab6479473191b722f5000692e82f3010e017431692850002484c92580b70d161e1c354871d001605ec0be826b1d7e3b0c86e8ec5085e00340bc426ba50a021c971417d82f6002c942808700ba497417980012426492c05b868b0f0e1c74316817d1d7e22748df8ec482fb05ec942808700ba497417980012426492c937417ba4c60002005d285010e017492e82f30002484c92580b70d161e1c36686a9058e05ec00584510b5e4ab429e8ec3235a3b22005c2c700d2021c316834f105a05f4005826b04fa114493d85af01961f1c29e80e11bda4ab493c8de482f70b1c90984510b5e4ab429e8e8f235a3a5a000d28524ba021c02e862d0d2e490405b86890d161a343c287870eea19dc36b86a90e3a1b140bd82b500023b0c7388ebf21ba3b148d1842f0a7a0e9c85c8ec08003097c75a92410c5a0d3c62191d3000236c47404001a50a021c1a7817d000203bc316882b1892017489591a300de0ccc64e814f028a3b3215ac17b250a021c02e8697248202dc34787610e661a243c28677056a3b0c733806b059642e4760803b00e610242028495093e137c76342cb8bce177c2ab42b582f61a5c179862f0c620ad4740929d24ae39ea15ac17b250a021c02e8697248202dc34487850dae4974179862d0c5e18c415a8e571d1a0314064853d059632746b6858f0b8e35ba64ec62d0b2e16549228c428597021c02e80b70d121e1433b8edd241e01cc204921908090ad60bd869724ba0bcc319862d0c5e0b2c74c91db1d1e3ad4214806b056a3b5432188ab019603ac1ce8c9d1c893a3604880b70d121e1436b8e630d220ccc0f2922504ea09e416d4e578122446492e417ba50a021c02e8697248202dc34687750d8a1a2c3c386a91cae05ec1a78e7124763afa0bdc08702f5395e2ef86970bce0f6c2af9241250a4974043805d0c5a395c7388e891d7e02442a28d650d2235a40f285911cfb09d413c91249caf1a5c2ef85e707b6157c942808700ba490405b862d1d1a3a047348e57253e39f473d4e578192112c72b83ab1cf13a3634b85df0bce0f6c2af9285010e017492080b70d1a1dd436286890f0a1b5c92e8eb322da024474685b1224a0b7c13c922504ea0ccc0f282349d1b177c2f383db0abe18b48ec85451d1a1f028ecc08724ba4a7c77392771dd545b61ed862d1d3247642a28c4106f235a2759c6970bbe179c1ed855f250a021c02e9241016e1a2c3c3871d24ba030c064844f1d66446613b916d04e53ace74c8eb30a8a48f234bd28505e6021c02e91e9223248bc05b86890f0a19dc9448ec31ce207b493590b91d821a5c7645289810e0174937c0b70d161e1c35492e28d2b017405b868d0eea1b1434487850dae44ac93583730d29446622882f322324a447445119a50a114492e82f3010e01742f585df054e02dc34487850dae4a4488c840924de16c416f8343244949be228926ea50b06c40d392c909c547a68f482f3245e4974043805d016e1a2c3c386a9250a4b8c73852858d1a1dd436286890f0a1b5c228805d2256468c199853d0a8616942d882df244a3b228f4c3db24ba114493491e91d1206c488c840f1d2d49be2d580bd08e145b60f2827922d94986160926ea4bb0bcc74e52578c86171c3168d6d0bce177c928cd6f0b1e155c6b451918c5a4642922c36f05bd486624a84a52512389a907c08700ba02dc34587870d5200040bc516d810e017405b868d0eea1b14893823506664892746ce8d1ac9446e32185451ad14466043805d016e1a343ba86c50d161e1c35486890f0a1b5c33b8e691d124b54039853d0002000c2d2817d046a16c41b482de9c9f3a9424b8e169acf0f6c7498e911c2a0eac8b684970d461c5c1f247c18c5a35bc6b585971acd138674f92391d510bce31682cd05e601a415c84e1087a1f049338ebf01da032c455859911451f0621e82b907b649cc8ff91ba89c30bcc15c84e103624b1c8a692c109c5138617982b9242601a40ba86330c5a138488c914d070e0ccc19f8e4f01da032c04681a10f81393e043805d16f2) (ReplayFast.packedGroup 6 0x375e19a815322793756000862d036a06ac00591151c21374e06a80d7232e3762219c3ab087e022c949862d011e061c07d80ef2252017405b86890d161a343c287870eea19dc32f869d0d8a10cc6e9865d9c2637dc32e92589ba718b4047818701f603bc894805d03da004401b8df1066a44aa219c62d011e061c07d91291bf238542198e6896f3114405a80010c5a38c471e82a701162de416385af0a7a390493c8db18356002c85b8e2896f302d40008e310c5a4a340008e2d01160a9c0058e3f24ee390246dd22f24963a0a219c1531bb90b8e0008e34816b0004089862d05be0b8c71b8ebf011e061c01680b50afa0fae2198ec4816b0b8c05a82b71d110b8e16f862d07d60b8c90982b909c236bc3c442e387d6000431688db05c6024c86e843b1c7600b40c342e391b60b7c92083eb0002044c31685eb0bbe2de40479129030e13841a580ef01f60adc17184f50d2e36c42be92ae9b6344a47488e15036a374234bc05d1c4e3a6474081b5066a44d46d842e3856e18b4047818701f603bc89480010226017400588a11ba2476c34b8e791c4638140f68643066a054c5cb813904c61a7c53a876105c61b1c5fd858f04753746316808f030e03ec07791290002044c02e808b088615f47348df91c2a054c19a81390d3e1d8434780b701aa033c722915d1bad2286000800b0c5a023c0c380fb01de44a402e8e991dce36c4044911d0d3e1d8434788a1016d2de60008e3b0f1201ac91f48db87d618b494685df05be179c1ed855f24820fac000805d0c5a002c5bc8429012610ec01683a30762443c71c8e431c7e199420684470c860f9c46d87110eea1a3405b80cf233e37425bcc5df05be179c1ed855f24820fac00081130bd617a48dd8b79225213841a584ad056e226c0448d490afa1c3476f8e230c86374a6a4c62d011e061c07791290002002c71392651d020cd433088a181aa033c4504b798bbe179c1ed855f0002390c7168e3f0f1203b4321854501220adc46c80ca89c318cc31684e08f13000492a43eb8002044c06483eb24261e245bc8d488f13032406382df24263754894862d0186061c01587890bce177c1ed85549bbf38546e78e449bab00040898e4324e6478a1f5c001089e032406181130c5a0fac6a48dd5030e00ac13b8b7996f215f4939844d1da537562268e3a87d7032493983ea9ba7125c6ac43eb8002002c16f92410192030c089862d0bd6177c1f59129030e0d2c01580ef01f609dc6b380d5019e226c450857d1ca245746f3489b8bbe179c1ed855f1d26227444d43eb887a032406180010226390c7168e3d23c6022c90b82771ba2079406783ea9acf10f4000811300ba359c04480b70d1a1dd434e8db10afa39e47118c471c0936c602e8e271c1a311c7404d67887a0324061805d00da0b2c7348e1501160cd405b91672385334e0da8e271c4632762be8e14988f0cd48da48a19caa45746f7489d9d321514734489b9d3239a470a8643066a2fd2415c49724b11e262f585df068a09223b7c2b11cd11aa62a18e4089c3023c8a58187003e03ec27080ca8baf00dc0a9806e89c3037c07481a485e7454433b42df88a247fa05ac0010c5a38dc744808f01690b2e000862d1c7a3a4405ad199030d002e0da81b91c4a44a471f40018002033400580b51bb20234003826b8592114495d40b58016000406a8e4a8017000406b80d5001602d41358e4709c23a92135c0b5001618b42f385df04d601a415c927305963afc3c48ec5089a399c2be8ec90aaa14fc6b242cb800209ac15c9273016a0334316834f188620b4959844f059648e491542cb8002002c066826b0c5a20b4959844d0bae179c2ef862f0c62092c29a8eeb0aaa18ac61f8c410ac6311a135c0b50002033c00580cd0c5a179c2ef826b1bbe3afc046919f1d8a15f46b688a1057e113406582e71ad616548d342bf9ce23afc31685e70bbe157c76185451ac909ae05a825f0002002c06a862d069e310c15f83db21ba09ac91c857d1daa42dc728426b8c5a000406680b5069e20b441580d50016035c12f826b01960b9c1728c45180a16e43b7870b0e120e4215fc62d016a0d3c0058c491886179c2ef855f1882165c15ace8124fe3b72135c62d1892310c2f385df089a3ad42af8c410b2e4b4a05ac00101ae002c06a862d016a37647238e9f1d523a0c0468ea5057e190c735826b1d4e35a2135c00101ae02d40058dd9011a3a0c15f82ca816b0004067800b01aa179c2ef92b11ba64b4405a806924260ae47498eb7089a3ad474b85550a7e48f205ac001019e375406a8dd300164ac4066862d0bce177c05a826b25ae01ac92986431ada22ac06582e724a109ae31685e70bbe0f6c2a2855f113635a43219252816b002c31685e70bbe11342af92430a8a35a405a8643081e3b9205ac62d1aca35a4669859108c21f02005c45123fe000406b8e9f0c6618bc3e3845123fe000406b800b1d3e0d3c31680cd1bb2023441580cb058e2272000c2f3056a001c15a8001087a0bcc2c682c907060e1c2d785ab07120ccc2d8826b24f6091405a92cd05be1aa43358e7a8d53017486942df9d461104752426b8b1a09ac93d8e9108824b3474942b580020bcc319862d0c5e0ad4354911d05be32741a78c431892166477390b7073a39541c58c04993b0004354862d23ee43748d246a9856a)) (q (ReplayFast.packedGroup 6 0xe0c1c4914d1bbe0abc16f8ebe886f00043c48e2f05460b7c71842cb800a02d4162838300d20174319862d0c5e0b8c047914b030e4784077818307420744065843d086e02dc044808b059510de00282c5070e0ccc02e868d0eea1a7421b9211027110de0008722830718b4047818701de00148f082c5070e0cfc19983830712484c034805d229a13840c18ddf017e10f404486b3016e37d401b9146816b00142f585df016a10cc8948dd3068e4872219c0d701aa001400092031c5102d600285eb0bbe02d4150838705c644a41a340b5800a02d48f883eba2523b8400240b5801200140008e311c7a38b405a844108864b3471f40b5800238f4045800500ba02dc8b0868d0f1238bc3ba82c90d8a44ec1c34009800a00042f585df05760e1c3818346800b000431680051c6e023c0c3802d07d6000400291ef1c6e18b4047818701f638040a980b51ba647d4089808b001239c49098e8911b615f475f8433246206dc0d48e4d1d8d10ce21e843f255a3b0a004c001000a47bc00481b7035206169648ec6801302d40028e9f000247bc71b862d011e061c07d8e0102a6374c6ee86770f0a1a6434482a5011603bc02e80b7027610f4220849509ea3b1a002c0b5000218b40c28093000a01a490988db24f6002421b800a801318b486e8093000210cc0048e3a886718b404984330012000402e862d1c62383c8bb8e4301ae111c05b868d0eea1c4422592bf07460ec471c840d07ca125424b84f51c7d10ce000805d225238c48bb8e4301ae111c05b86890d1a1e143ba86770e22112c95f802d07460ec471c803b081a49d2002c62d030a0004002800b08aa13d42518dd4800b02d4949862d030a43740498429000200148c88e3b1cee035c894818701f6375a002c0b5030a18b4049800500134b3c0c34005a52610bc214800100ba390c7188e2d0cca111c06b844b257e0ec471c840d25aa00140048236885f18b486e800100ba115c93692bf005a0ec48878e391c6238ec7168e2f0076103406b80730cee1e1436086a9234506160008113030a10bc90987892252334c0c2842f24261e24316808f030e03ec05a8dd32252489c219805d0bae3b4c7118e051d2200dc0a98089228e02dc21e911d250e3b7a2ebc185085e484c3c4862d011e061c07d80b51ba644a4913805d0116175c05b843d2376110422192871dcd175e00081132426197402e86890f0a19dc2f4857d0bae37e22f4c6890f0a19dc02e85d71c1910be2198185016a000431692410bd244a421781b500164a64710442f816a061421992410bd218b4047818701f6374c8948de5030a490405a84330bd2023c8948dd30c5a061c01580ef01f61a542f585df069619843358441088610ba335d1c9011618b4047818701f603bc6e9912900ba02dc34687750d3a19ac045805d04f24894893466b80ba385c6fd8c471cd51986316808f030e03ec07791291ba21a5a2f4c0011c861e247188e3d1c7638b404584430bd206d400584ab1c1d17a606b80910002044c02e80b70d121a343c287750cee1b5c36285e91c1e0cd473182350b1e079473e45e981ae024400085e9005603e413a82771be609e405e8ddd05b6053c0ab838922ae38a22f4c06b0122000402e85e9246601bc7158033007607c401883af1c7117a6035814f25b110ce0c280b50002044c21992130f1244a46e98cd30c5a489c94a85e883830e2c0e045e98f1218b4047818701f603bc89483db23760004089805d0bd2022c05b868d0eea1a7432e86610afa499492c8e0c8cc301746fc882b1d25197664e8e268bd301747488e231c0a3b7c0448153092e4b2a219c185016a0004920866b225210cc005844f1ba910ce05a8185248219ac316808f030e03ec077802b2252374c34a928d030a490405a866b011e44a46e9862d030e00ac07780fb0d2a0f6c8dd805d0bd202dc34687750d3a19740c280b5248219ac89485e90c5a023c0c380ef0bd6177c1a58dd307b646ec2198661239209e444d45e98bd2177c1ed84ad0bce157c0458ee31c463b7c38684971125226e1ed85df0bce157c02e8d49224e44942a291c506d2398a330cea3243e385c727808b0cc110ce335808f2252374c3168187005603bc07d869507b646ec02e84331136228404492488d2b032413b8d668cd70f6c8dd80010c5a390c71e8e2d1b62151404580011c62035c8d68e40830b0004316845116f2061403482c7255a38ec047914b030e032c07d8de8830b2de422880b50d2a44a46ea8451030a02d45bc8695225217ac2ef834b016a18cc316862f0e3a42dc1ce4185816a11445bc8695011e44a48a58dd30c5a061c00f80fb1bda0b0c949805d1bb239a40c28e131bee39ec04481530cd644826ecc0b508a22de434a808f2252452c6e9862d030e007c07d8ded058600b49498de71bae37c46f78dd89be3106c2004def83da022402e853d24d6468c22086c91c4a381c39a833502a6461a6f6cde90195375e7108dd71c0537a63198de89bcf37e46eb8e148d2b4a4c000862d1c7a38ec716928700024a4471781ed0226022c71880d700ba18b40058e3f231249ac34a85a50b6244941318c4896f31144319862d16f2023c8a58187003e03ec6f382c7019637a607580e10349379e2288b792252375405a8dd30c5a023c0c380fb252647ac16184331bcb39e46ecce231c0a) (q (ReplayFast.packedGroup 6 0x2a604680a88a6b17dc29a432d8bf20cb2197c5f9065d10d604984348873024c21c424980d2092213bc09104ed09c6048827084e702441394275812209d2269c62d09a5135631684d489af18b426b44d18c5a1342200c06b0801052e033814a829b019c0a6408180ca0202053c08d014d05260338148828f019c0a345338bee14ca29dc5f70a7514de2fb85368a7317dc29c432b8bf20caa198c5f906610ca62fc83288c5717d43154181811e0602201c06b08051016035840487ff01ac1ff400588520012344c0011c3d19ee1db90ca88470134211466b80d2426a332c0011b8919860008db68cbb00046de45e98002372a051c1950145175e16491e689eb19ec3ba86b70385138e033815f2281138607c814580ce0512255c04f22bd110e1ad829688770a9c06c838b05b510de8c086cc8867011c06d915e8147023406e80a2885f13ec0ee440780d6101a1cfc4f109e6120c26b43978da21ab21bdc2b100c206c41bd912b0d8a1dd437f41e5873e18e41cb40058012079415d8383057618b42f385df05ee00142ab8ebf1ada1f042ca8d6487d71c0439041e580120aec2ef83830c5a179c17b80050aae3afc3e0859103c902d63c286a680133ab400480b50bd6177c89483450c5e18cc3e342e3810a034c140803f012d0b7e00892010d9102d600080b5049e36ea15fc02d07ad02d600491290bd6177c1a58ead0e3a44a415f82e505ee00148fe80b51d7d0afe15f8e1a8597019486342bf866a39ba004ce351d5a002490986330c620afc16582b5049a0a5c1a7862d1d3a29fc13d8e5c8597498c00442bf8012093c15ac0011b7509ae04890b08477013485a40099d5a00245cf423788b2157a0f2c58f1ad106d6030823682ef01940bb41858a06077205bc68f016d05de25984af010102c602380db22e5002e0308176801338d40048091056e09dc01081830012097c05892d1050a397c01f8e7100c20b7c8fb8ebf1d8a021c9208091056e09dc0f28ec3075615140058e1d01ea06bc008865f0f0e1a2c38780b7233603440c2400b800236f40048091056e002c13b40b18012024415b82770042060c05840b5816a473c2cb858f17f5060e076844d019502d63168bda8163002404882b704e6177c05a85eb069602c205ac00901220adc13b8021016a04f60768113889e032a05ac2df0012024415b82770016177c2f3855f000218b46d98dcd1b86446c6e340b185d61c72005c02b004217ac2ef834302d20512004c009001649540d881af09c63b147448ebf1c3a12ac2be82be801702d471b81b5001602c470740b5836206bc2718e1d016312ac0c1400981620b7c92a80b502263ab42f585df06960024316834f04d639e47118ee300c207b407a8335172e2e4432185971dbe08ec22c84f50d92125439a86a1027909ae1a785eb0bbe0d2c316826b188619742be83351d0109ae1a7862d1711044e75685df05be179c2af80b524aa17ac058834b069e044c73c8e231dc61c3419a8b8e822702d416f92550bd6177c058834b069e044c2ef85e70abe39bc19a8e211c4e197494041138bbe179c2af8b91171e15f415a40b585be49542f585df01620d2c00480010c5a36d47448e691c2a3a6403080f5066a02d4089845909ea125409e869f0ec21b1c1288e5903ce08d2089c62d1d26190c5f040b58c5a179c2ef8e8f0abe22745ed40b19d0e0b7c92a80b5022602c4072862d04d63b1475f857d083a4704516426ba4aa0d3c072862d083a47044f4418785ca032a089c0b101ca044c5628ec28227177c2f3855f01ca019c1a781131cf23b4c7718545257220dc0bec2e70195044e1a785df0bce157c089857d18b63b648dc41138bbe179c2af862d1d023b747758543188102d674382df089e113405a8ec51dbe3b8c1a7864324f902d605a8ec71dce0d3c2be9282816b177c2f3855f1d6a02d416582be816b18b41a7923925a63102058c0010c5a36f46e28dcd069e48da004c009055a0aac73840098ede3a22002d1fd0b4d000600280b500120b141c1838707120ccc19f8001016245348ca817d08aa1382058c001001210bc0024001800a0b8c8c58009000a000436582e3011e0b14034914b070618bc319838707420744065845d067e02d470b81b71d490006171800500120b141c3833f06660e0c1c49213229a1384000817d08ba3afa004c0050c5a002404980b12252061c016843b01923b82058c26b001302c4004800507d6001a000c0b50002044c8ee857d23bd0fae002912905923b820bec62d011e061c0779129016a05f46e781b71ca505f670881ad1c4902c600480b5015602c4002800100ba38b4718817d012244bc160827704f20e0c1c381e522b505f600080b5015602c4002878902fa38ba0c1c45d254902d600280b507d6060c217d27b0d95060e00280b5085e0fac1628387067e0ccc1c183892426024c316914d05c6061c0c184e101de115c6ef82af1d7d10be00284332586374a1f5c0b5012618b42178187005a10ec06483ea885f02d4135c009000a00047168e31054a10bc00340b5800a0004089862d016a484c1628383070e0e24199833f04d64934219808f030e374c077914d05be377c165c57d1d7d09ae00280b5058a0e1c19f8383242618cc31782cb086e023c8a584430d960e840e8826a888718b421b808f030e03bc00283870666) (ReplayFast.packedGroup 6 0xdcc1c74f7787320b342db47699e5640d420690368da31b443b44f718c223b626fbc50b0a521d166fb87449ed70234048858904520a72779c21d05293bae10e83309dcf414c7c3827d20cd3b962cb8fce9dc70a047bb4ee19d12226276fc093011e135276ec6110c553b66328862a9dab075c1d0487590ea1efa769d0a70c8d3b361bc8e1e90eb3a8c43a4ec98b0a1902763c7790dc60a0a762c11122013b0e35386e69d83088414a4e9f86b6023404882f11d3d3ade046808f03453a8e1ae808d011e3a8a75ac37921593ace13f827b1efd3ab63bc86e323f13aa67b8827d203d3a9e28585289d4b0304049838700113a8e0e981a09d33098c2c047b98f3204443dc4e978c1e43a270ac025029a051470a8e991d2d3a8633785b49d3f161c14d4e9d84c60d5c2c086fb8d661bea74cc0251d12053274bc4b9114d3a0e741882106de1ffa741c36906f22162623c43f188d3856012814d1d1238540978809060a3a0c749c6031d251cae39587909d233a4419c4e9386721894748c6730f053a3e12883a09bbb17e46ee4e8d8b223fb2744c093011e3a1e24184d69d070de44554e8186ba07340d04e7d839a0e6a73dc08d011e073c0d04e798c060c141b490f29cef023404781a09c2b00940a287bb011a023c0b18167033907fe1ad8e1483fb07f40ff85f29ce302941b1915e9cd713ec2794e6981da11ca733c11f06610a1e06f828722e5398e30286469cbf11342384e5d9f0e00f47d64e598e0a1c1c371877b2141395e02580809cab15c42b68cec99cb159c2b5856319c91e2e3c587769ca7142c8574e518ada14b4727c73d0c453936285852a9c9716dc723c66f0efd36f66de90a29c8b01540944e438aa20922343c687012d390604882c1019538fe32f86789c7b017c9654e3b81c605c40404e398a3618642f9443785460b6c21b920a9c6f0a8c0f4827b04d938d6223853f07cd38c68c182dc9c5f1294716c101029938ae24f8e2988b21012701c4531c05389e187836106550a461488e2581be45ca711c4fb09a5388617d87069c3f098c2c8905c9c3b0de48834e1b8a1214a270bc5490d3e1cea70ac2eb0741384e08e832a9c2308741944e0f8ca21902706c61521f1381e24184d2825b03ec0c04127825a005c0934e058b22191a701c3b708013806368875a87b3193432043218642173c29543cf879e006c1ec4dfb80a637e61d883d09bef1afc18e4df584520cba6f9c1411be3186c2564def8c360d126f6c65505ee171a6f4c359044a0cc26f3c6530c81379618083730671377e2f685350a6601641d983d09bbb0d643204dd9861e0cb26ebc3590655375637c82fb0505374e26c84d29ba3074c1cd4dcf8a2e14ca6e6c65505ee0e826e5c7790c49371e32a86409b8b146428b80309b8718946dec9c5071d36ee11283289b6f0c0c1ab4db583e209c26d9c08b011235226d8c77b0eb5359e17583989acb1dec3124d498a16160a669c0e100a6457a64ec6850e1d311e1d5840f18830f9c5edc2f300e52e7e0758112971300ec06b841100e52de601d840d07ce0bcc0384ac5958a3c7c0678f6a958b03540688ef289d713ac46dc48309a122860808180913b02fc05e85aa8e97025c3a581c2820f041c0c041f38be607cc0188517045d226e24184e509a1224e07d818903011c8613d81e90e411d560299172851f447c0ca804f051e1d52415c75704b11d5614587548f8f0eec1dc85f28f830d84194478d80a61e2638583d08f0f113420047858bc218aa3bec30f06511dd6027917289ff13fc0f14771806a01bc33c868501311dbe878838c8edb45c48a1476380ce032a2e2c41d0101170e2e285c30c811d86284852a8ebb033c01a806e8eaf037c028828b22e504f615d813c8d7b07a413686bd041d1d56092812d01fa0ca23a9c3a507c91d4603385d68e9b070c04c874b8d0a1ad23a3c30306a11d068fc90ed06a11cfe02b92348e7311341ff4737863a1b8c382838c8e6b04ec86686668e67113423747278232084c018472383e608ba1d4c3a90a4d0a6628490ae852b0a6431f82948e430a8c864826c8e3b03748b9471b8056040c195822e8e330b240654711a33a01ba386c6c5071d1c2e1da83b30be51bfe37586e08d7b1af4367403f81a600fc14086fe8e1303ac23740a3809e028a381c1470693186c1a14341868217941a44239847246a41f34701836645ba37fc08523091a4603086908b3b0acc2ce46fd8882466a0c1c06b0305026e042809a8ddf0aac8d7407380ba01ca037c05d00dd01d602e807480e30174038423580c208d2136c08904d905e6043817887d3018c1f443e780c60f9a04bc085012d0f9603183e48473018411c413b80be04ea09cc05f027110ae045842a8133021404c46e98efa1d2a36bc77d0ddd1b463be873e8cc71dd433146cd8eea1d4235ec7750d791b2e3c2924e8cb71e1432d46c98f0a1c6a362c70b0e111b0638586fc8d7f1c2c37446b98e721c9a359c76d0eb91ab63b6874c8d531db438c46a78eda1d022e9c78d0ba51a863c687568d3f1e343a3469d8e021d5234cc7010e6d1a5e39a87628d2b1cd43a9468f8e6a1afa346c7610e6519a63b086b88cbf1e1c32f45d38ee2174a008c6690021199e33380108cc7198c008465f8cbe004232dc65b002110b6030842c88ef024423b426f812209ba345c0eb2181))))) (q (q (q (ReplayFast.packedGroup 6 0x398a336c66d0c454b062c292c0a58f0dcc39b52c59c9e42d2910d2930ac64882961c05907a94b0693084388c8b165c30286449b970c043b98dcaa57717542ec8554a5731a5438a52b187c215ac312877f0d5a151a957c3010c1a174a956c50f0b2e48da955c2f707314aa68959264a54f18641a352a58a2a380a950c5150c324a2a94fc11111f54a761048b7596ea428a942c30104c10c8e312877908ce1b8c7268491064505f617c817c965b4a14596529b8ae242da94cc6150c5502a602880a8a52f082494ac3010639432e1de90caa527143c2cb857ea523115c065528f859a0a5a946c5630e494a2e122855aa513006c8af528785de49f2942c59716494a0e1df851ea503112c21a527f8c2e1552229c3b708a610d2386c70d0f2949f6110829696eb0c045ba527b85060c7c1808b8c8abb157431252798ada15c459c52778ada15c450752758ada15bc67a4d658df217f46b2527386d236f2433d16f10cd49c61b98dbca4df00b400d8128a4db17d43278640a4d712140185267859a0e42932c60906e6191a931c2450ab145ee28785ff22f543b687687468e870dbc8fd90e70e8d1ae635c8742a1fb0a0c87e91faa4c30efc1d88532a3d717fc8f5909aa4bf159c392525d8b2a159c856525981d611d292bcb750c4d495622b85aaa4a7145492752518eb21d9c2da521985d64862927c6110aa949362c8859719d9492e09a8fcea49316442cb8d7aa48f044448752458b22165c5b7455d8aba1de2921c4870be5160e2858583216d490624381431be148fe2cb90aca47b044447c43d98bea0f6291dc5d50c81383e2fa8e0ea4730f1c8454e019b6e43b48fc45839c02160a3c5c78b0c4948de1f08546a45f0dbc61c522d8b2215b485451cfa39e33ca915c5912159460e8c190a2a44f1acc3c98646a44b16547314d718ad635c28ebc36f23ad1f968b787e4a44336c4392521f844214ea508ca110ada283a728c3c71ca14866110829ea42f15bc85b52118586171a20cc41904ad483e1bc91ed24174814323520396de165c5be51b9858616aa89ec561227938763048e1c8e9703443a5472784461c9a38dc0f90e35385e2b08e168e53158c3944eb381a246e2754ceb31d51480622784f2a3bb18048ee465f80c2197a72ac5631ca947fe15d92da8dfb018c37e5181807a46028a6c6552299446608091189c270d8470951fd8ac2386a721c2c71c8547de1b990f49ce303847384f6b86be3daa8fac11d1c4d47c6028822ea3df021c0448db6a3d736c431251e98bde156a8f2c5bb1c8e189a8f1c5f1068d47862b6856718a1477e84190870afa414a8eec47b0935476e30586010c0e368a8ecce1b0a52142c6984d898ade15a42b98d88a3a7473c678858f19ed473e2ca859119d5472628a855499df15842b7856d19dd33866738ce519c1133608484cca38b05a4158c42701b508d60f382b10469470e02480f902c204928e0c5f30e1646ee28e8030a15317f4854864488ef0ebc39c41f783ee11da278c455099e13c28c7c3630ca6463a2d3c1ef049116962d280c90b4d1ba62ca86470f221b5c37483370b9e152270bc5091c36165470b47298bfe142439486228bb7176c2ea84ac8ceb19d432251b9807a1d328dbc1a901b238f28d2c1a901aa00dc8d251b5836e125c09d4139836e04e28d7c1990c8146b62088ecea35306a406a91a48327064c0c047118e221ada8c2c5010c81197e04481ed0cbd46060688098a2df45bc8c0806b00ca46147a151a79c8e16d28d2c15509ea01ba8d1c5852141467e3bf86268d33137c34c86a2a2df4604035916ea3371b54249519984c642728cbc59506e6398a3b8c1550ee146562f284ac8ee303543b8469183da1a428c9cec30a59454e1559152a3231e2c8fd518f8b0e19028c5d1cd21d546260028664a30f13d491951859e8e102c7a051838ef21b8c87551818812008c00983d0a2f718842e98776a2ef145429a455d8dc60c8a2acc55d0bc215627ffcfc702aa3ffa8b7d16f0822103483f516fa0f2103c83e516d8b86096a832d04f04fa41928b3c50b22c31ca4313511b83ce446a324c36f0c9145761d5842aa2b704ac0b951578dc60c72763c5090a4d31067638626801f08242964003801e000c620514d86b60bc41d04fb380ce01947d951478c2a3b628a1c5890c814506919867704661b2a39bc3010e6d2de61d28b78a27b1d1470d513b8b5615727d9cf991f663be403380651e0f05447834fb380ce3e640328f1a9f333e640aa81571f1d3e667cc81531f65400e0aa9002a26b031403480670682185476c8382a2570e34894c6c50f29449e371831e8f6b1ed43cb512380d6019c0328fc91e860554800512180d2019c1878346a23f01ac034911d8a2a156a88dc2a50d2143ce0d781b121e54466252911582d2051a883c1e7056606d206dc04701b60202878c1f5080143a616292c4899b133488650d3890a432e1df85f282bf057c0a350c988ae0efc21a50c78d421b82860c9c1022224123dac1110f691ca63bc84670a4d1c962ff86208b9b186c2f94321878e0c8424985cd0ba214ac761831e86431c9439486a70d7e0c8285bc3c7216b142c2934e038906134470184aca1633afc16485a68eeb18fc0d08775033d428628a85329bf314d429980591bf1426e2c7850f0afd407e1e583cd00610afe00b82be9eff) (ReplayFast.packedGroup 6 0x219c8b78b751001086628c82190a6950760d281a101f63912a0dd3b10e1150669d893a8a82f015c0944cb99d124ad40184bfd97fa32e2a0ac653039e4822a09c51920894e7e24283c0a68b186c9a251dba3b64e7aa04c361034a068408c9408a8230c3c71c50c789ca381a78dd0251f0e09fc8294f079f323c6c7838ef8913f431c2c04661913e1982a07d1bf0011503613d838ca81709ec3a352438c2e490aa04c08f00614fde31c81a4a08b161429a405b8236016a771d0451dc6405a754cea9208e3de41409018a593024c9fb52c1a5824b2499794078b0a377c268844b25dd501631c85c6a8070dcc1b78a5ea8030dbc1a94b058dee1b8c58291ed23f22bca582cb0516ea2e02996c5e326594ffe2ac93990cf54e860bf93a084e70adc13945cd89061732904d2090c814ff69e393c90b8d418e8318f830502408a9fdc0590a6507c60f88274a7f304040a2492b92962674495891f1c03098c7005209a41206829fbc3b100614fd621c8517076214e29f9c0f102754fc6178829e96ef0b241c342c1858209da52dcb7714b54afe95f8008a7d7051c1a353498bee4fac2fb93d526914c4698884d6a7df0b242d74de58c1237925fecc6b06d22ff29f6c36f071d4fae18785cc8e071c0c1a052b5891605fc596932f09ad2c9e95a8b26965b1344269843502fe07d237fd2950dfe3792593c6270cea1de459386e323f22cb29e3d3c70b8d3a462fe8e9121ed4fa613190ec9757186482885f2972b2e545d553e78572155a9f2c36f17054f8e1b48c64a7c30ebc9e653df9826098c65a53dd86d2098c5fc53db868e4f6608285f2a7af02f41c14b77962a098c5bb53d58c36490a9e9c5350bde0ca29e8c5350bde145c28c832f279f046401853cd86220c4c0185051862a41429d1c069018a4e8a9e5c4a7093a17ca9e4c0bd017e16ba9e3c45108dd37ce1e883af1be5414618b80309fcf113c237400ba0a240ec7e58fe7001641ca9e2cf0f092e3d5a855c6531bce171c88580089fd317f48554c119fd2415481f907700163f3a33ac5fd0ce92eae608837917554f0e1c18342a56b42a48c8836f25692cb6606859718152c9e5968b26a56b4ad461644878c36121c18b85f2a78344340d153bf82820d029dec11d066137ce2658df309854eee1b78373170d4ee61b78350a76f0da44a64b9586e60dbc5ca520586de0d44902864aa76b1b5c3c853b38c2a4eb207ec0fd01fe17ca9d8c0bf03c54ebe308855aa75b0c5c1a141cb8396032a9d5c1a3249239129d4d10d033943b68fc836f21d94e9e75691faa74b0dbc91253a380ce0e0c1a053a18916134a9cfc5ff1ab14e76110829ca73716441b990aca6e300949b853998c2e155a8c9d19306394e5e2fe86011ab54e562fe860317f54e4e716819ea723158c2b68b6ea71f1654843538d81c21d529c5c58b24d94e261d7840296772dec2b78b3aa70f142c2bf538584b6395c12a53838aca367a9c0d30d0c414dfe32b858b1bb94df65ba8bbea2af08248ab537b8412495e92b85cf1da50c8e3008322a6f318642ab537786e60e329bac48521a60f029b9c0bd22e54dc600a81291d6d48de2c79236a6df119c90b536d86e6164416a912aa6d744a4323470d8e1a499297cc3c719914a8e95192f8a6d315c458c53678c2e17cc8ddc51b23754cae28e932aa5ab4b5401852ab8c2e47023c5c5fd0f153b4e76985289c9b195495547458e8a39329b2c213044600c29b1c619048a146c1f7855aa6c30fcc2ad519f85920b142ac51058c364412364c4851c711a0e36486829da71a9c8cf4dcb8c06372a3b2ced30ec94aa61b9859125514d7e05b868d09bd0c860888320a493068c0b681a09afb49246be8d82a6bb0c04088831ea69f08249a7535b82ea067a9acd1f721de4a52913d22726af142c2c0535586024d4e1048df69c43388418f5351803200ac094534f860244f29a6c58b0c814d2e05f84f2a15742ac3125349890a086a9a3c2250a6d4d1624285f2a6871644973422d824208b419753418c56184c262533f884a096299ec71d2677014c0d15339a03e14ca99bc59124c94cd616a85b6a6670f3429b53318bc6135a6bec58f1af925b6088896ca65f115421a532d89064b8a993c515264d4cae11f855aa653145429b532787ea49fa990c61926414c962c29176a647161429d532187ea156a38ec19f0e3a068a98fc5910b694c7600c802f07a14c6e0268256a633089c29d53178a1e165c2c046e98c121ba298ac6eb04624c4e1808603066d4c4622a84f2a61f45bc3cf530d8bfa180c2ff8bf4a617146410a8538a613115497953078a1e163c2c053058ab6155412185aaa60702ec0638472a60315cc59b52ffa2e6069297ec0b903c639da97dc6030c022e7297cd0dd25ad03760cf81a301ba078a97bc2b704e14bd61138536a5e70ec421a52f18bfa4402977d2c908694bb631b862aa5d7186412285150aad4ba62c283d8a25744ac32352e79c9647ea972c5950ace16d2971c55b0aae116c1ff52dda4ca0dcc89552db849a156296cc2090ada455e2fe915699c74b642b6857319c54b666c6857119e5455e8fd90af0ef2173c8ab52d7828a12b296ac6190a3a17ca969c30122010f4e02b83d2a5a3146410a8534a59f17f42ff8d36a563143c95852cd8c2e17ca965c23f0a3a0802964c58524c144c62cb92932262)) (q (ReplayFast.packedGroup 6 0x1f342b1856b0ace2aac54c8ab1044a161419685350a764b4480f80fb154e417e2f684d309ae0efc9974f8b8bf25042397c4df02f245543974f778b2a386c89b846706ce1d9c7bb46d18b6a1b442934235a15a4b9c1b3823484df42348358f8b04de09f482f544786ce08c41a154458d5a1e4aa21c3590ef951061ac943f844a1df2a1ec2f70caa4c942e384510b5e0b1c12a5137a44a44dc8fe53d38a161a9c35993d30a5149461ad82f10caa0e722bfd2510afd50ee2a2854120fd1cae304872b21e91a4e1d5843f00c6022c0d7869307d610aaa1cc3a7008a199a92dc05d24b5044e0738065022550de21f83ab07c950d607981a702f150ce21380e71fcf13dc7f35427a84e1c12a18c60122050dae1b5838ca00701ac03485589e8b3f2c8018f44a85f45bc42e54278dee507aa11c61f098d507e1818352a837186c8904e479c8e188aa0ac49720753c860a981511e41501e03480670bde17841a353fd8606174a39ece1b0e7a1c9271fce3f00e54f561828369066d4f4e9ab820304be0a5a9e3c5870caa0bc42e353c3a2be0a7a9ded4210bde0d2a9d7c61922410b7e28a806b00d24eba11ac2cd0731079e0f382df046948661ad92189c2f181470b52f582a24bd29d5c36127794df61ac8dcc845b0d84116530b8b12487a10cc5890431057e07c815ea28301848a050f3834e43ca380c0870e01461e06a9186a5eb06a49f952efa79a384a960c05721be0492955c049010138461af8e10a31314cc968901ea2c70d7c320511f80ae0f42710c3130655380607591e69bf338849f64df3862e0c5430c911f0a2a4d8c80f92f520a1304602980570339002e2c2800b06c208949e94b2d86de44aa4cfc08f0126135a496c2f904a924ae82893d48f1b023c049839f1dbd04fe09f83468f0f0ff42d0927e801716142fb800b06c60884177853b0a6a0a7c2f385ef0bc21e323b8c619048a4b8a1c8c35d03a6373215ac2630e8d07ce29d85350a2e0f420c6c19d1c5a05ca08ac5ef0bc20d12005c5850bee377c15a930b2632468c29d85330bde178428b800b0722045432985c708c616bc9f79162822b161415a93192346002c05285f70a7614cc2f3818d27fa18e408a941b283904562c282b52346002c9fe86390bee377c98593190a7614cc28b83910bce06342f085ef274607cc08a8031011e02349d541f3a74618e475b81f3027e153e1a38345094f09041c143918bce06342f085ef0406129c32985c70b1a4f2423180a50b5e030406282c703e64ad49c281cf022a06740ba892c831b0d7432a8de727f9002e2c282b50a6617842f7853b05ee0b9c12593c30b0a0ad429985e70bee377c9859319234614ec1018517059a0bdc2538de700160be48b982510bc2063409480f909921e1c27b84ac831b153c0c681bb0992431c1c8454f833a4fe4495400b8b0a0ad429d824b05ce0bdc29985e10bde4f0c2c282b526320be48b9853b0496094417382f70a66145c2f38203261609d48d18ddf0bee0e042538de7039e153c08a819103ea4bbc2d784d7029e058c27b8c11001634643218fc51ffa3e0c3b88f3e8a9f073c0ce8173096638b2253d41f1a1a4ad45968cb903ea13ca15ac58521be0ad432984a70b8e118c2a792350b5e09044cf8057164e04a24cfc2b50a060ad49c6899e960b05a41a0454f856a194c2c284a7271a118c2e392c121be377c2fb8b05282e08ec60283810012096c12e81ef058e14c418c85af0a9e17ca602c35d03a60692582c5f70b0a0ad432984a7271a505431985c721be377c582805707a200bc28b83190be63014259861c980b153c593c16f04b52c1615a938d039e267e86f819d221a253627b9406925b346468b90f71fd21de4582836f26fa2c221c8cd191a2e43dc3bc87830dc61b141c88b1f23f23012253c2b505ee0be425382e7274624b41e88029164d24b600a8b26894f0be417382f7056a437c2c28ddf0bee509c10182270a620854128824b07a237e418c91890052008c1d785f30eaa0b3425385590b42032a253d0df0c3a12cc25394170a0624ae0ce8f0702ea24ac6f9894d133e2484700892c9be743dc3bc8783160a1b141c69377125f0dbc4974b2788c6032a15ad0df0b0a17dc15a923525564f1c9fe86391be602fc9c68709284606940d08203021a4434a0384d91a4a348c65f85fd164e15742b58b5e9be7161415a92ab1bbe508c1138fe71be550b612085aea847161491a93fd0c5e17dca168534a5570ad417c8755255548d62c291770a2a0914a10822724694aae17382f72556092c26584c307064efa955c2e705f20bdc86f85851bbe17dc29a85e70bde17843c480150026015c95584c3028250661c18deea557032ca119418856b437c2c28ddf0bee0ad49e38381285e080c1138531042a507c1e88df9063200a4004943125564804a038d0ca863161415a942f0a6237e46ef85f7278e0e0400490df042a0c642f9861d1a1a1284a03542f8bee161429a85e7285b17bc2f08789009a0972a15c0c908dd4f1e1ae8655278e07440709208856b437c2c28ddf0bee0be417394270406089c298821504a2507c1e88df906320ad4014870b28564aac261542ba83e1874686942989d6032aa13c2e70b0a17dc8bb85350bce17bc2f085190f1209240268258a84b134468654239fce1344225846ea84318642ad541f8fca) (q (ReplayFast.packedGroup 6 0x2340488ec0906b030401388351106534c40e94d511ae0924a6b887529b3215ca3a836910815356a6988c929aa535e0608386a9ab024440e808d10ea215c477837329aa093c12682951d521f7aa6ac60911c6142c2ac858d10824994182878f0ee611e4453c99f114d47a62f291e8a9a7534c03f84bf018602e423754d3802a02e416553318126023c99848839116383430a92990c9e534c43dc8b310f6158444154d3848a532aa67c5af20bb165c82e52bf86c61f12820c0c107053c4e1268ee2909f02440478f29069e3c4a41ad4cf257e030c0608093012220d446b88dd106e451c1c1885106de3d3c70685ad2082233241ad4cf257e3d0c29f88350aca1584427886911d2534623288b8909f451c70680c10706030c2d688eb10aa20f41b78f52906b030c06088c9119620d48a38383109e0dbc7a98e0d0b59533e95f8f432992150c46680c1070e3cc2a66c0c1018616baa64c0c1004e0924048808f1e523c4c1c38f2d10ea52fe1a78f3390461ff41b988449e63385406080270492030c04885af1e6241047998543102623741bc88369e673ca42be8f32a0833cdc2be8f529e630304013824901263d3c7868f3120820cd440952bf81824afca5f8619070d52fea6494bf2997030c060913aa993532495f80c1070e383445354bfa57e0304a5f54c9a57e0304049808f09ae178c2f6855b297f09141c352bfa57e52faa63c1af01ea1bf4a36870ea57f18440618029257e024c047862b0c9e0e7c44cc4d511314f769ee87e2a98b024479a54c3818202e4046809104ba0a7417e54bf91de52fca60c619297552fe40e94bd10ea215aa5ec3731e7d359e1ad8d66a97709142ad85ef06851f763ee88e104c620f27acc34f1e993cbe7ac85411e5d52e60488f3901263d547ac857d11c6494c466544b8bc21794a2554b7805e00b418c54b5848a0bbc12a54b3843a4eaa1ecc58707b152c60c084d6a95f15c4a3f54ad86be087414b536b86de4dac9f654ab81c6395a9c8c1d709854a2e2ec85d507ea4a2a5b2d39116ca159c5b3413b81e206dc09d44ed899e13b2a54d2b30aad473630191cd2529529e2e7831c80eb01d4179c2f3286d5296070844b08e11d7e3af8526a9470bcc03a54a18492094aa4fc1d71b9952762fb83cea937159c4c849c982222722a4cc10d0c7a17e475b87b8a92f0b9c120825aa92b168c7005493860652461318356a91f40f47e6833520e94a3e1b4909d071a097c947548d859a4f4aa45c77f0c4548ce06b9232a913187c2655487844252162c48534925724ac01852378ad248da5b6c03524b5295e52b8b1104c62db2a41c05d01ae0a8c05b54818c5a1902a3fce4f253551f61bc830506a151ee07d80ff09a551e604882c31c0151de0ce8e71033d51d683785432065302e30b932b289200c25d2ccb118160de45d25473819e01ca917c2c304ed425e22684048deb42741b486f4a087091412a4c93992648bc6ad5041a12e410429f9042a12f150c2a090969c8f391c2dd51df8ac2477aa38c8c90fbe08243fb546f859216aa0e2c1c50dbb19a436e546da2aa05e2388c0350e2151ae07a813aa8d303d40bc546786ba06820e4c7110391519613e82a305b5518e076847088ef105423b5461806a01c2979c44b25e5517e21484d0a8ab0c141a9530994b20a0c54347979f661e5a19fc33f03c910de0f4827b086d4a1602684250101449e0808146a0d701240944dbba0be135c26993090a6d017e02f80610675244e1ad82eb073218dc14b47cd81b6094a221c587088511fe8be866308fe4fca3e5c0f902911cb608891268ce31f2c3e6872d1566244c558856d0ae6159c5558a99155a17dc28a8671214214dc3188215044e36ec53282450c324d8c6f993db006136ee3968ab312262ac42b68aab0ace2ab433885150a6e080c6dd8b7514a119c63968ab312262ac42b986711531244e3968ab328aa2a943008dbb14a241ac54c85710ad62aac9428aac8ce30f0ca2a8aa51b7629443388913097a2aa2338c47b0222124c33890a4a8bb11ec6e5852316e9516e0e6835d1b995166a24905122095156a2a8dbb14a21cb45598a990ae62ac42b88aab0ad62ab455a85fd250b4c9410191a3250a48d4532545784062dd2a2ac4af1551514e2d085568e5b51543158613154a1844556861514ca17ec2f08dbb14a211ec55484bf0976244c54c8135022215a42b283e115622aac24d85850a661cb41e1919a9b7736ec559945328ab193c55454539b762acca288aab0c5618445568565153212ec5545451844a5144194863f0c721e1429a54518bca17bc31586370a6936ee3e587cd1b762ab42b1856b0ace2aac54c8ab10b0a42f496883cd0796407c55392b5135936ee6dd8aab0ada15c4558906b1531513e1b98fe8a823156420e825aa0d711945544dbb9b7629942fc87cb0f9a089428a8537264a14d41e18ab10c6218fc2b98a99079a0f2c9e6832f021a428c3bc86d5092611e423d85f30c2e2a926ddd06b1566185431586390efa43ec02a90f915620c3c3e587cd1b762aac2b7856115322ab49b1824526ca1c6c1a3506b861e50448358aaca8230c3c3e587cd0c3209141a18347289a2aac2b6857115622a649b1941104464d9438d83611359504686c9410a89b089428a944b865218fc29a54498a360fec2ad541184aa0b9c1c1506b8f96) (ReplayFast.packedGroup 6 0x12c425d83fe873f0bbc2e3400180020e7c3e48693117200043e4839f0d260c3c3cc82250f821f123ccc7c911ae23242b0856511d211944344693a8a24a64706864f10f50e7e3e480c1004e092443a837f0d26208c41b8845073e51d2349c00110ea1f24349806d0f32215c3e988508f331f24000869300da0e243cc87d3018200041c487c9004e0924349806d0172096412d8225043a232417e856529a221a23e9c0c1004e092406180b90122096412d821d05fa193431593310b5e205440e87d28f330304000838906fe1f2401382490d2601b4409836904b21e6410e87d704c623323e4c0010d2601b406180c10a7a222c43a86110f9218ac12283850c6e18e4327864d298616ac10e87d51072239442987db116a23823eac82f01820e14741879904c61f523ccc08d01223de401a80cf0126024482c8c4720ad1cde2f285ef0aa91a76122825a875700d42bd9473069f1a7434040018d26000444542b584c61bd2132d1d5056907867fe81551f89020e0a98fa48003000413288750182023c1c28083104621643ff83791fc9020e00088751c2a01b405c8025002a020c308862b03c218e432792fd03c6048c156cf070f31020e43a80c100020e14132806d01860244013808f0492096c12c82cd04060ab404182ef0b5e20541a7839f27ba21121cfc36f06e61ff21a7cfeb0a863f82041c00110ea01b406080270492096c166825904060ab41c28265018616b4041883d11d6475c3fa42ad8fe60eac46e400184ca21d4000806d01860304049808f0c2a4a647069041297618dc31c864f0b56530c1cf84d5109a2294041883711ba23341b78e8c810715842b480830ff2211447288cb0606143c2c782211d3a1f8a041c093011a020c048808f0b2a3f8c7f68fef1ece3fc41568377087e033c5b6426590ea01b4060834f0706099439b86151c1a52ec42a84c110a215a442347379c2a0784998884a84cb0d3c43a806d04ca1cdc70a87ed03c11cde06088750706185470694bb0fea13043f985690fcd0996132834f00da030c05c87371c1a12fc26084748e6f030443a80c30122009c70a81e10c224cc412485af04b60964166820307562054a5f873710110eae41b881306de1cda0f0c0b9011a009400a808f0c5612fc31c924903c2456a132c34f10ea03041c182650c2a3834a5d88eb098223742b4886c84cb211402e8093011a020c0488e1510420da4838906f1f8a412c7c1840f087e0eac0d780f5019e00d471f826524b50d3e0468025002a023c1a7882d02520672416c87523191eee1818df8869f21d405c81db0f72005401281230f3220b41a787ba905b00948a381451f310d3e04890411f460d3c7d247c98c2243e4a6546938d261f2494c8e0d0c9e030c05c8472903b20b413188a2902b213c2a0853f20591f2641a881511061f2404888e311ae1f7c453884104c62072453c835102a220c3ef88e31082098ca62808d01223c4a427c84f20c120563e48693018603040488815228e0bdc17588e311ae21042d488e90fbe098c2c78f3b20c2093c427c543205d205645388350d26213c3e488d305de1f7c46b88e30122092c1288ea91029229e41a8693109e234c2c285350bda229a754c2631081234e42780c10172023404882fd0b12088495f829c909f030405c808d01224a6470686370c724e7417e481da056150c82747c98d264a8441a4693906a030c06086930f922074128824f264a213a40ec8751039213e2d58558903b03041bf8ea9103a215ca5e88ee902b3ce42a18f288f93535c41a8693109e030c06085af0f922054a5c484f811a024446985892432521c11085e1053a18e4315884e91a7094406080b910ea0bf42c285350bc243e4427c0c106fe009c124881d10ae210446b836928e91f762f785368dff41947c24693a9ae20d4049808d0122023c43a86ff109e207447188571c2a21043ee83691e2a3cdc7778f4f1e7a3c2413380d30d25213e41a86ff10ea030401388d31d52092442888230fba150c4278f2c91a720d437f80c301823aa42d787c911a619342c285c68f93030406185af004e09243e48f2e91a7030406185af11a6237440988cd0b220dcc7a94ea98186030492985ab112f193476e48159e621f2446647dd8122023c79c8f591e2d1f262a194c88dff225c3e48fc10fba3b041b79019102a514475486ff0c561fb699887ec8dff080c37f91d69d5302340488ea88dff18241b78093040609349ac86ff20de41c4a3a94c6902b024440a8263209540663e48fc10fba220c3e993310c553b064108ec111061f8a760c36911ca02340488263213a3de482386f905020bec80c9295044a1fe23eec0c30182023404886370c72193c326829b0b56494c3ee882111d61f8c472836905aa3b023eec36f0fba22d43ea47dd81221f74469905d11c122d61b780911c3e22d27e0cfc10c9e20ba7e0c7c90ffa0304013862b108a18441b9824928ea20da3e4c875104621d43ff88830f92214c06180c101223f04326885910aa16ac7664fc190a61f24131885301860304048862b10b218441bc94cf10a1225e471881d01820244013887510ae220c3ef88970492093499288e905aa21041b48ec184c6411a44bc8830fbe21d442b88e3103a0244a6c88d70a2a15642ad8e151082163430b830506d2098c477889720ae3f0424b92049107)))) (q (q (ReplayFast.packedGroup 6 0x13228c4c45106b639346e680eb0e31377632b8ddca2c71d942da46d18b2a1b428b0c5030e11456e07481e2a1e3165491294450a9143be02b90df025141c67fb8fbd02aa3caa832c25320c30b14124505d826a3f1282cc0b102e5415e187934883ab075480d4d4d86ce3532827c3050ee5412633786e6a08f082423386e3294e14a2817c2091d5b3ab487b502d99c2155a174c2e90caa0e7219ad01520460cd47dc5021884a0f3a67ec56f0ada33f280dc2f50741406622e93ee9fff06a40e1439f8c9a0e7a7f8c30323253fbe328835907353fb62b185ff23a13fae03593e087ab015c93783d49fcb025413e8ee29fc71f1c1ff4fe1803200ac0924fc1824204648dd4f998c223e2e327862a9f0316449ab4f7b86d20de463d4f79888210aa7b9c1a1009e067a7b3c263260d3d3e07f926a8df7160437d83509d0f0c3c7c592d49b2704b474342299b8a08a473f4d898f8e100a5ced3bb17392db65b68d891b2615c42b58d869b2736247a78d929eb301fc12e4f4f8a4236249c14f3d82de204a79dcdc50a6d3cde8c492d11b8a407c98c4f31a52a43bc93247dd8fba44426b7c515266535b61ac944300aa43ea6afc30f023e0cb26a6c25f06a122ae1b1819e84cb09942fe85ff1ad2180c5f086011a9a22ac624c3f524c522ae2fe88ab1ac6172466b8571078e45825adc51b07f61552496c5350c7e1df2455c5fd0c062f842ff92eb1ad122a6187910484cb18042ff86030bfa172c2fd88a91abe35345f08d69115624b45ad8d6f1ada3cc499291a3040601641228c3b042a5124565803120a2050c18e83450dc20d9c1328c489e6317f45ad8d630bfa18046a68f310ae212bc66b4f318bfa17fc6b4860317c2172c9a98acb1bee080ca5a4d6f8bfa35bc2ff8d690c062f841228f311e6e358c3008d4d1ada12bc3138cd726de1de279bc5fd0bfe35a43018be1048a22ac3008d4d115217ec28a911d28923cdc828822704b2013429b4f378bfa18046a6860317c217ec25283469e6317f42ff8d690c0235342fd856d0ae6358c66b8f2d87ea4472496c5fd0bfe35a43018be1061e3cb44968d6f0ada51346b1492d8bfa22ac2ff8d690c062f843008d4d115217ec2d185a112593cb62fe85ff1ad23cb46b785a10b46180c5f088ab0c02353445485fb12593cbea2193d6925b0c3c12283472892050c3b1936512593cb62d885fd0c02353444e84b31e5a335c2fe8601095e3532796c5fd0bfe35a43018be10b1a189c3bf866f0b6e0b34204824527093ca61af821d0ef93c5e08889c69e2b04444df4f13812601a41639290980f301c7c08f7304f63dea784c6370c7e0e62777d147098d3b7e2f185f106893b6e13183e1209d374632b835d1ba13b0617883989d530214151827d22493a762c384708da3158428486d088770aac21d4df586be0c4c08c8df49d1b17e48b14e7f8b1214e273ac0d922490e5ea3e91ed04da0e5c0bc4e5586f20c1409a8e909ba747b41bc81751ba61e2a71dc26328f937e61b38fe89b8f4e4c0b94cf98a16372a677c3010e5a1de48524ce18bde17841a14c3b8b1208848bb49a7829e049c783493d86ba371a428c0d9134d208e411885106e60de449e439d86ba0e722e2c0490b89301e603904904fe4082603c28104fa406a5fec2bd0b820bf25d2c0a500364a025c5c35921f52db66708e5519de33e2276c4fb09d929862528146916b0a8c45a49a7855246c2497c167028d23c607688f089db115427644cf88aa133c95e45538a9a154c2f948f1857a479a475c1672319239600d808091c3106c33d48dd82064f6246bc06501ca032a469c45109ee13ca465c1672435232625191269173005c71d45778aee0f9a45ac27b05b915de95c8576914f05a411d443b81121a420e2c43b071606ac0e248a585164e3244cc4fb0959220e17c80e704b921ee19490fb00aa0492437ce071a1921a62c382ef2959216e5d28c5f06d22fd242ccbef19560da462c485790ae2e8c1bc8c0890af0dcc1b78b8c8ff32e941b987f890ab21545308a7706f22a5a42ad40314ea0da4544485190464edc4ae484f8b4e0972411c823127521365ca8bfc9097428c5f7484786f2301a422c8f10222269a41ecfff1e811c8606c872090730e9471a483780ae04aa41ac027053920be41785410a863b6a417ce7f0a7e39d2416c5030995003600683e4904f241c08889c2904724bc4984821881e0eaa40ed247139520561b783731715204e07392aa90130dcc9f247ff98762f5c1b48c948ffb37741ae81268ff30dbc5c747f5a2de216a3f6d32529411f2606080b904b21f2412d47eb8f321efa000c0010fea1efc1b08799823a3ada349c87505f90006049808f0f3204344388e870fd61a4c00047998f32023404787ec8feb1e6400e47f3a146439c84e401d811a023c00e87ed833a1efa349c827286221ba013c015004e1a4a3ccc79910e11f560e981248f333b7c27d878c803b00740468029004a00540138125281204a2349c2ef045d0006349800111711e3631680c30f19000600080c30052009400a80270f3243c425a84068f331a4c00080c3005218443cc83ff1ee21f5425c862b0fcf18e497e47d58f32030c014800107fe1a4c049808f1d0e28aa3e9c08d012218dc31c829c8f93087417e479980021a4c1fa80930186023c27988988d27000406180291116) (ReplayFast.packedGroup 6 0xdfa40fc17524f11cc62c7933488fb159c40f43e589be1cc48d5875307ca11f4249483f89ca380a414c369281a427240fc5ff0b1e392a401c56711791fee2b6856111a91fd61b1858924d902ae05580708f4321cc25e87f48c8706b40e142df85be1fd443984bd0f410dfe7c78fa9092e3eaa16fc2df029e019c032801f002604a48c68f0685bf0dfc032806705be3d14401912300d241c442480c50c8607843c58385275e23642a29019088d190e034806706ce0d04321927706e61fea321c81f06d2210a16fc14f00ce01941bf82df1052131c3fa80c7018a11949d1838503c216ac2238643111920a63fa84af10e5200e16f888686ff0b7c443837f021a06ec4248803107e180c31287810d4a056409a9273105120fe05d814f03c612bc3fa48038376212403480671b86200a1bfc0bb029e076c0f181bb0fea0b7c42480c51c4e12bc1bf883f1cf21fec95e881e9cf3212416f80c506fe20fc0328e79010604d41b987fe9cf3019c73c8fc506e6210a41fc067112a20fc40d88ed06de41726e1c34122420d9c2fd8dc2a54b019c032883ca26b019c03281731e0e4c3a16fd13505be44ee25d887285bf03141c2884922de44ec0358069100221ac430837305be4bc4952513b80d601a489d916f100221ac43283730c9a4a94315861125e351d4431513b8b6244ec8b7880110c61584952513b818e031403580690c2244ea970c367254b01a4033948ea51b015c99d48078c02180c4035275982a15c4614525f9c5a4162084c1090e3942462c785b48afb424c848857d20b5478e016801f1c4e1c9c3be51d79ae6098c6254da5a4260a5a671cce31b1e49d46d251a78c6a18f41d04f6f84f63dba5ebc60117ad24ae9a2892a9faf3f5c7e984411fa93f5e222843f1fad457631685f30913122c2444f5f839e22aa244c48900613c5e2c791a7251907b60f682ab04d93c569e28f5e8107020c79f407380e64dbc01b8f609dd70d7c7754db19afa35fa085c48b0215368e66183c71a4d366e92f8db1260d31c60d681b71f6d2e56843943b2079280e78b890a940300dc06a815700dd27866cd8da2939b03540678f68939745749709436845716241158219203d27262f285ef0aad271610191f8921b18e431f82ef0b8e0d8c31f8221121a487a480c80918411ece1b7890083031ecc0c08363145526fea13838e921f088417793230b8e243610c8cd323ad24061c789c523f508ae115853291f331c42b88c9684573714115853a91e7086499c47b389661eca41bcedf058a478a36ec211043e00c216dc0d905b61b740e34553a1be20da0fdc1fb0aa6091418c47b7942615c451d47b383020d8c1af89bf06be12c41b18181145e24044f482651e2a440a0c0c36306be0d6c9ee81810f66280c50089e1137223e4181811125e11ece25993e083034f8425990c702ea0d8c24a835f03021edc47981110f651ede0c093e109660d7c1b190c702ea1254479890d0f67272c4db87b70f6643dc1b79277257a1e0c7f48449037a06fc362935f0552481a486c36327c2431c0ba8181114212bc272863d144a43dc97893d90ef2174417f830113c61b5424989cd078e186c2e692a513d923ce48788f327b223da0c0c36327ba4f84259835f095e431c45084e511360d6c2418a490302114c6f848b9939224320c0c12707022e544868fa511423f149e88153030222e479f53e19a4a4f849f2835b19014f9624193e509a6136493b8c26a7cb0d8c9ee8a2306c60d7c1ad81751a4a27ac64093d916854f869ee8363144549e61b49454967749e459d53dd89620d8c50c53dba14e398a7cecf9d1e423eda9eccd65227d4f467d28ffd02a23f1235ec2a30d7949de1b7878a90b30604863485790ae216289fc36f283d38c693b8a38829b51541a88e31227e454a081c103029907f62f785e50bd617c40fe9213245e155a5ebc6030bfa2f5a95fc1a7257d175e07585d68fbb08943ee53b781a65192044c08929054e762c2943ca72706cc0bc52b580564ad2996c5ed2659457621f915ca5ab106c96a4d898bb236225adc61716b517160b785c497fb03b45fe5383819e5182221c2f108854dbe01a9472a6b7185ca2451db8c3e476a98cc58726313cf62138f3ca6b3177c2f385a50ab6116c31690dd28de00229a4c36127a14cce18b93daa663168421a52b5802e4ad2996c4892659311e06b8c468e37005c38d45cd8c5a17328edc5fd23b54c661ad93f0a50f162494352d5889a458234cc69927e5213e427825aa57f03440e14e31835e51aa04dc27d013536d61b192f685870b0c6da43ff883643741db83ff218e1cca04bc0d31c62025a11cc2b3047120e62058838a3c7178c8f14d898bc217bc2f38d88a2cb0ebc8b252bda7da271487b52b986d249aa950c35d05ea07441d05189a3124f1a764c5f71d914a461b183d89cfb0d7473e527d848e0802935c3051d2d494e25f81469c97392c311524988ba16aa923c10d26b548d6862941ca43316543029162a28717dc8a15205a46a468a834c175218d4156163825a9d8316241ad82eb24f936ae1ad86551d8136a6104913c9b3f41547c4827d20d1366e6cd8d9f0b2e36926cdc5910b2a366a6d1cda31b56163c6d441e183c23cfa223d0071f9e05547a44239888e151411c41ab835a06ac8c851e78a3a09da8ebd22f05294746263919388ca)) (q (ReplayFast.packedGroup 6 0x166c0df935e8e0303643804bb984c63e025d8d34304f63e025d5c65703a60e720a6c14d199108e632b8ed4829b305411c8ccb19822ebc65e8bab167633941bc83050bfa18948808e910ef21ddc08886f70dd651740a693129757332c1bc85fd23f646443bc877709b21bdc37591ed28fa05d42698479209e14242858b2f253a1bbc98942399992281460a8bb1120208e45d58b6c88770de418285fd289e428c93987790eee1e0c70e81ad0dee1bac362844928fa0cdc90380d908752ec660a8cbd199647ec3bb90a70ef21bdc5d7837923da43d40ba84d91c0e134c2f88e1309910a662c88298975718241bc83050a7a18947498e1d0ef21ddc37b86eb28aa0d4419b80f522a61b0c8aa9392847308e45d8490199d233f467d4809901224045cc4039807246a2480c8091ef62ffa404c90106d220245dd4b9f86d2197a3b7c76f257124ae283801291e700841a048f184c63522476c56d14410bb617082ed0195239e05e82c70102095a46ed10d28cd23661048ff091ab0964463825491a3096412a804d118f039404040dda7f2037219ac335183d230615e90548847108c06d81a4830f0bd40c340df81be029a009c01322b912260098488917b004c49546dd80261b72115c0130455225600988f28baf004c2eb4873802646220bec01302f921ae0098f3a8453004c114486780263d3a432c0132375218e009936690c3004c7e0485f8026516242ec0131d0d0ba600982e89093004c8bf4843802623c238cc0130e31206e0098baa9033004c6e241878026061a408c013181520360099494900f004ca3c480380263802400c01325dd1ff60098f368ff7004c65c41cb8026072a3f2c01328511f7600993488f87004c96447bd802650223d7c01320ad1eb600993cc8f53004c82847a580264d923d0c01323811e7e009901e8f3b004c720479b802647fa3cbc013173d1c9e0098726827b004c09e421b8026086a065c0130195117e009845e8063004c01847498eb21d22399c7330ab11c3e1018ea68cbf098c37d442f802623c43ea43e9891a413a1f2c5f9061e3f8a1cfce0d14c50dfe7068b8282470d64175821d02450cd660c856d18390b7e18192c5092243fa14cc66f291a16da11ccbb70ada2ee20acc587073d048e775825d219e0e82063cbbb253a2a8a062d2f919cd02ee31f87fc80d7004c09093ce80d3091c9bc406581f2051a010c8dd028d004e16f802100ca0d6400986510652019e2f2862a80cb21cc01084b122de21cc010913b097e0192009c06700260084a1784b110e5019e89d8020803f15847bb4013804244ec3d0820305be008400f801300ce01a48b7879f00d63fbc7d98367024a3dc4435886307225144432913710c101ae16f81d30f7901a624a84c480cf1e848b7849500cb0dfc3cf40238a1e48da010c023002600841eb80130f42007c033812900d20194112825880cf0b7c091835d10920bac05d801325fe0b7c09181d310e50086035806900ce0f943cb8299066a00847e48fbd1f9a150c0ac900310920b7c17b80c7018a16aa0acc84910062352010c06b02b2019442483e505320b7c3ee840905ee031c0628069085e3d1c7a08f431e56150c1d280210f3608e49d785ad1e91008603280691e5601ac7a181590812212416f82eb018a008409a83e90e2a44cc8a982711e6910be032884905320b7c09182f700d2019c32f842f20e1197e14c82df07ca1f744248797066a05543ce879b026204d409182f70cbe3744981465f90920a640ac840905be0bac062802107264a94891900500760e942a183e90e1e197c1388ffa8f3b212416f806900ce0d049d78367072622f440190048f37212416f82f7059a206c40688190ada479219ac2df02460d7442482eb07120314034806700ca00841988fb9202a3c941388155202e3fcc1c9818920460cd41bd8fdc85330b7c1f2884905ee1e8416687af0f5a1ea414c86031c8d0a663d082988f2f01a4032820304b10f9600987a1003e04a4091884905be0bdc034806504b2080c1f28fb3085f074c98143e58f421ebc3cd8b75053105663d084cb0f4205649874299885e1e720acc12310ce0b7c0e987a100ce007c0098fb3021a04a4264941b092a45bc891880121461de43c0885f0daa1a94272815907c9048e0918873095e1f92091c013003e1e8414c81230f2e210c7d947978f861e8414c8797085f501c16f806900ce0d041b3884905ee1e840359421085d1e5e3d286010f2e1e723dac56d26f51e5e3cd83010f6a440214cc84905be0bdc3d0806b00d2019c42e8b8b1bd2375c8f482990f5e239c44a881b118e3ecc09a87fb07264b847e8429990920b7c1ac885d066201a40358dd723d2080c6f48b8b100e200c3cb839320ea4b84406829910211e5e3d08796917b212416f82f711ce231c476913711a91ea63d0884905be0bdc3d6806900ca15b412c82250f5121763d0801f00260492401c22505be0bdc45e885d100622f62b1856d11a122361ac88878cae075c1cd485d85be0bdc11288c0909301a4032825a908702ec0c247e5a2de1ef23eac65706ba45d23d8c11122051eae23d904e885f1ebc3d687b124ba1eaa0acc1331f9606b40ac43e585be019c032801f00260f947d587d51e890f9622283e486ff053c8b7885d05be02ec0358067003e004c09487e510e644d408881d3085e) (q (ReplayFast.packedGroup 6 0x1ddc37289490bfa18647f4836711f2126c26884d30cf6449c9de4675848a136433a858d0ab2116451a4b3b808a1e045058523048a23e49968b3b0ab228d433d845909a12cee2d183830e59148e5058523166b187c2644a35848a186488989c90aae15642ec8fe28a4701143c082450c321cb41b3852302d20d1c508c9c90b460e0a505c04508ca01e24e3c5a107e615623c0c2450c32000417b887320861a7402589c700fa1e04a55937d045d01f617b869d2086012c1228619000204fc396807d10ca0df4a2980ca938f012c122861926c601fc7038781045d0c8e187832293172ccc2b88b5c92cb2cf42b88b6a92c716346fc4949991e15c46374901932a15c44b348ed98f615c4655478180560c549f5432386864f5c906938480f3508c1228619008a000409f872d06460df417b869d00fa01e4065886528a50c8e19187718c3e130a396c2450c3200041a194bb1392116c2d180cb02fa01f434e4335848a186409f800106690c8e19180448a47091434e8259059a080c72c432380fe525c34e82f90706186400094bb07e6032a022c61f0646148c5b684af008a148c2b1856d1af5148e30f8323008a15c429184b30ada12bc48089650bfa15c430f85d116763cdc50845238a4623b40224523808a15b42b88cdd1e6e01142b68b61048a0c8c1fa91e9220a01142b685230bfa360a291c56d0ba2262a191c61f0646435a19ac5f9061e357c1a188650ee10c8e1228619064601142b685710c3e0004291872d066a1e0471889c726c6381a3c0c0011e6e0dd459d472d94520dd466743358e5a148c022856d06462524022856d0ae2187c00083750faa240419a82eb205e2a7a396c523064601142b8861f097a28441918b51048a01142b6857100020dd43ea82f501963d3c66a4523864601142b685710a4628a466784bd0ada260479b8b55272e1746088855d8c4a157488087790a4a17448cd4523808a15b43c085230e5a38c24a4c85f1215148e29180451e6e15b45a545238a46011242fc47b0222180485287790daa217a291d0a50ef21b5437187770c0215b423d852310be04444a4485f92c615723c0c323097a01142b88e028a4747e429193fc864701142b1856d1af601142b6857119ba217c022856d0f0228d479b80450ada2d84022856d21ee1de436a8d4f131611ec088832312c71494249485f8f02011447680450ada3cdc9cb8b7d13461ec463443239a9e0c8c6bf4781808a15b451a80450ada217c3c090f70eee1b9412286191daa0d0ca5d834113920f6c097858d23ba324c7f4485f8c32091409f800126c601fc12c87a51e691e06022856d1b0501160228d1b0c3e258c3c08a390f02011468d8f3716ce217c4c88d950bfa1ec462a485f839e217a3c0c0451a36187c3c08963895e2db23c0c61f1a3601142b984b30f02240450589630bfa3cdc59a87b118311e0602284af1a3501163c0804514711e062b38781008a28da5a8c37d05ca31ca3c0c6190ae6346c000878119a233346aa824526c612f42fe8c351c0e25f43d88b5099a31e042b9804519a2282c0008619048a4d8c7038601138224143d889ec99a315cc0228d1b097a282a3c0c5730c3e1e04480857319a231d242ec619048a04fc2fc8d5f10b933462b98f3a987f17b42ab449b8c3211e42f685f128420d2c1ed812f093516ce30c85b28f03346c25e872d9cf23c922d9c2bb057a40b209fc317027d0116022861f16da346c69580010ace362c1ba856719463d148f04045808a34aa1bbc7b1187d0dd61ae81d30cae056c1cd40459a36187c0008cd1029e01146e884c902b70df422f404599063cdc12286191a5e3d1487b87830d8a1e0435287770dca1de436a85fd0ae620cc5878c3502221cb423d85b321c6157424982ff06ce0dd41bb8045069604bc24c815b09b6496a7a2c36f0b6533462b98d1b00023d146e887d50576334422f896299a3346c6e887d50576000417a80cb1e6e09142b98f3519a23d3e99684e789ce134421892809e8b15cc68d8f4518ea12f44ab4f459e8a26542d9836f12893d162b98d1b0c3e12f44808f3b8b660dbc60c410b82fe042a79bc61923ea0d8418780011c4e478c3be82450e4e0d1c9ad81469e6b091430c835d039a01fc34e825905d63cd42f685e70bb2147439191f10236069279ac07f0d3a0b9412287c690bf091430c80010282217c08d807902e5396672c838c9e4b09141a08619275a52ec1fa81469dab01fc906869c8b6743dc3c186c51fd216cc1c64e9190ca004a743cca51c0a32aa73cc383241a0b2434e841f24c5381e1878b8b1c0e03e41a347c78c32155c73c94208ee345e4a1087c70ee139e61f985aa9c8f4ccc9f54e41848a4c8270ec23d042609626afc2231abd336666c85731ae9381e3d294429c0715b46634e0190ce4b326e2c5fd0faa0b347234dc3890a218a67ec1d92035339e8758b4899cb04c46644cb986b23932639c1d703c904c65028131197d302e2418dd2829b10a444d413182620e440a6472f839e06948c790c482632ebc4048ccb182a302c639830521463874a2792bd1d261c043bc8449035a395409886f70e5e5002605cc15029a20245d78ccb18da302c0a78701860a428c70e944f257a3a4c3bc878308921bdc362947d2802481c151870098170c1485187790dee50048e88175218e32f20dfc1ad0892) (ReplayFast.packedGroup 6 0x1de4371804510ae3fa43c581110d8d0e7602285710ae617f41ce8a5596ce2fac54f8990873b011487b87790dee0e7433acb4915f613ae52a8e3b0ce90e760228c1d0602195417b85fd220243045d5839d0e12112c2758d0c983b43dc3bc86e3183324dc5b7c11124f52d86022861f19ca1254598c571029e14f402290f70ef21ddc37186f70dd62ce458888571fd21e2c5a886c7166219d2363cb7526260c0493d91071d261b1c0db90cd27e52d465c68ba315f616045354b398ae615c4022861f19c62fac56c8e3b18a92cc621d8b229623000472682f706ee2c3e40681e4953f0c047624a338b420ff42ac49c398ba15ac60e492d8ad6159c54f492786c6450a483c0b10349239e05f82fc8f030af412d448781fa04921f2c515223a0ebc971437586ea159c9804375967215ac5b7407d82ea524a022c3e5008a28cc000807d061e08946ec943f125a513431f8b310ffa03ec82f8b5080fb28cc1f2856700fa2dcc1ba8b251e8a2c421bac3e50ace28cc03e8b5f13862cc4000837480fb0f945198573008a01f460c8b2e87cb01f41f2814f008a1e041879441044a3ca46ec87c1287e24b4a25863f217a015c09280f9022a0d1c797824105fa4a1412e43e587ca011451988e70ace121c493830f044a1f044834487808a121c51983e511ce159c5a344879abe000411284868f0328cc03e8b4a890f3764496811710310f9602292eb00fa227430c8245223a116c00080cb057a51bc60c8b6100fa01149758619048a447422d848726b20f945198781125128ce5198b0f0ace121c61a91db0f6230aa61aca33029e121c03e80450c3e30642644a33961e159c5b08c35146612f44b84a33961e2d845194c358ace15cc6614b6180fa01145b08c19a5d61864122911d08b651bc0008df306852d8602292eb0c32091488e845b00fa227400080cb057a51bc2b9878112bd2c3e473848700fa4e5c479c7b1185d239e4798b0f11cd2d5631f87fc961f2c3c03e8b55097a25d25aac56b00fa331a587c07d1a6528d632b90b291e7121c03e80450bee000430c8515048a4bac88e9359113a116c065946f057a23cc3c0c245068205a434e4487808a01f42438a350f022c3c2578b3096a30c3c11287c1142d2cee1b38dd0966315cc2b3804519e22cdca208c771e8a306a587c04500fa28d43c08487161e15ac2578b39141e0c3c11287c0961f2dbc18782250f8228f2586c2eb0fa91e063c085730ace28d4022807d090e12bc6614781946a01143c0807d090e2c342b584af198d2c366d08997022217f48818c5c946b01f4022848711ce28ce2b38d1c91cf01f46904781896e12cc03e8045090e1e042b3857319b51e066bd856b198d121e30d85f70002145412292eb1c8244749ad935907fa121c51982150f0216aa10ac227042a00c23c0c2bd26521e044734a338c36091488e83fd25d651bc9df4a2b89b2517a44ac0ff282d1ebe2c48894880302f4064847280fb1ebc232807c82830d846f3407d808a1ebc902858500fa089c3298a2b0b8e050423193ef0b5e090420090df0682051c0b4825a88033384299414188c611ac000840102820204a4b80ca9457118c000817c80fb01143d792050ca6161429d81f3009a01f42e3825708c650b203ec2e705f21ebc000807c880316142318ddf09ee37c420090b91b9d1ebe02287af0b0a00043fe802d1432284695a8d0c91f32c341b78b208f5f011430f800b141223e4022861f001615ac519421b8436145c3d74a0ba8f628aa4e3d14d0002258e9e385d71b5523e630f8963098523b6177918f0b0e0d8c31691bf2155160687b87830d8a1de437b836f1d5a502c90340799a4e2aac69485970a1e16041318c28808b0114476846511f201e42b58cc080f301e447c8d269293328c2b58c7491f315c403c8563198523b668d807910e7158c68e46b98ae235c2295c6b90a551cb600b91728e473dcc8b994668ba3195478485c68a470c8c1a3449b80a6069219ac46106690dde31f940486470c3c0a380f9065501f623180ca80f318640228001048a01e49ad807d06460bdc703887304aa1a7402587a9045e0d0c1a3851d26560df42548e4107fa032ca559117234e1c8a191c04500f2126c19183771316126c1bb804500f20c8c47689650bfa43dc3bb90a70a46163439686468a4701e4022824526b615641fe84351136126c19183770a462cc2191c07d06450dde03c849b048a4d6c1bb89490ba215641fe8435113623e22e8c3771292011403c849b048a4d6c47c85a1086a226a1bbc9491416271c03c82450ab217f41fe935b142210d444d85d106ed2846022807900fa09142ac83fd26b610d444d896a938f01e4122855907fa4d6c21a89c6941701144a48079093609149ad858d14163fa41b79274927f24fc2b8894494174cc44e3c89b1a31258e03e9488895317b425494209293011403c807d093652223c0c0592635126e0228079048a31244e385a3008a000419ac469019501f61229105277e01f45084079808a1e04505849b066a0c8c03c88eda6d22c8a03cc0450f02126c50583350646259403c89490b1a3fa4396c36f0ceb2c1c2b88b0e8647091430c8322866b011403c8a0b1292011424d8a0b0f020cd44b289630e59148e2b88b58893701143c08a0b0a4623b403c8245167619d424d858d1293118c51a449ba1ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x884943866b04a90dd65068567141d01f639780450c3e04c4063807d16920dd459b8a4f15ea2c1c131850f0f6e16141828b191bda163437d8379167901f639789ef13622a7c0638a370c06270c03e894925a6123c2b38dcb0a1e33ca03ec0c7146e180c0e9835d15b2159c496807d19e52b66675807d15392a7e4d880450c3e1cbc00581309387270c2b38c1a946f01145d98567176d26c63978a04929333ac54e8c1b0f6e31da397c72f0ad6031c5a3472f8ad615cc4f780c7136228dc301872f13862b846cc87b7195e074c1ae807c8e5f28dc30f872f001615ac2b880c715aa361462887b7129128de2b580c7008a2f124d8c56b0ae6031c51e80c715b215ac2b889b1153e28da56cc56b008a276a4f7ccbf018e27bc35c856b0ae6031c6bd89fb8c3e002a4f7c56b018e2d7c0638a550ad615cc02289db1af62a7c4d8c60316ea18943bc8783136227bc4fd86f70d8a20a254fcb7504064e7252ac56b0ae228da4fccb4914b22ca43db8b1293db36345f58ad918aa1edc653407da20618940868779033e1bdc03e49c7844a4eaa4c5c1a524be067a4b2ca91194a38ec604472f85ee180c31287770dd62eac1b3931304622dd49698203021a095c0588c04818f031c61d872e927f1edc617491386e64ddc8948e04917f35fc6508be515a21edc626472f8e5e244c02288bf198a332c5d785911fd20de460a49138e5e15cc02288bfa72a18943bc8bc91a822ac469c86f71c7630ba3f9c6e10dd64382397c0c72346187c005858525e6437c6ef811fa962285a063c0c7008a187c08f8ce519c615c42b98d951aa62fac46188bf0e5e09e43f98ca710670dcca2789650f151fce5f5835b05d635d432b812316ce33bc11c89908e5f011408f80c717ae011430f8ce50ae615c46ca86250ef21bdc59c411f96c234bc063811f16c2271c1ce858704f216c40228bd705de18943bb90a71906513c8fb858d0b8e194c6b988af115a2592380c47b19f1047e5b08cc1018e047c59a41bf93f210ec4f6411f818e2d8408f81bf0e5e053c30f870109d6130a380c7f1008a215c380472f808a2f8c4ec84eb8bf2384c1b0811d275617ac39741bf823e0114419811f008a307465c411f818e187c2648b61023e01140df84eb0fe332ac6c88add18b21ede13187f289d701140638bd7023e0e0431287770dd61de437b8b61037e215c5988fe90f1611ec2c684d90f6e13ac5a447b7a626372c11885070aae4ffc2f184d11a1d1c064f6870113f106fe5a88bee823f031c30f84c916c22c441b3945b138230d43db40c7837e031c0c0811f0fe208745b08ce90ae636542c389128fe3011430f8ce516c206fc06380450ae61fc45f5821d21461ddc375893e92cb166c3f7493f808a2fac2fe853d18aa0c141bc8fe9066e163411889c921b210ec653491385de21a414f890181b6484c12b411f837e031c0c080450c3e047c16e81310ae215cc6ca411f808a187c67280c7030206fc5b085f90a7a011400085730fe22fac10e833118aa0ca408f81fd0f5a10ec9ad8ca704860e1c48947f1818e060416e81be8fdf428c3c186c5289e11249389377035a39d216ec5f9043a21a40fe8328837f06fc16e896512021fbc022855d17dd1fbe0228571177615763018a9e85bb17f40df80c7008a187c5b082dd19ca15cc52a42dd8aba0bbc2c385b1138e0b74591944f0b1a171c329898a85bb43dc3c186c50eee1bac85387790dc609e424a8c8323ee4d7416e455d808a17f457d89370f622e320dfc1bf12ca34bc022857119ee2eec28586030aba123c6e541bf829e031c13c8495008a187c5b081bf073a43dc3bc87770f061b8c85386eb0d8a1fc467285730fde329a3f8cb61018e0e7487b87830d8a1ddc37590a70ef21b8c0a78279092a16c449f87efa3ee0b76a27844924e24ddc0d680d905520b7436d917d18ea1fc43f7912498eb43ac9f98de4927f031c5b081bf19050e760228bc2837f060417589c704723362063c045018e0e740df8b6119d215cc6ca8add1b222fbc30f8c5904c6323c416937c837f0e74063849516c214f40228c93037e20ce65c82f710630e1c407c0bd04864e120dfc04510ae202c63a81bf0876320a0dfcc09127e20cc418944f24e206fc3c5480b974624dc407880b17d22e3493b92bd037e3fa2649c0450c3e04c42b98ce317d62b6462a90a321ce38ea1cec0c7008a187c09885710ae60e745f78d9115ba31646ca8263183a2c44647c7f319550e76022861f018e04c42b985710a7a0e7460e84b31ae930761c0835926fa527c33ac38701921c221cec39d0cea011430f81310ae212cc60e4c75994a31be21d8c52983b327c21d8c4a8ceb011430f81310ae212cc5f1439d808a187c09885730ae232e44468d74818f0e744b28d2f008a15c4063439d98de0e741b3804516c243dc3bc86f70cea43dc3bb86eb1fd216343bc8617183a4c4c11885570a0e372c371848f24f531be1ce80450c3e31d46378ce498eb01141c04c6f8ae62d846378b6728b62702637cb6106ce30d46b28b38986b011417b945b13b22dd487b82030eee4c5412a4b61808a187c2b88130873b011430f839d19c9249602286c78c3e04c21cecb61092a14f4022857121ee0e743bb90a70d8e24945a48afb0fe21fbc591944f24e206fc8fb46c7808a125460e85fd0602440487b87770dd6) (ReplayFast.packedGroup 6 0xe7425e804500fa0e74113809d095e2bdc4998bbd09330444a188b84844f011404e87010ace2f14000804500fa02741138515044a2d84063934722ee0f0c31f832f021a2f5c31287790daa124c23d8bbc873b011404e8bc0844f1c042b6809d0739083e4c78957266e265204ec09d044e1c042b68499041d14461ae81cd1b8d083e3018b5d115a22bc6b98b7523061894020848f021e1de46e586f70a261444333865b22d21aec1078c4b23ae524c3a381b102f119c65ae855d1311126603e84bd013a1c042b6822712de1c04113856d0aba2d120c6c1cb0319027604e82270e0215b468d409d8e02089c2b684991a5215b4000809d17a2320c1148d2e89330274113887284531644a2742278ce201f424c8229168630ec50c82270c0618948c18b750ef2043410186f722ee18fc38e81751a3e2aa4a498c268ce301f424c8c3b0a2a00041128b61268e45dc86c863f065e043433880c796c208948bb863f065e18c411385150bee031c11f8e0089331c042b38d1d045301f425e822900fa266c5ba820308424ca2114c07d045223f44cd84af044e30ec3018001169218943bc87770dee1b945a08a5112462cfc09a847b093213649d087fd025218fc38e8b0902ea0c14a48499b80fa12f44cd4b2596922c9499b8b72933708a43808567168e21ae2ae89708453266c03e822500022d841b0832f023208b4435879f078604341149111167208fc06386718c0618943bc86d50786180c38084930ce211ec63e8d0526da342a59cc70100fa12bc30186250ef21b542b3849308f6340a4cdc00100fa2d84888822511e61c042b38a1d044e45dc31f832f024a27d407f80fb1b7627a421d8a24845308646fa879f04511c065db807d097a1c02479c22516c20cb4194811716a9237e28d939e8e032edc38088f3013a01f459c80450c3e435c68a861707ea217e2728a0e8e0323cc04e804517ce217c49c899b13222604380892890bf2f9c04e88f311be011457f8beb10be2f5246fcbe7013a2e32461c8df1b66230a5f3c001013a2ce44798bd117e62f9c4ba4bf3813a01145e44be7813a187c85187770dd6341c64492b921a92f461b081d30faa205417582f5005a006c2c591731bba443c0d048f3813a23cc6904bb7813a34825d0c17f218d2d7e9018b4891e702745af8045272a02744ba809d008a2e344798afe971b15745a54b5f9672000403e8b61045a08941b0832f023221ac1e1810d16be12bc03e4b5f808a02749ca86250ef21b545af4b618bde0c44189879f268d0a2e1458e2496bf124c23d8d0696a30d642fc821d05d638440fe829693ff277c51f89b313fe46644f948fd937a01f450c804513a212f48c1811111f9089e1138d6e967302745104b3786b60bac11c4b318c02180c5ea4b138b22362a588c5e30bda4c12570c30117252b664ca893706e6255a439ca210ada286a3c5d153067206bc07a946d0d85027603e8873013a1e2c0228a9f85de0874434866b084e095a496c3f5102121ce04e878b125a0d8c03e84618b0e0bbc10e88691422484c20e855924d216fc746409d8f1624b41b18587008a0bbc4398461017a027414f829b042209da439c2ef0b0e30ec11089b088c31e2c022807d0b0e24b41b182ef08c226c41018465168601144398a9f0d7e1e0c31286030bfe2f9a54fd1f9252a2e324d8c2550cd60a5a230c07d08c22a7c1fa80010196168c4d84a9f80fa11942308001019613cc2d1824305d2343252ac41d25b528466d2825690b7006410893c28ff31fe442d472f8bfe1cba3c5c07d08ca1e2c496858500fa00043fe802d14211e2e03e84650f1528de21385d0831b01fc08e84b703191e2e3c58d1d0ac6346a506d199189d1fc63f88bee8ba30bdc12e825b0b4e0b1c16285d0820f041c096832a927b16142fb893c92bb1ddc3758bcd138625744bc8d0b257230ca4aecbad192a304c935895c93872f34646836918651e2e03e84650f1520ce9ef8a96902b27bc111821313851e2e0228a0d00fa00046928d0d21ee1de437b88151fd21e2c2c684d910660ba240acd25102a2152507c48327424b5a506c92d00fa01141ae894885d3156422982e893df0d843e0833102421eb240ac815121e2e824e1c36100d61eb419549b1800220cc2ac494985ee39341c385a304865042174c4d10bc630fa0e8c0bd017e07441c382e8925b01f4492c4651431244e05e81dc921f300471d8c869067090c19a40c78c2e3cb203ec0c700fa20cc6618567198d20ce063807d0ae615ac69946b98b2e513a03ec6b900fa20ca32fc3050cbd1ae6502807d80fa000435c892d121b161411287dd208a17bc116472f8c02180c5e846b98ad6031c50e43759a622f145568c850f6e30aa0f9c58705de243490f822119a60a7a03ec0c7008a187c03e86b90e5e339451b822106ea07cc16682eb121e159c6798c7919f6493496e490f818e28dc3018ced19d631dc4898cf083e70d8c2c481f28e5f1ae439788338c3e002c492472f8d7201f43978653124a161c487472f94121ae603e8279018e01142b885730ad621f435c8d8717e6366446785f70b12521c2f38d7b147a28d465788331b411ae603e80c70c3e1ae4397800b125b15ac2b880c71a4d1cbe3298587121e295235cc6b90e5d07ce14f809f03e51ae630f800b018e1ae2397c07d018e011452a890d05de)) (q (ReplayFast.packedGroup 6 0x12bc30f813100fa0f3c1028bcd0bfa1aa4a3f8bc6840b0e0403e86030c421de437b8205060e078c1b99238860f266c6144205870201f43f889c32471078e4878a8c81bb14f403e861f04d6131c30f84cb00fa0fd430b8d0d1a4a120c50780dd09b21cdc2c690a8803b02e40f1801c837f09cc12a410b840a06fc8fa810b144108160df8205060e0d64387430782163482102c1bf021601f41028b31117e18843bc84670dee01f44f689ff06c204749d581cf0406067c753817517ee318493c8cb2840b06fc08584b3117d06fe30f82050c320c3c1228347037e0d64a2183230e361b5443d84cb1d462f420dfc205061e18641228343068e042c2fc807d22f206fc19181471c8e0d8407c85071bb2080c9cb90af147106fe36a81be840b042c29e807d272a0d5c31087790dee081443a843717a216ca102c07d272a18843bc875911861e0c3628777214e27b41838bf7102e2ea45388bd517262fec8b38e530cb619241029207257a0f241e2830d09b606b416982cf229d0c1e03e86210eee1bac32c830718c210ec65943078c421e0c3628777258a196c1e483c5060a0c1c1848c0f1076198ca27927126ee16640d588508cb7142c962848d0ba519664d18cb71ab64ae4634435782164e5403e861f06ae196431087790dee104c2d9465990ea288440a87ab09950d5e085939500fa188c3bc86f70c2e187c45f89ff13da0d5c241885f07ea3394a3f8bf71b4e374c63045b393e628fc4ef89b31c76291a21bcad11afe2f946c18e3b18990d5e6b58c9b17be31143db8ac8821701f40858619061e09141a1836706ae47d4512922b143d0ee61878619048a0d0c1a383b91bb248340b0825287731864122830f068641041878619048a0d0c8bc813f1abe21743d288650772442c2af435782160c3c30c824506860d1c1b385b30bf201f41ab843706b2510c6b683230e3642b4915858d073a228c6b682450c32381c43283fb0abd10de1ab830f0c3209141a1834706ce17e403e9179037e008489381470bda141c07c8dd9040647ec91591910ef2136423384d30a5235820dfc30f0c3209141a19179241a4f5c1c181bf01820b5a1abc30f0c3209141a385f900fa0d5c1ac94431ada0c8c38d8d19073b18b4744848310c50d5e1878619048a0d0c1a391790bf248349eb8383018206fc10182d700420c8c28383611da628ea16bc30f0c3209141a385f902861b243d241bf9bb24aac129410b8b6614f430f8ce5021606fc16b83590e1e1dc216bc43717ae01f416b835717ae0e741e38e5104064eac4f8843b0cb510de5eb807d086e0d64310877908ce1964387c239243a223232cc07d1aee28646c085838e1e4eaa21bcbd70fe22184a578bf8837f1964085c10b096606fa1abc9dd17d24eac1018e5085af47ec3bc87590bfa48ac2c8934310ae21549ab82d71ca60b541318436837f042c30b85b30c3e339429e807d037e0d5c8fd8dc50ef2119c3ac858313ba26a44ec8bb11d4d160e03e91fb0ef21bdc6e2878b13e2302c516435780fa0d5c5fc8bef172e29d41318be1029a160a1abc07d0c0618843bc84670dee0d5c94d8a4308271f5490e8dd086af2b7462c8d9104c60c146b1906906ad06fe24a807d037e26248fd87790f06119c36284130d524a6c5c889eb14dd1aa642b880a882701f44c491fb0efe1aa43bc839d166a0f1c561885f07b6104a561cc990876310a1cec07d23f61ddc85385fd10ae0e749158c6e931301f43f8886117f20f1c8b3486180fa180c31087790f062cd43628ae9131232d20dfc07d0c4e1de42338861218e05d456181bf13ba4a6c4ec41bf8dee47b40df89f1166b119c94d4ac388ce1fc494d8a4290c301f44ea89e910c210ec3c58c9890c3180c3f894af1485042e2d9846c81bb18b41b092fd0bf217cc28d8861065e037408587a4933710ec4b248ada3ea28623e3c22300ae0cc232ccb350b67196430c824526c61b54456807f23ea357c09f8e1d0d3a00c42d987c70bda024ca588870915b0c3c30c824506860d1c19183591cf11b561878619048a0d0c9b18c4928de0b240618e070705196636a865910ea2f4440a87ab284601fc08e85108f570fbc28d802d0c2e12dc93f8485260a117496b46598daa0d842fc807d0c3e1eac03f85e9097a19649a647ab80fa22b43d5899b10aa29bc9158a74933701f45eb86210f061b144cd8bf9172227ae5d389d785aa481a4cdcbd70c421de43ac899b175a2e045dc8ba293372f5c47e47ab97ae01f43d588550c421ddc375899b24562af45428e551235266e54b8a8912424ae456047ab97ae01f43d586210f061b144c48c0d12b2324472a8cb493130b541c6937727c51eae5eb807d0c421de43bb90a713120e743c58c950a161eac609498980fa23f6310877f0cde427a457c36f245522b636a84af0c2e0fd49958275070201f430f8659115e34945ec88ad20b60dcc1bc878b181922be1b085f90c5a4d32456cac31aba098c61e478b8c061884380c77f0dcb19bc98f46d580fa106450c8ebb26fd1aee2c893348cb727f4289c07d2589106603e89d1143e27d49cd8a24873b215c743426b93ae32044f5860306d20c1431187790eee1bdc375909d24f21e2c9ea423f847e09ac100410983a6301407d946681fb18c42f980fd021109ae135827308321562113c243013b492496b407d80fa) (q (ReplayFast.packedGroup 6 0x1f40058381095e0c2483a8369189d007611290450bce17bc0a0801d04590b7603e861f041a06ac10782dc86eb4d744aa42dd8b0a4b4413a905300160e0441984af108e41d2107c2211876060434741ab841e180c03e81ab01460dd431087790dee0b744b28caa86eb083410781ab0146180c03e86210ef2119c94d86c7095e01f430186210ef21bdc0f183750d7234920f1c1e3191906ae1078603041a125403e86210ef21ddc3c186e3214e1b1430586d50ce247dca2785990b3649c49bb81ab01b2137c346887710f202da338cb6b26ba2652305c07d0c0618843bc86e308ce4a6c363838120ea2154257929711f22d8a107c20f01461c3c30582dd9a5e1ae4693420f8e1e428c3bc86e3041e430487589c0841f1c3c8518777214e1de4371807d05ba19c41078d2a8ce3187c75c8ebb231e132a16ec70f0ce20832107c2dd26ba083a338c4af0ce11c3e305820d00fa1c3c051870f0c064b14a5790a30efe060439782ef0b0e2a7c9e98ccb0b2e368a397c72f1a6e08a4699472fa1461dfc33786b921223502387c6590c0652bc851877908ce2cbc1dc82768cb3428c3bb86030cb1182e305870f0146328c03e86030c421ddc8538cab0b2e215c731470f80fa180c31087790dc61b564ab935d1645182e30580a30c0601f436a94af18d91b5654f8c891e2e3212305c07d0c151a3e177858713611966180865a8c17180c58d894f022246cc600420d8c1608345e3460b841a3414106860b0146321c4b9807d0e5e18843bb86eb257230b2305c20d178e01f410686270ef22d24371935d12e516ce7b585890a6a17bc1164549860243ac435848f22f5126694f89ba841b187c26484990a9201f4051820d0e5e18843bf866f179242445e24549841a11945e04499841a2ef41068933041a126457b4547987608841b1930b0b12086499f89b1053f0ae4124420d8b6625a42d98a1500fa196485187790efe19bc2d9860b01461b5437b8409041a152414f8d030e622a92106c31b21461dfc33786ad0ef2180c03e8d010eb2394c28592c50792341c68187311b36163c84d81e90a8e50dc106868f0e291b5630585b3142a1b542c282250d5241141e685ed01c61f7236ac5b31a0201f430190a30eee308c182865a8c1716cc85187790dc64d7459f45b38cb2182c2d98975045225e2364c99712520c048bd46a98b0a42f232cc61f099219645cd422d845a1f7232cc6a90146196403e814b1f9a04d44a745b380fa16ca354c60b25f6321403e8c890c421a4e3bf866f212119664a8855d163905062fc81408c171194a1145b3826a052c7e645499ed637d4115435786ae2b5a14fcabf233230e214bc297053e19ac3e644ff93be274c01189da84bf143c6cd858f08fa097c2a482cd052a08c43e644d586c2478a04dc0cf013502ee31980ba80d31474034447f8ca2359a230c0eb09fd0cf601692b482070cf40814423a37a005c8a586330c5a011c02493c081ef03dc23f426f84f209ba0f3c06103cd017602e8e3e81a7034c75441c981aa07221ffc44d07fd10661668fe4838b03640e240bb8c7202ea20bc08b2871008e305802287730bbc753820306bf109c12e43579052314a191c20322ee18fc211832324ce0972191c1bb034a067c06d93f91e8e00e47e642dd96d62bec5b38229164509de5a58b1b15ee08a45a740c78f9605241898dd68147031c051835f05b9028e06380a3296609dc59b8a1884ef031c79480a32966042a11fd08d1ea2103484541fd853e0a7417082768263226c229885e8147031c10e835f0bf204c45a88eeb21b20bac31b81fd1de6028c1d041318262031c794821d1c2217c42f2831306460d5c11f83f5013a1cda11fc0c7043a0d5c0988e110be2038c11f435784860cbe1708254847f3ca470883230bde17c4085881507de1cdc92a823f07810c8e1af846084d748bc2ac423f913a16342f785e505fe17c403e8bd70c461ddc375841723d24c141188f1308ba134468c8c7f215a43849114205a3f60a643bf4131818e30ec794807d07020f3c30f813120fa41d41e3885681bb161c1778a1101b60a7a063c0dd0a2a08949a391770c7e031ca258331040a447c1d7911d04864724992817a840b513411293251eb22d8405c80c10d25031e06e8225264a14549a380c71bd2444443a944b00ae2d847f588d12392090c0bd40c781ba08948bb863f264a14549a3944b0662015c06388d10486447c1d791c9113a020417e825c818f0374112932522ee18fca1f807d018e2f5c311895d021608140478091011a024c05c80c110e2135417e84d9180e21548c842058a2a4d1c1e5822522ee18fc5b0832f047e01aa085c4191441031e1129325018e4c9c06080c30b55038e4cf887081bb01f408580dd0c320c3c1228343068e0d9c1028b8b06fa0bdc9be869d02be038c8678a330ec631242c690ad111d081606e810b07720c3c30c8245068609141c1920d0b46525c4078a5504a9037608580dd040a0d6472689491839081606e810b040a13ac1c0807d144a27d418489d0840b042c06e853d00fa187c102826b06c21fac2618e1306264eac3d28223023a0d8403f83ef0e3a1cdc71685a10b46072c0b9420581ba14f425b861f02620f3c1028bc086130dcc83a40dd821603741ac83079c9a0bdc4a4883081bb042c06e83070c3e4742183c53d092a) (ReplayFast.packedGroup 6 0x1f431187790dee1ddc375830121fe4734020805f26f6081c3ec8a8506d249e484e93d50cda0ce487982a304da1bbc367850901ee4ff213bc3792449097e30186230f061b143bc86f7239a0c0487f804106d2427435e838c845b08b40858a1e845b042c00e8229041a180c03e86230ef21b8c1168f5f0dee05d493c8c2c845b043408e8ce68453042c68f420d8216321a0c0c091011a0a72098c5870122023441a829a821704c408584b30039042e106810b0302028c116420d82160d84098801d039e04740cf8e2d034a08a482c414d86c22862098ca190262053408541318216060400e825f143201f4098820c84bf2864114c01d2966042e11489bd0452042c0c0807d239a080c114825f264a08b2114c01d04be0a5c11482770c3e0c2625e800a84530a5c00e825f030201f425e89fb06120c8c1148ab50c0623f2191c93f15610c2630186230ef21b8c87591cd04060c043c186c50dee16241b1928f1876123c8bd8c2a85bb44346084297852e060469082291a490a5e5a1825f00fa473410193250c06188c3bc86e321d61ddc68e850f091e4aba12fc25f137a01f432c8a1a84bf0a5c5a2829704be007425e8603295e2cba14bc25f0c0601f431187790dc643ac0868659003a180c0c0807d0c461de437b82971ebe207c6144297830230a43db8aaa84bf346c03e820f8cb22d0a09bc371026e0ce2106cc4b0f6e2b320f1c0b901820bf20c0c9f5003a08344e38c81003a01f430186210ef2060410786f703c5083e37b8f5f02ea32348f68c008303180c311810d0301083603e801d190212f430186210ef2119c64190b718d906063bc86e321d62c6a0a6c9c7003904c630186210ef2119c2c140dd82923c1a00ec01d178e00744e8813101ba028c00e807d27021dfc3378777214e05345e48b85178a4e945e6414d97524c7c5d641318262083430f814d095e002a0a6c01d041a03740988181014601f40a6875b0ef61c945e2414d94ca2f0c5c28bbf04c605346a441818bf2463c31681418702503a06ec01d00fa03740a0820f03022c0c57f88af15e10606313877f0cde097c14b81811222160449d429794be1aec5cb425f927206045c9420f95e624c40888c41170106060888c408283187c1068131095e002c106801d00fa189c3bc8467026212bc37186c7216e083a06ec01d041a01f40c086270efe1ab406e81410442162461d8547052e0b345e4930d04be4d0c5fa4141826201f4106801d01ba189c3bc86e30282083e60c8afa828301f4313877908ce2f2425792170d8d04c600e8bc081bb189c3bc84670302083c098846501ba080c7538bc28263083c0c08be30a16189c76987790406119c1dc80dc803b00740a08a1e803b04c405182dd0282007403e86030c421ddc8538d391a62465c69e413180fa180c0a086210ef21b8c16e8b4921d600741068777214e1bdc4b68d13218e04c40ba861724f23194630919718b500760a08a1f06460c242c2801c861308340a0807d0c0618843bc86f706120c8c051835f07d20dd4629927902ea431c6b0437581460dd21f4cd7306eb01f430186210f061b143bc86f708ce2abc6988c2d1052386a1afc14113fa0c8c0518141195a214c486807d0c0618843bc8467194a142476383e918190c8e184807d0c06050431087830d8a1de437b86e316920c0418e832306be20a49ae894686bf4d7448d432396924d744ac430985ba08340c0858700fa180c0a086210f061b143bc86f7061208749478c2c861308340c082ef00fa180c0a086210ef21b8c5a4929504060d7c06e42dd8282321a0fdc2031fd906ae0a691ea828306ac051814103f608b650e86b9144907ee0a089f483570504301807d0c421dfc33781fb045a06ac0938fad1406427c42241ab828201f40d582dd264a080c8e689bc85bb05040fd807d024e3eb441386b9103908b60a081ab041a088461d81810d1e042a0fdc07d0c0618843bc86e3028226e491e90ea828306ac301820d00fa050431087790efe1bdc3ac866f03f608b405182dd061208a419183751136431c2148175213649e462f437595961cc46b44323941a2b4a184c1ab028201f40fd822d01460b7418486b908763172184cc690f6e2bb216ec22506c2180c31087830d8a1ddc85387790dee162494782dd045230ca16ec27918d247dca2786b924e24ddc2cc859b035a21f44678e74845b07ec03e8603028218843c186c50ef21bdc37181ab041a08b416e832304523494257830914ba466458b432380fa180c31087830d8a1de4371820d117e12bc4fc8309a52a43ac101810d06464ca216ec07d0c0618843bb90a70efe19bc3bc86e305ba08a41848b250e622972184c30121d64d74247917b13310b7603e82dd21d64d7424786c8845b07ec03e8603028218843bb90a70efe1ab43bc86e30356088461d85470a92180c03e822d05bb2d7c9328b7c845b097c59241fb80fa180c0a086210ef21bdc0d581fb014608b416e83750efe19bc03e909085bb2a5465b8e3b181d08b611285b283f705040d5820d00fa0b7430186210ef21b8c2fb822d0c2e3aec18484831742217c0a2838103f6523a116c6030c421de43ac86e30612226c214822d21360dd665887f924550b7603e86030c421de437182dc86132c7c9ae895285bb0dd4590422d92b62ca43d88c0e828306ac30f820d05ba)))) (q (q (ReplayFast.packedGroup 6 0x204a10dca1902da0d6410d81cd023a52cc483421b90ea205400d816d06b20a7404080bd05ea0e1c0f2416d80460d642fc837102da510c6b6837503a6195c3ea821b0c620a2c904421b8faa3a8c5c5811928860d642fc8a350436170c146852286eb05b41b891f5228e132a0b6c37102da1f546e882bb004612cc7518359102a0d7c1ba802d090a032c888814509d20fdc8ca437586e205b43ea8dd10576008c2598ea306b220541af802d090a032c0a284e907ee12b442485e1079e4e7a0b6c87506ea0dc4a59837506e20d6440a821d05d600bc0b6437586ea0dc41ac84e3039a04749d581e507424fdc0289373070d198600d85ef0bca17c49cf84ad09e21c720b6c16d09950dd61ba83711c26138e01184cb0c263b621bac4e306e9020e0418fc48a932f8c6258d73159a3b346bb44e3864a17941b8835904463b6426581cd051606921bac3710f8217949d58ed909950dc61ac83710bd60ca4112837487a7138c44c437586b2286432b83710bd60ca41ba800506e2008c50c84b10cc218b486e85e70bbe0b9492a85e90aaa2db21b8ca1906e20d6432b850307410dc61b88a19004612cc30d830f28860d64184824b068d0dc62a48a190cae008c1ac88750cca08e41d0867106e20cac2f885e506260c4444c865700460d643d283fb07a50dc650c866510ea152402a83590472195c1d086710046084c43383d30c2e0dc2332d21d06b2286432b85030735152650c80230cca21d486c85e50be20d64198865707421524271837186e22262332c66505ca0e1a332c2e506b20cc486c8a1906be21d42f285f10cae008c1cd84e31132032c1fe868e8cc30bdc3308cb8800b00243328661049600122a6c69f02d50dc62fc825d00aa0c9410983710a9a096a2a4c3590a911aee4f090868d730b141c346a18686092c0f2469fa43a3fba347d0d904b20c44124468d864643447f746759eba272c7ab467189c638840a24439a54600b421c465fa30a11b22a3cf9d02ae05547c94371a486370c01841038cbe247a011c3590206008c1b88546853b52ac14e40238206008c26187d504a24eac26441038ce2451c0118413004619c43288103098919c601184c30cae1324081c1cd023a040a336cf211e1d197e48d891d2456248232cc3871e11160e2c1914c8c8b10c4065422d845a188226fc24509bd182e4d0856f1325099648981e4838f071c13245b38bc60f022cdc59b0a82150c840459ba06e14fc81f43b9a28e13220b6c6511ee20ee20b5c3590ca20e82011c359004605ac0b6937d053b433c198416b82d6008c1ac816d295637320b6c16b004613247b891470ba105ae011835902da05ac32a835904a20a7411c83a1073243ec33a416d8046166c0b6937c8b3719541ac832b0bca43e49c8810386b2040c1cd45839d3e258a0b5c33102d637322a4d0d906220ee22a3c6511db24d042f2835f1cae0ca21b8c3591db205bc2f2832a8047287c011861f06e21322116c77f0d5a08b227fc76b08e10dc601184ff06b20dc430f835904a2151a27fc02306b213fc86c877d0622028c12e825905ca09222a3c239098513fe112821d09fe008a291c58b230913fe30f84c300fa17a49bf40238712008a26fc359061e186429141038656040c0b943e9806e00d47b041c7a3a6071a1e9c25b20c20e621dcd06507310dd6330839886e305bc198435f8cae33f2091c59122c5031e8df83c0814317bc1e04023814213142648f7100460d7c8a380c70b4a474c7e788fb139e04d4503402386be195c8a380c706b23dc4a2885a51db2048c2f283290656088c092802d07a6100c011837506e20ee42b785691aa10ee684383e90b1e35421b8c13506e10dd67e68fc708163f22011c0230ade15a44c6437186e22762011c02313060ee449a83791285008e23d802306e2183c1ba43e9a42e1cec3508a27135e3d9c4f343b992fe245449a89430a1e163c32f4371a42e1cec34f84fe8047008c48b898d06e225121bac50b078e1d7c18288f686e31d247b3435f9452451c063890b13be04d47b88a470b4a3b9451e41c7a49a33ea050c0a1097e288a050ca231ee216946be8651029e0d6476c85e521b20cac0b6816f02c60e848038f491f9e028406a81a91f121c440e3435789e60c8e064838686130ca4195805521850a760b58e8e852f015c1e9826d805a0492132d1cf19ed097e3169142845b099467f8d19197a4ab468840239322008c4c642299c72219440d410ba52628ac32240f78c024ac200ec01d01ee2f1a00ec10b003a12cc07b89d10452042c07b801d00fa187c5cd8bbf067a08b41848bc914ca0b549a18bcc845b2efc31685f70b120d8c8c78e7b17ae188c3bf86ad177a2f243fe8c3b175e008c5e24229845203dc5e14229803a042c259810b01ee00745de8601295e12f45d7420d8406495a085cbc101ef03dc114810b0c06007403e8c870c461de437b8a1f039e04741b08c2d103e067a07bc10b169201f407b8521190e30b430186230ef21b8c94a87830d8a1bdc414825e81ef042c50f822901ee180c106807d0c461de437b810b003a073c08e8361033e05d493c8c53041a180c03e86230ef21bdc07b801d023a08a40e78361033e05d493c84670216028c9d584eb18b6080c8fe8c6081ef00740a7810b045a08345a4807d239a180c31187830d8a1de437b83570c06) (ReplayFast.packedGroup 6 0x13121b8c0bd017e16b2198d3b1221a39ac2684309857a0bf2156c005066109be21288c10b5a239c427418d820609bc70985e5031a43e4156418d820609bc70994b30126205400d8457000a0c24261807f031a16945fe84691e26096a0c6d4b323d2090c052818c8613040c137811d2966024c40a801b08ae12dc0528709034909be137810301262054017922f10d23844156c5e52192115c98285a484df040c049881508ae432400285f9055a0c241378429098e18441ac8d251a3a44c468f43599a4a2f041abc373108d0c1e18387fe84df17e4864810301262054156800504de0cc600e8d228613006c0178093002636ba137c3bd076209bc309862d08710ab60818093102a006c8648005055a13c41848427014a11845fe825d064a0672184c0cd0b4a179422b9304855b179422b90c9055a131c87c85a50bca4c12183cb9d06f24eec60142ad8bca040c0498815077a00b496b426f8c264dd2081c103143212fc137429f8446399a14ec25d053e096214bc3c71a59040e0818a19097609ba132c0050039086e38d814883cb169413241db933a252c4d0891f1c3e26920b5c5611341040e08180e70515041e10d860a820700140818015004a02e40ed812502d5040e50c81030a063bac70885f1000a0e0450c826f09621f2c27b810709a60792137c005044d04b64fa89c306e62742081ca190a06001450c810306620cac11285e5062604b4258864f21f2052476e8f07104601aa096c10306560c4c1988213044600c450c84c9028a0cac2f285f11e0e25ac272889b076e12b2081c12d28a20a5c0968a190c9e3b7425887cb28a2001413790f90bca0ca41118125005a100c5028381020608fc0f08905051b15944b8426f825a286432784b10f96514400283810bf2162ca4081e484db2134132c9e120ed089e00e8a22825b13842648a19000a089c09690c6844f0e040f2c1e503c225aa10dc5730ae226420f2c9d513860de44f440c7a12e031a0b5ce150559040e411800704d903fe05e8248819b1314265861321f1001e3fc856510ad00160028007097a008a00fc5951af1001e00388ad0009001e002802300fe286408e84b70a210016011800508ca0d6400285f9000e37a4775832b0bd6195c9a64007800a008c003801f1ba23a8c0ad401f803e08940028023000e0c9410183590cae12bc18484df019a0e641258340800f0014209810306b2001432b801f000e09441cc822501fd01ae101806a82070d640028657003e001c128839906be21d41918719049a156420f802281ff080c066c36700d5001e00283590cae001c1cc8387058a096a035ca1b1442287489b8a24800f007c1118005024a03fc07d8359000e195c27d8374803f00141ac80230bf243643be85eb0bca17bc209848700f609741ac877d243a0d643be800521b217c420986570736224c27d800789a6285a002c359004600145c5816b000a001c1ac832b0bca3b64263400786b200141958313043608745c5887504461eb4112802307da001c00f86b9243a05142428660803f008c1ac821b042608741128223000a2e2c19588750f5a0c4c00385e51db20fb42f785f10406007c13a81450cc20f0c14685a50d7616949c0877908ce1bdc2968549086d007e1f6855b044e49fa003c5e5000e3b641f840078bca3b641f685ef0be2080c00386b923d2007a003ced907da080c003809d24fe007e511930d06e1001e1728264800b00148a384c71dc2086c0028023000e0d647268dcd08d207741be8213053a01aa003c005228e131c0029147000e011469140078046086c1098223000a286408c81e506fa0c1c10e83670c3612548a38325044a080c204800706ae0d1c125824d003e17b4941851f00520fb425680a5089e1e5c239826d019a040c33a826f00ee19dc8a894372105007e1ac85f90b9a22f4886808d03420e5400f43578bf2128c9e5928311b63432003c5a5000e09442f4430787ea390412285590a3607d42d541e58436001430d83250d42224c1a284a310dd007e45988bb1162007c45b400586b2008c002816b860e28da002c4a1043621d41098a1900d610c40028325044617e4686862d0912101c44981e502d60d5c30e90cb09a112862508023096a348a250c21b08620874112820300fa4e043bf866f0ef21bdc21b84a10b6a347c271c58f16251286233807d23b11216212825a886321d410d8a190e4e0464011821304463dc41f783f7098d101e98884d287ef219c4088617044e2d6a1f8c07d14450dc668d8e531a3d00161b888750436001439382f505ca131c76c85e31a1a153406588930862135a1b8c8750436001439382f505ca0a7668686450fc909b67a3900502aa3f32002c29d000a09b41b88f710d1a101a1b8c4c7053b001443a82f505ca008c1f880ca800b0014263868d1cd1001600284a1043621d41368a0b0f49001610d82e5049608741ac822510ea09b43d2871b01fe0a7411185f9095a0bd4172825106e20014872848686eb48741cd437188aa032a14ec6170ab24924256426d8436088c136421b86b20cc479e821a851b01f4691421b84360bdc12e421b84ba510c172802321b221d41898a1913de1a3c17285e51db217c41f78737013a131a0b6c4511cd1008e10d816d00460d641af84b30517395c04080490661086e0b680230436510c5c5824d1152)) (q (ReplayFast.packedGroup 6 0x28742ca8a208153484c13540a1889a518a04ec3731b2d019e2a3866d1e01001e00380a1097e040a003c067029a001c11290450bde0cb2003c0a9013a0d84003814d000a0afc08e84bb096a077c0a484251e0e240a08ec0670152119415640a9800e047411d83cf263a089414e4007813a0d840338925000d029e0548883014d001e03386a9029a047404e83610c72001400390f90c2617941969341212e04b40c68381031106362358e56831341d40c4895f0296020a0c4c1891e96103c84441898822102c7a640ff852e15ac6d14007800a027408e836119ca001c1c0906d01fe3392003c00710ae0f1c3fc884d10ae3b1c9868e4e829b027400283610142053425d8226829b02741b08fe1064e0474033888325560a72035c04d0101019e002809d00ce04741b0812d044a01aa033c103013a18e40a680670659053679e809d023a02840818361097e3f8414e4103800a040a08ec00501423e64081c09d06c2089a07fc3c71435031e063837906e63002063cb8506de2e6a05ccc5704c62b6a050c14d013b028404e84650142040c2fc809d0172089410e84eb023a086c10180050702062426490f90bc6177c2f28de7065604340c680c704de03fc1e785bd1e7a07844af823f03960a344c6898f0b2e2652063c0a10206027405c822509d604740c484c921f217842f180c701c620520c4c0a102060274275811d1f32132208ec0a1095e001405084b101720894672801d109a0e041e7829720d903fe0c48e228173040c050809d0652179487c80b909d6464a05cc1030142027419485e521f2001400e85f106ea345a04ec09d014200141c0801d0b4a02e425d826c8173040c05080ff102a3a9406180b9000a007404e811d28a249b474e858a823b21341c081e481ff001400e80a101fe12ec4268381013a079207fc0a10bf2076ca28864f03ea520407f8eeb0b1503fe081809d0142076c0fa85f90c9e5204a28801b005e047407f821d0b1509be1378e2909a107d60ed80a1097e02840ed945103ea3bac19585eb271507d605081db096251440028381013a040c086881303ea38443e08203031a19749c541f58142076c2f785f10962514404e80c7879e031a0edc09d0b4a001400e838104d9063642b8809078e0a7a07fc29d11aa03fc145409d800a040c04e881500020e0483a8e831e650276081818d013a384c0508f9903ea00140c68e1102061f04188809d01423e64709832b289a086c00e884d03e20e042fc8f3d0cba096c121817b03b60784282934c8623092c2ac889d06110636050809d02060634a59811d039e262a0c6c0a11f32040c002818d102a030c060801d0b560cc20c6c09d01423e640c681f587de13220c6c73723d20b1c92a85f1249213440508f99000a007468b409d8142040c25880050bf2027470887c11c260cac109822302320e74188881503ea443404680b90182068417e831307ea4e14721818c8627185c58883d2862300a41fd83f6831b00740c6409d814212cc08180a10c2e0c442588005013a20541ac80b907ea0a2c3e48e43003a0cc204ec6170be20c4c5ad83fb26b60b1c04e4375933e226c2728815076e12cc5074359862217c440a8015011a385444c87bc8143040c00280a106e90cc6000809301220e04471884d0af90636048838111c61f7c42088ef11d2213470f40a181420634002838106b20ab487c861120ee0c966928d1d0b2e347a0e5d093211e103c7a9401f9b6235f400f8d80814300bc05081cb08da0cc401780a1075e0eec9a38005031a0e0413a8399014200bc0e5846d06b20c9410183c086b300141ac4331843a0c9620f829c83970284081818d07de0fec26183f907f60fbc1dd801b005218442ab84c5048652cc08e93ab03961c741268e2f02e50286017846d01420ed4192821d084a0a72192c02d005e11b401480a10f3e162c08183b5055a12d41d9800507020e5400485f90982408414e83250e1618a43204325800a1794192862b267a0cc488693f709a24d2c3aa43b581420ed4002801d031a493c69140a182060e5405087c1000a38440c683bd044a080c017827507020efc1cc83c19a4a348489b8d1c877f215c3fc8d2123be347a1dec51b0b661552050c5f101410e56156818d077e493c236842707290e662a48d74872b112c7348401109d06360818005031a0dd640a879925f906360c6845b005e390c1ba82ad21f21794308832b279216bc2e2878086eb06340178e430206116c1ba85a5237216ac1f78edd057a203c12d8637295a0474058817127ed0dd60c685a507de0fec261426f81260edc40a418d831a0ab413790f90bc6184c68684d108ba13ca14fc8570ff20c1c23d85090a56124a137c2ad28a20634081826f053e384c08e85f10bde13041e783c11d6e2002137c2ad28a200141c0818d0012040c1ba83950f8e0f5c15f802907660ed41cc821d04de087400285f90c22156c3d082c7064a16ac44e924927621d5426893a887330ab41ba945102060634002838100120e543e383d70766109412c82c7249250921cac005072a1f04195822302320ef41cc85e307da156c2d243ed858e05ea1dec5e10b4a18ac3f3886487331f0411182130bf20f042f9881503ea184406085a8872b00142f885e50bde18ac1e087e710290dd61569451031a040c1e7800526821f9c40a85a511be) (q (ReplayFast.packedGroup 6 0x1ddc853877f0cde1de43ac84830966042c617822d1695042e09f812501fa042c9d28c86823b037c30f8465001504560a98fb481fb2ab46158b470b02321206fc0fd00fa008406f91db023a188a07ec11501bf07cc010800500fa037c07e812713ea287c5108a1d0b1e11f416a85a5108a3ec208aca19143e288450e81ab142d03f650c85850bee00140108a1706ca048206fca19097a01f407e81e101bd03f69918a1900fa03f42fb90450bce17bc2f08789002a013412e846302f903f625980dfa3b618843bf866f144228949728a1c8043084c00280df03da0d7408a8515265235bc8bb8619290a0084897822301fa023c0468e8126e103f61e585f70f5203f43cf414386ba07341d040218c6e18c41e586190a2a0d742fb8e7d26e2206c3d4889501fa4cf4886879f073a0084123834a822b084c08a82191d81045606f81ed06ba084c03e811506fa4e740a182cd072639dc22f8226828704549ce836703da1f546908d2524ba347208ac1ed0426374400280df02860454166835d1c9a01f4113411586ba0974784807b0a6a4dc43fe8115067a03e4896871c844b35046178225045b1ec44ba422596922d1c52c850f248a3a620a1c0df00fa12f40a18f59059a089a0a1d45b03d90426886872d0211037e0a182eb0c3e037c0058143042608b430c8245265208941f2422d8c3e037c0058143059a084c002807d05ea0b941138ea3019609940ba822d09d2112c22687e524824432116cdd106ce187c00591db0c421de43bf86f70cde08b411f426583a60d74391423f8b763502116d0ad256e16eca0f8b4a844f348468f93431a49089630c824525d60b9488e83fd0b55037e0a182eb028609cc06f807d1e3626b20a1c2132086050a111c31524f90866909948504320b04670421b8bee14d42f386408287086c0a1807d0c3e087600586270efe19bc6908d1f2122347210dca1902871f540a1410983a6042446e41438426187c10d863f0472285c264861b10b2050c41f421b8a761f5450b821b000a154c109861f0446013426481d70439088e86f931d07a21f0c1d994b0843b094c19f81728437437c42c8a168427084c10d8bc08427087403e821b04260074316893d0c06188c3bf8d211a3e1b94692421d9a1a086e10984130039084e00e81eda73a07b20fac005137907b6510807d144a287c0f2c70123f5072e153838b05b50536183880907c21fe209fcab5191a34dc3988d3c824b300453d92b7266904863299480823306dc34c40a39032004a03cc42d22d607b2003c6a50de1001605180790c2e0014003830f048a0d0c82080a3061e001430b8245068645e416b81ca80f3028c03c8edd0c2218e4003830f048a4a9c87d80f902c64faa03cc0a3000a17e4003830f0c3209141a1917900f204646af813f0396410410984890451046603c80050146001c30c830f048a0d0c95391790bf2391c893905e80f3001c03c91f5023101e605180070c320c3c122807927d6009426a8a2e823301e451740a38bf200140518361000e3ca418791f51c4e1df40908119042607940fa8615096a053410d862d0ff6120c86984d1094604942538dee84370014003830f014647d41b08e2702420794794811903ea12c4686414d849a053404041f58c2a4fac12080a507060d14893815f0341079603c8d23014617e403c8007061e0d84a1f91f50efa084c0f284650146001c03c8361287e17e47948d170b1618b48c241e58992345c0f28d22831318547c540a383ea028c0038a19097e12ec0c441f5814612c450c40c5852e03120c4c6150c56193c262412584b6483438140b98172363a08fcf611dda054c7b1411780320922051ca2300f301e4794800680f301e41128265287e18fc05185390bc20c3c3e080050396090450b905f070622841a240a380f208941328dd9287e18cc18787c10bf2049408b80a300ae1e2498e85e30f86047a092c079044a09946ec8057061e1f04002812501f2512c2a740a38f7e23ca03cc0a300f105369eb8342825b45e400440798bf2001c187812d0406084c1118079008a186c0a6818903cb1734941889a829b343468d8d250bfa053203cc12d0406001c02291db0c421de43ac80790c421de42338e531c3634c2096c007008a0c3c00285f91bb21f0410d8007061e1f04022812d03ca286423281f483cb087430f81e4843b001c18787c1124a04b210dc61b039608f410d89e913ee28c41b78a31143e48fc688421b8b9a4a0c6c941e583ca13220fad1db045a287a0f2c0071bb2045c18787c1000a058c0f28429296220dc1c18ede83cb287c50d8a1d244228920f0c4b31431077e12585c683970c3c3e0830f068600146ec920d0395076e89b94471c2d072e1a391c304a504b60518007061e04b43e08203008a06240028007008a04b4713830f0f82084c09081cb03b647ec3928d8a83b71de43bf87770eb219bc85381db03be329c6048a9119463d9c65241df83be361462888af1b0d077e0ef88c51b1a122408541dfa74a165499a8a8083b7362c6ca8c5915ba3d9c6c8407980f234ba0e5c005040601140e586211ca61de43c184670d8a386c6ce8d9918b62b7c4eb8cac8397172476941899a221cf4687414d8c421de42338e530a52386c466892a825b028c0028007008a189c08ec777214e28944fa8a21143a4e944f24103a15a) (ReplayFast.packedGroup 6 0x45c48a88497088a00348da400987020024214865d029a1a2205fc405080602fc472415b92ce26641f08982814711442d6407b80f609041dc84091dde1194123815b008a07c405182510faa049c7d682650b4a421a0f8d03d0666096c12c8f47050a414c21691590cee4dbc3ab8f86837f07c40df40f786be03da0add147043a3bba03dd1471dde195c03d8127161a07cc95080f680f73bbc1dc815b04a6090477786570772451c1c48dd11ace01ec17b828b0682449c14092f70056051a03dc07b0cae359c1a08147005608bc12a425384823bbc1dc815b0cae451c1c48dd10682359c893825305ee09cc140828b9172430440e8a03108a4b644de428186663e847d28f9506f63e8a139c28504b1094e32b8d6704a60d02120ceef0772090422f426f8306157a11bc45d046d094e12981470056005c117426da06e111481d426b808a42b2132ca03103a1654413425f8c0a43c2123c5f70c3237cc122851525d64d6472342158a2a4bac122942108b6061c12285150c3217dc97593592666508422d9043042a0ebc299946f1e1108fe30a862b0c6e42848bb862f0a2a17d4122911d26660ebc10a422d8b2a3642113c24506824ecc53094c083db091400281ed1c8a41ac12c42258c6e18fc1d04223a24e101a10eca231a2e07ce3ea82e503e6061a10dc62d048a086c89384070c2a17d42f685f11c8d086e12292a70682442c4e441ed862e03e40f6421996f615845b842138eca4cd2107cb4304122aa2100c371061107ee582825883e7139c241845f099107b612292a680ab015411741e184820cba0e8c1db1a3907360158315047a4faa0e5c6e30dee040a0e2c0d10e9903f6002807d01f906ae8a4839a8263177c91d41038506491ca0f40fd826234940e281ab05d604c4081835d039607341d08637020603f41ae91fb0efe348414c8d1e839747ec3bc86e3178225b487541c582622d0a0d5c13116864dec554413182622c3408141318262040c0e281aa8263040c07e81311ba1071617281b99d46117a0d5c10317560d7411c81d3084e0e1c162923504ad04c619184fe81fb040c1ae80fd0b0e0bc49e3858d02622f343018d3d27a6522a098c58d0a42040c1ae81310b0e0bc48fd90ad0efe0d9c9e9925116922f1c403880d1d6a0c0422181fb18b503f607e8b4f156a06e49aa81aa81fb03f423281c5041e2f020e2cb4922ae2b3a07ec103038a21d40e880fd0a421b1c2fe91fb17821ddc37581cb1d6a0c141bc858d064a0cdc1188732839717f4a3f8c2c838b040c17b8bab1d46516c30f84c903a20c8c07b889b086a2e949378c0481fb03f45a741b9a6f62ba20d5d37b14e904fe181865a82070014081412d9c364f6c39d410380fa040a08dc30315c1040e053820324ae26f2053c103000a28940538045137a287c2fe82df13c9029e00e80a71431044e1e3895e814f029c081c0df1435029e08980a7008a510c32b811b05d6359c1b390430206289208dc11b1379047617b90428227037c50d80a7023a011408d8112823b0bdc32b858708860d6c6b3835f10b60b02089c0a7288626f2053c0a701be21cc089411ba6f626b2089c11313a2287c30186230efe19bc2da85911449044e0538a2082170bd417288750195029e03e82f7014e110c98c8465166e2402053c10b05ee046ca4f8c7310ea0ddc12e9067014e09548128f8721d20d9c164858d022615441408fcd215a12cc842913920fd046e00280df144a286c2fe811b02390496751842e823b21144d4918b1379042e0858a188237455c4de410b88ca037c3638a1b143a0f1c39441099d46139c06540fda6f62ad2007cec3001d03de084826481c70d74a4040df814630ec010c2130042028c9929043048a4bac12c80e50611028e01080e301464c8c03e80de8147038c010807d0146037e6908d1f1a4a32044578c268147038c07b83cd01be4114a0985ef0bc234342fb833d0f1a028a07bc61f01c601f410e80de80b7027c02d40e381c64c2c21080f681c7008408e807d0c4e1dfc337800501c6042c29b80fd154e31fc68c85811681042e0928c2e81fb17b43138777214e1dfc33787790eb2417c0858175185e35045a593d91911038e03e811d01be189c3bc875901ee0f3409f833d01fa18fc29a85ed01c6206207ec0df023a01f431387790eb20014109813f067a03dc08d80fd26e214bc212812c827f2a9c68a8d111a263d9c612412d879a0f2c3d4879f047a0804139825681fb01f40028021023a06ac8ed811b01fa141410d40fd8c4e1ddc853877f0cde1de43ac85a5044a049409f80fd0b2a49749d28e4b202607147b38c86823712f407bc61f025a132406f81cf029e187c03e811d025a03dc08d82790b4a34546888d190b2a06e4803411b86c60cf412f87d30396046c26441cb86c616240f6411b839e0d8c12f87d3067a4c7408d87c3091213e426841b9a15a42a497381b9039503de010811d00fa04b48ed86230eee429c3bf866f0d5a00140f0813f024a03f49d2859518fa321c07b8c6c83c3341c6a08d39198e4ab4699411b8236126a096c11d01be0084002807d0356162429d858903c24fd486f84b3282e44344558505025a249a0f0c3630b120cf4744889b04be12cc28281e103db39fc28c8819013e07f20f0d0ef1bf606920d5c1ab1a2a31fc68c8d13115e30920d5d2cf0c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x40c406b805d24b6000c15088030b35088e0a782b0843f005c108c5031fed067600b8ff7029e07440c240a9802e3fdc0a781b32076023e46584a3020a088c277401781523cac00b8fbd02a23cf47d04017a07a053c00b9127092a4fe404780a91e56074402291190436232481b903504da102c3a984270e2a395c9c28695202a210c292859b0af1005e0548f2b029e07441088016828f074400bc147002e0b2a0a3c4271f42074410d81bb01b600140ce903d206a051c25290370816126210dc425009a23541289384842302a4795814f01f2001483540a98376053c036815720e23e8407c8a610151083e0028126815301b40dd80a904da40dc0ab8fa120e203e406a814f028e12540029417206a1da401d8bdb0ea5026604c9038840b001409440a99fee02a479542018eda4bd20fec1691f7907ee79581f9a06e07c6207903c83c3104481e41d181da039c12d4181835a06a481d8fbd0946234a0bfc16300c902a60a7907102ae128c0328fa08063128c7de40219c163824320401f803e02a464080311a420b540108bc11a3e0ad4613403182fe00145a180a9190200845e08301003e007468f80311a46309c13193530df2193437a8d1b05f60b342c292950b8e080c2c690450a0e2e7a0bfc021178200145a1801f015232040bf8d1b252e1b848ea86e30e0a1bac8538279041e0c046928c2706e64b1c87a8f3121c24fb487691ef059e0b4c0d684490a821a42018c0a9190200c400f417f800a2d0c0108bc1003e09e40c0817f1a45060600f80a9190200845e081d103020b5469082cd03c2411499183070a2e091c1e841e1803e02a46408021178207440c082d51a421614166864d0b8e16340028b4304063cc469241d1815232041b48c26830302a464080211782007c1c687050dee00c668f9199184d00860548c81003e008400080451a46383469082d51a4a00c468d823f1a3a1654302912b06de309a018c021008a348c7068d211a1a02a42b0856f1a3a00c465f4021800a2d0c0548c81003e00846918e0d1a420b540c08d1b208e1c141c68c2706de34920c0c01f015232040028b430042348c7068d2105aa343413c90670f1a349411f8d1d04024e3a010c01f04f2187c01040a9803e09e4054861f000a2d0c0e8804500430604613937b0ef2346c37189c5004107460028b43003e09e405480fd1782346c0bfd457004104b6131812c8153094c61380a91a460c0c50c8d0d0c5a24f400f86511a42349468f8263025a0de494c8bc0815302a468d412d8b220d4437d86c10b921e5470240a99a46451c5e08301184e02a41bc8d248153347c00f820904c61d0200fc01f1552349450c8d0d0c5a02a49488d211a3e0d7432891431a36142c7b8847f05d634741b38561025a097c101823104a902a60028d23015201140c087790dee1b8c6138a1906ba2d0c18191f904060b1469180a9008a06043bc86e3184e2d0c8fc820305d6037c68d8d250eee429c50c835d1a42347c2fe8e0503e20812054c0fd02fd007e00f8aa9015206043bc8c811a4628641b18c271a4a0dbc3d981bb0396094a0c0c6271a4502a66918c81015205fe16b8d1a815301145e08563184e10ec692401f803e2aa202dc78f0376072a018c4c1096a086a00fcd0d0626348468f80311a3a06045e08d2514320cf400f878d00b632fc1158d1b0ac23a84304879306ae381202dc40908d900c630880312426016c2f6851d0a36479c05480c902fe127c279417f850a134202dc5570ab6116c8dc40318302001450c80312742016c2f894b7063213440fc828480b728640c0803127421e3430885f500b605fc10f8e9082ff016c50c818100621e3461d8611000a18b42fa8d1f1a3634845e08b431a4a142c30483010b2205fc2f9801308f2027c3b982950ece0b342dc417fa74218441b181e110c900c60e8803100b7084496540318f1a18441b185f500b6146c82f817f00621b740f0c09f25da07f202dc3630c5a17cc00984cd013e087c94691a11ee60a5402d915a83a31e3400281d1067a0c620e8c5ef0c22006410881f92656155c11b889d05da13cc12b83f5097202020c0cd2103a206041108d1a8303074450c83631a360cf42c48c3b26164b440c08d1d003e16943cf90870ad232fa0e8cd1f0c2a17d450c81e1067a084410f82030c5a1e3469284890dba07ec17f822903a107ee0028b431bee44f42b78d1d26c632fa0f0c1e11a4a164418b824503f6089a18bcd1d0b4a158484341e183c20e0a18ac50b244e172c37d431395522864948862d1a190c46308861709910c263d48348855b182415641bd800a2d2204cc3a71ef21a0c04c403f837a00fa183c42126450bc60028b2e843308645b4413d85ea0bdc227813d1ba211ca09ec13d1d46030c239412d8b2e04b2174c29f23990b7e1bc86fa85b7098c44f828285af088406f42c59c9a353422142c19b9a05c42e842bf808a455a156ce3b06f2482a14fc20301bd0a6603e934285272bd41048a62851b2cf48fc8c208517188c8fd85ff19e10a1621a845705d104e6078813885030fa4038427380c6022c21f91b081f706940d080fb20d5096607e801c84a700145a142478b0a4b44991804d0fda02f4a1541f3841207ca120c2090ec1087610483030e8907ce0028b0083e30d9c784405180a239c4862829309f905362078578801b) (ReplayFast.packedGroup 6 0x7a40598416810b011c7de805120620a84054903500763e840488843207e060c81b91c51eea40f48c08c9d107101460e882a705460aa4819902b207e02443a84047815e00c481c80a9206a0e9c01d8fa10086024c0d6808b000603c497a873501123cac0428f75008e01448184047808e094480a81e90135014615382a3055240cc8158051207d0226866867d011102a606b8fbd00763e8404980cd25ea45f435b8003015202b47ff40a98126035c7de80cd00763e8407880a9081200c481c8441035a022c0018e6d1cde38f48db80d101aa40c47ba8f2b008e4e34738829105de197a066c495092e033206bc0a9114e3cac81e840f206e129423b40cd88ee40da054c0a9019a229c79540cd812606b401d8fa1000600dc06a84f500e102ce33481c28153024c01d8fa100063ef40598f2b006e0354038867722e2003405440b388420744026823b01ea3dd466980d7197605dc25c9021001611b2054d2f5206e125423b4093812640ea04dc2872055024e0e88fe7084200c481c8093206e10fc031808b0006074481a844f084e3cac81e80d516f248a4000859b0cee060436582a10195024e0e8849f08b213dc20d84751c56225c261405d828e3ef2018c0311fee112c02e83b7086900c601d8fa1029a40d402181d11cda39bc0188f750896140c96a916108e640dc2048427207a026c81f80931071026e22585bf0b7a46bc944843481273cac00194a2806300c40b8844b0a06109c06692588063024c04a814d206a000c79580cf0062127c81d813b219a19f405440319e5612540a6903500763e8400190370ed20a0433b915122e21d4c059826d27e600c2049c14d02d605b4049809a82db05c4043416b829a40d401d8fa1000604047de80f109da40ec470903704da46d424b86a30e2e1d4c205903c82c746d424b86a30e2e1d4a080c101125d05861798070827700ec7d08003092a129409d8fbc829b1084229844b00ba45847fb40f98b3640f204dc03b1f423f7c79580f3000607441ff8769270619dc33c80b50d0a05e40e881b3036240ec81984550f3a1e6c04d40f59f7a06a401d8fa100063aca06bc4951f7a11dc81b94332829021601d8fa125ea1a6c342918080bb40dc22581d11cda39bc02e8f2b084e50cc238846f207602147ba804722e6463c219405d80ba40dc06a80890cee19f48a8866903a203d481a903d107240fc0c080d7109103d600183b1099e190c81d4089807628047d0405d80763e847ef80f3034e01740dd80891e5603547ef81a70006070a044cfdf089600ec0e88427286611bc81d80891eea011ca3b915e81af000c15e82c9206240cc06c81c0810b0844042844500c6000c0e881ad01a245141508848811300ec7d0800301e606cc2818ff7257e0176a3686b480af125424b804f224e3ef2028c1d108a21e72027c49703f900ee01d8057009e1cfc81a404f803e013c0288f2b00ba3dd400184f72076022481c8441074e03d406b871e81eb10ac81c40d7a33a1d72044c01f0076015c027867b0966083a02ec1d1009e12aa01dc057206e007c02780511e5613dc81d803b206a01740b184b31f7a125c0f88cba80bb013c960403b803e140c7fb84f72076013c0288f2b01aa09b481b8003081a00ec038867722a200343a98fbd092a05fa02bc01f009e12f4107405182de083a027c04f206a015c7ba81951fee063c7ef81a700063cf479580d502c1013e02b8f75032a3fdc0c78fdf034e066c027801f03a205b402e80031cda39bc06a81c30d6e19a48ce8051202a48cc8188291230901469c68e6d1cde22941448051206240ac136808880bb0174795405781ea3f7c0c8816b1fee03e479580cf01ae40d402b801f00060744737842109ee140481d81ad02da0f3c0e190370a423b2435b8471207a01f436684510b36053204dd02b013640c20b6c41508ee11342589165001611c207ac16b1fee03e479580d7206a02540018175257e068435b8361233a45f49c18409003e000c27b90ef223e40ec0b183af1f7a40dc07a91b482d7140c00f40f981ae40d40e8805c81af035c0678f3d1e55035e00f80f91f7a3cf40018f2b0a063fdc06b8ffe81f3007c00180f902c6486c81d80491e56140c7fb81ad02c3070c06bc6b7233a02a6914903c809303e40248161040902660b792aa811f0c043f990ea80bb05bc10d4035806a526c4c940358ac605aa00bc9850007005c7fb814f03a2140c0ee80171fee140c0018f75011e3cac0a78e6d1cde01740cb80a9206a45b401a840908364dbc81e825b206e19dc1d291511c6a05b481f403580063dd40478f2b006a033c0e890bf08ea40ec22580988153001421090ee80bb005c7fb8503011e3cac7d081531f7a23ac02e84210e120d740478f2b1f42054c7de8003029e030c227844b0152236c89681a28153001403d814a80bb005c7fb808f1e563e840a98fbd11d6000c7ba814f206a0174204841b26de40f412d90370cee00044218187074a45442cd843d07cd023e00b8ff7029e021e213805d8a0603342364003843e005c7fb819d032a3e840cc81d11cda39bc1118f2b006e4b5481b800308de11b422584510b8640e481f903d206214fc6234003844620ac00b8ff7033a06547d082231e564b5481b8421206a0e9481e8409029e054c7de821f011e09b40c58fdf015200dc04380f3011a)) (q (ReplayFast.packedGroup 6 0xd74707408b808a47ea044d26b1975021e306859506e6084a039c5950ace4b9a038cdc900df3b5c2068ed080cf033c343807280af01c453940538406029a026c4b1003d00e600f802988ca253404480a3011206243298585011200e4822809708ca00a403380932176021c04d83d10746014c03784b10c3e013427b85030a4216c400290ef0116015c2ba874f22a202a42078efd1dfe1bf477a40a987b625842bb8bb3026a3f5a02bc54307c2015c7cb8ef702aa2582045ccbb081e3bdc2a18d4680534a64014406788ca022404b80930962026c033897b08ca022404b808b0137437c054406780de022404980a300ce0f844c3808b821a01342818f0680cf11940868093009a140c783896080a701bc04b80890962024c02684650a06028c04d805300ce02b4045896080a7437c2588052815b019c4bd40ab8932209c1f088fe8147194c76e406f8112194c76e8465011212c484b809b00de025c86f804d011212c404985031c1a40047a18149006e46a47e4409b812e024c232800521dd01be04484b108ca017684b8fa88073025c04484b10126119486f803900a706240a44039812e02242fb85e70bde11942f0878900a6194c28b911f0a2a12c46c485310a32187c049804d09ee140c051805d1ec200e40378eff1dea125c6a385430a7e3bdc0558f0280df14842d8882080733bec7cd8f9100723e7a02ec6530b0a140c27b804d0126022425885190a2a025c29884651b12178428b911f0bee179c2f787890066014c04d80a30c3e148402e806f015a3c740a88f0a815b055c08a406f8ca614842c2850309ee119402680930112187c25885190a2a025c2988d890a2e447c2fb85e70bde17843c4803300a6026c051805d0b6201bc0ab840f0756047a037c09b0ca614842c2850309ee119402680930112187c25885190a2a025c2988d890a2e447c2fb85e70bde17843c4803300a6028c02e806f0a8614fc05681511e3202ac79140ad9e223c14055c2c725320922037c4650bc2001404b85f70bce17bc3c490df0a2a024c28182dd104d01764bd896100de0174045c3e1130d01767788f1d1e163c9c0d4874b04f209fc02e8f3880df16c4056806f081e46a4500919d1faa1adc321406f815a02ac045806f10423ed2045c821201501be0458441092e06dc7fa923100de0a8433b867f22e21a5409c8575066645041248ff881573db40558f68815b273406a80cf1eda02ae24b8f628147019c4bd8f15014640447ed80392051028e63880a3092e403401c902681473edc8c38fba8137022425884650bc2025c2fb85e70bde1e24029803321be145c88f85151b1242ec30f804d09ee140c2908ac50152028c7d79099201e42540338fd918e2026a054c4b124a5028e56285b1014602a42078073069e15ea054d00923523f4a051cac51e3e3d6c77e8f551e1a06b40a8809b892e080204bc0890b0a194c3c28532812712fc044c4650016285a043d3fb0a69013623285850bee021c29a93230bce17bc2f0804d0f11021e0438251049a088425f80b1164e194c2c292d100ba11942d880030016022403e8a2e8113414c8338f871dce39741558096810f11940c6823b26450216991823b04b901d62cd8b9480e307cc5f6405d84e24bdc90840579f26150c7c6404f892e2452023c5131691010e1318314805f00bc00d822e80772d9410c403186de09aa00bc50f0b2e005a016c373225500a62d382c703bd005e131830505bd003605e82bd2951000e001800d25aa3fda001c00d1fee00a40018165010d000e79581f900763e8401b8017006240e481b800300e9005e24a800d1fee00a44978167020204142818407002d00a6014800d02da3fda014cfbd206e00c481c803b1f42000c7958037005a07ec0149436805b3ef481b8495092e40ec0068ff709f64802014c7130e2e433434080ab27e5003604981ad006240e401d8fa1000602a481a8043001a00a4204842708363cac81b80d500e246741394029808e00c481c80a9206a0e9c01d8fa1012611040278f75005a40dc0148051a5be10aa016c0312072110401d8fa1000607447368e6f005a125425281191f79013e1d391810d0610aa016c739003600b422680510326013a028ce9d0149013e8c2864108ea19342614029801a00c481c8093088206b4045806300524852023c031207202a481a83a7012600ec7d08fdf286a1ac41f58f78805302a481a80312072024c220803b1f42000c06880d51eea3cac8e28fbd207a03c42058162801b00347958047084e074424a804f206e1ce4150844d0051013e049803b00ae125c027805c801b02b401d8fa1015240d402180312072024c2208003010a10240388677083640dc5bc800d1f7a014481e90310002210c2cd4085815240d40f080a9008e12541509035012607440429037089a1ce4014c02901950216001803b1f42010c05680710cee0a84018903908820f6c5bc800d0a7a3ef4028903101f217040514047815a00ec7d080a9206a010c01890390006011c7de80851e56022404d90370ed2058204dc4a503c232ea044c03b1f4202a481a8043006240e4049844100061024038867722a21d4c20d9036810b011c7de809309b200c401d8fa1010a03bc0798fdf225a236c88a4085808e3ef4028903104a2405405780ad015240d404981ad006240e400180852056) (q (ReplayFast.packedGroup 6 0x2cb20a6c005010e04ce57a80b303122cca098c087016600147068af502620c0c5c14131816638340028279007233041498af50a1218140a6831c810f021c0988cc1000a057466380d7269e04cc90c415d8a12001430280b30172257c0038b19252e0c040a6c6e70dc2174c353848d0481021e0988cc1000a02cc1b980b912be021c932878f0f221b8c36b9297003e12c40448b06810f053400280b3026233040438cc70c9a0dcc30280bd0b1a15042e382cd071a1c1438386e30dae4a5c9ea8b06829b0dcc1c48333070241d2043c561010d04c63028039198e165409882d5005904c601c8cc7029a19cc3ca827702622ffa0a6c0b3028e04c40a6895f02ba05860268cba82bb0c0419988091d2d053605c80b2826302cc05e86511db204c41ae8a04828f02cc00280bd1632194476c813106ba26ea05ec2f1028e31b4665863f0c6e18c405e8cc1228602cc9748cc7198a2a6416a92a9001502f6665814718da02f454c8209198a4fa460a404b86de012c9d24149826a052205ec0b3017a18dc94c40bd8c7e02cc31883d9198e051c5d78ccb198a31b428580bc82934cdc9da8de4828f18fc0a38149198e02cc7b891d30b4a3b643098baf017232ec0a3895f0296492a0a4c02301663dc400382c112bd051e8a380b39992001403e80b319820964056877908ce051c5a480cf2169051e66480b31996330412c807d198a02b42fe87770cb60c0c60a40b39992007c059852100fa0ba400540b38052331c0028b4901662cf2081c7b303760dbc0814115a32e0452042cee3010a3dbc7be41439ba2007a029c05323f104f609e814281bb053ca0b80dc822b49948fb844906e60c0436286bf0ce60e341c7929521c203640d68114827722446ac91f706e63dfc9328449071a03640d682a9023904e6056877f0cde4b9209bcf99003d04ce59e8379160d00fe01f87ee823f00fc8a2411d807e4d7a08cc03f03cd045e01f914e822b00fc88d4107807e199a05bc03f016d004601f8010820b00fc3314101807e1672077c03f2249034e783817312ed033e1e38b2e817f00a468740bb800a2d0205cc4bf003d0216771841904fe4072034c609241d016e5228a410b222922025c05b26d500fe01f804b0ef202b4402804b0ef2428c01f404b800a1bdc3f491ef104900fe444801f000a1fa425f87a3022220946ea91ee807715b4068400790ea053c003803b0172160c17b803f023a012c03485a10b46021205cc23b2345021602582450c3200bc11780cf0f5200ac28e8309254e24b40659117095252ac8d385f280d34bac034822e807f001c01d82f70caa053c01f85c71e121964407841d233d00fe003803b0b42168c07380ca8077001c17b825b0d3a090c43a86591bda2c3c0a790e90bae373405d8f06800f0bdc01d814f007e001c32a80850b8e20b4112408580761744a4b86f2807f1744a4b858305ee00fc6f694cd066900fe12d823d292e09742c2822f002a0cd201dc4270b06041400382f70712053c06d80bf0232053c06d8583020a001c17b8389010a00fc03e803b1dc602e42b28c1f04c633d201fd0671f0e414c9db86d90d0a00fa05fcd3500fa419c7c390531dce0a8c9db8a8315be1b6c36c826923961a140da8003049a00fe1719024800f0bdc1c485b1029e187c7068f7121f2160c2fd86130ba204140368107017e036c0a58101022a0c0407781351f9a3f0c7e48fbf1eca0a8c03193b70db6472c36681170a860f8c001800701a6093401f8fb8822f09f403182a30602454c54e8adf0aea001c20583dd0e8a00fc06940ef829e036c05f8105197603bc55d8c371aae3b9c37f8263081608ec82640ef9976053c0a580db017e041408b8ac114fa03bc1bc811f21022ddc837411f8f9e16c40a783df023e419c7c390531f9a04cc069411f8aca150c55c8003049a021208bc0db1dce1bfc29f85431b3e000c9e482c7022e020208ac0db017e041408f811514ce2e1c5e98ee70dfe098c2a18ee3049a000a08fc0db171e2fc453682631dc604660738e56822b036c0828115176a29bc1f086fe822b036c082811514c629d41f0859720fe42042b293c914d6395c04241158dfe0f845d741019692040457a8af115fa292c76d8af882032d2408081351f863f247df8f6514ae09f41f08a4e820f3dc47068a36820b07dc0df410196a62d5c5298017161503fe257801e81f3041c4af40f59bfa37fc3204007826a0574003833a801f003c94b40f191ea04444da40ef9582165c55e40d78ac2159466340d1800a2d2a067c1cd045d00ee550856515b500d601a8005022200ea01ac035132e436c4c640cd969201f475340bda66e0c04304878f0dc61dcc24790ea816701f40f240af8ada16d2054c601295d028e0d79468812f102407f408b8c1e04da005cbaf1982002c039c189003d002e00f8cc900e6002c16b8097015202b2039ccc900e6011406f8203274e278a039c0450016331c18d82d7015e028c97580df0b1a080c059808b274e1dfc3378072816731ec551828d20924cd2051c0450016331c051828a815f0b5c0228cc706ba195c7518097042a071c11a40ad808a189a054c00b198e028e3bc877f0dc619bc04d8073808a30845ff8a7905aa4cd4039858d25d6306a04dc29f23f1025e663886d18422a8c67b821504c6366c678400b9c1a002c0148a088127) (ReplayFast.packedGroup 6 0x342fb85d90baa17d42ad85c116d900560168015049e36e200ac057001a005484b8057004a003400585f70bea3ae45b6882f05de34d42b88ad480af17642ea8557005f003401685f70bea093c6e4807d079e03146df402d801a00b405082ef004a003400580150bee17d45598aab155e02a4552402d801a002c2fb83cf004f01b402b806e804b003400580150bee17642ea85f904f2009401782512586092c971840300bd009613c800d002a0094013802d0e72006c03280a51b5901960068015005a1ce400d84770016019420880a51bd501960528de0805b009c006800b005a4e3402fc07100af015c8d68dc080af102c2078dbe805b37ac6f1840f1b59009e0588dda804b009413c802d00be003400585f70bb217542fa8057004e3b3c2088dc1049e156c04b405f805a3b5c02bc2b70166060a016c00d001600b4207840d004e3b42016ceb9001a002c20583db012a00542fb85d90baa18f42fa85f901da009c6df8e61049e130c04c85030ab639cc0d28543238d009e006949c804b00342fb83cf004a00342fb85f5018a01f4732827f1d290096730827f1d15003605985f5005a3ae402f8015004a019401380e5049e000c0348d3500ae0032032c02d0bea01f44bb402580be17d40168e491d72102400a80251b72009c06a897700ee011433e814b0cd23ffc70c4025804a17642ea824f26c2235a013ce490c7a18d431d8db9004e055c03280f480bf03a475c807d001a017c1f984512575017e074802d0bea3ae403e800d0192102469a80570006093c6dc8335002a17dc31e86350bea18ec01a80f5051e224c0af8ddb1c6638649b78677016a028a02bc5430a823ac422d8ebc801b17642ea818702fa032c959800d011501366358c670b22318a016c4bd003d009e0448e18802b0054013802d05ca0bd40268eb900024acc2ec83fd02f649fa026c0270bb21754049810b002900b617b8015802a0074013801501220bbc17c805f05ce17643c380bd1cb63ae42d8853d092a0b342fb85f50bf2015c0268b69195215d404e8d970e9e3aac304917122b21d8c3cd802d220e386472492f5011d02f601380910bb2092c2e09398809b02f402685f512ee03fc00585f70c7a18d431d85f902220f1c07a83d51d5d02f62fa85f91699024604880bd004d00962ec85d5004902f60f185d90baa03b442193e705f9024600a809105c20e12059c0011d71024600a8090813b17dc2fa809d1951024675585f710ae007c257800b079e0f1c7574015804e17642ea801501820096064800c802b024401385dd0c7a18d431d85f9048a28cc882817d002a0094000949926e204ac010409387fa156a048c027048a4a2c0768091018611c2048c5d90baa210c137408b8baa17742fa82bb057a0d0c42689e11d9502266dc81551c91009e75c80270bee17d407f8b6c805700ac2cb858f1b29021e6c284e31b0d00ae1168d8c804f17dc2fc82ef005602440468001004e399474a8deb04fe53343ed87e30fae165c774402b80560b9c0be844f0306176a015c02b0bea129475c8eb10006150c03e8d3480f712bc005406980fa3ae202fc01d00bd00b62fb85f519522fb40168d9680bf0bbc2fb85f50bf2000401394711cc90136259801e8057093c01584b7001636e475c8411081e3abc85c8eb080570bdc12782b90c7a18d431d85f91b7201341248019005604a407a81451c32054c1c088231d55013617785f505ee3ae415c80451a6a01342528eb10a7e2ff475e404d8bba5062005c04d0016330a020c37306020c7c371870500820e3a026c1370165012e002807a80830dcc37687050f1e438474b808b071a47dc93282b301b2136c08f400b8082002c0598651017a17d468c80e31425002e020800b19ae02f4059862d19be49b41b18a128017012c0208c2100822a8c0028b3d06060ccc0598e0d001636a4663404b80822eec5518cdf0082001459e8c7b0166012c6608039097e331c258895f05aa32ec404876f1841012e05992970dc202e437584b112be20240448c208083012c02080050265012e020804b000a2c1a025c041010e02f40258039198e09dc3c78795000a1bdc3628a4f028e088494783631375012e1bc83050082021c30280b3198201340258cbb000a02e4527895f02b204d42c68339276a398a026c37901ae331a025c04d0165010604380b30096024c0208039198202e44af81610a120de4180860524d604d437686730e561b8c37b904f0f2a137494a87470902398c10382af0b2e0e5a020c04b01260de418080870c0a331c2ca827700d21e3c3c886e30dee1d6436b929505061d1c02f83370672010407981e9046606bc05183970d56143c84d8105075a413a049c0871532278c0498cc70b2a14f460b8363017a02cc0a6926c812702cc2fa8583182e23b44f1404b8166012c663837f010e012c663809301661814706858302b22e64404858d26d6398c0dd878f139e0d8c0e54093873e02ca025c087026229e40b18a8b135602f4059804b0125058e043813114f216c41b7800b01af035c90c404b8b2a16c429e863321622a6c0258dd1151504c62ca85b10a7a02f405985f5026228141b18641029b169475f41318166193c50480b30ca2193c31c8c1718da012e2ca86050095021e0a68131198e021c059800b1b52082417f8303170618540ed415d85aa)))) (q (q (ReplayFast.packedGroup 6 0x1de42338ea704061f5405340158022005407e80ad0ef21b8c2338045000a008c01290b509224c22012c01515ca008e00a802315d2009454240238022005407e8045015a1dfc33780230b760b342da877908ce3a9c57182032085008e008801501fa011429e804900450096012801101fa02b43bc86e323f2082c00a82830dee119c3bb8045066617f4033806900a2008a034c5fd015a1de43ac87770a16164491693fd270e136423c842900cb13440104051848a000c03c8db70e8e03cc08c40258022001400a8a5d169203f4056877f0cde011498f4015802203f405687790eb2119c0229047002a00940028b49019a42d42c885930b1e2dcc1228003162e441c47886c3074e0142012c01101fa01140568779208e034200ac01101fa01140568779208e034400880fd015a1dfc33780ae802300440128065008a4dec00a40658022009403287b5272a082408d826080cb009400a4011951a009400a8259015a1dfc3378045004a0194576801105b216ea008c02504b202b43bc86f70f061b140328a89060601bc3718283021e0114233806924ae082c10387e115da01b43bf866f022e16ec0578025015a1de43718a890506043c3f0804524ae082c103846700d20044369810722d22bb437b85931c6e05e46db406f86da0e3c0d3835280db0b441b540698a1a124429340678a1a0ea49fe4065804a09640229257015a1e0c3628777214e1dfc33787790dee011c543931f1509011e1b787b321fa1d0ca0f8649240e036407993930d5e1b4c36f8e37115e22d2012c06514f6007c0338259008a02b43bb8065000a01a423384650016011c1e390b5004901a654b8a77149a2a4c2fe813e80cb09640228067003e411c03240258dc616c418191f9004a2ad2033c779015a0962032c005008f2d3c2fe8465019e011a00ac015015a1e0c3628005169600ee5288b1b1612275c5a7401580760e040028015018e41d200ec4bd0039005600a8b0280c7073c32b81aa801b00340904061801a28d202fc00d231d004e006801280b300343204057822226da024c6930159008e56f8ae502722ba200ec023003900fe0028b44805f017c017827900ae01243c186c50eee1bac85389370f4e2b644ab91f7022a4c4c9bb82a5007d00be02f80490f061b143bb90a700ae24dc3d38ad9122e255c8fb838d1fd236f40d682d3059e112408f4023804600bc02c405f97de15744ca405981fa25bc07e805780921de43718b6e809343dc425402f809200bc00f800d28b637448f9858b1469012600f8b0d005f008c07e807d014e080c8e689d88047008c07e8b44804300bc63f800500422d0201ac5911691008601080b9006901062b4800a8043008400f8f990069008600f8049177e00d44b5811100ae34649ae808f0dc21b8c03090a70e0a12c40209265027616540104057803e00d402b820912d612ec190800a80af007c68c805900c629a43e8896b00ae00d202cc05900be018e0c4803480bf00d425d8d0f006a285c1b1838900be05041ec405f9a32017c1b98bbe80bf002c68c805f00c62f7c5ee8bcf0ade181c09140639a2a34644b58cff0292344a02fc4b10069016601a8a17003e193c02c89270bce521a02cc035003e25ac0248d190fa229a402bc111008212c455b404980e600d668c802f1a2e007468b8049006a0afc05d4035806a00e4024805700b2098c68b8045005e325c002874316b1016601a80bf187901260028a1700b20d8c6128b411a2e02b43bc80450dee1b8c0248a1680b329fc0178a8f1a2e01143d980ad0f061b1490380d90fa21ddc8538649035a00d42d880310552015c2cc80ee80af015c68b80ad0f061b143bb90a70efe1ab43bc86f70dc6011419985fd006a16c40178c9918862b1c3d99207006219240d682cf05a611240028059169209ec8fc4057801a285c01a80572212463c00f405780ae06f202cc36f27720d542e7830d061605e435791690d2e040405b859f00c6152a02bca1706c6345c05687790dee1b8c0228049805e040c63f40359a2a344c68b807d1a3200bc00e8701015900be50b835d003e2c3407b402d878e15bc46c4027878e002a012c7830d8a1de437b93ed240e1c849dc40219a8a00e46a5401586660072006c027001a18d431d85c7005a00840138015083e4aec0b485f70c7a18d42fa863b1d7200d402480f4804300b401380150bee18f431a85f50c7617e40b480db0992129495d8b6d1dd23cf40128021034a0992016c015005a01fc013800d0c7618d42e3801501ce17dc2ec85d50bea3ae45b68e5f0aa900b6013800d0c7618d42e380150bee18f42fa8eb91c32109c79e802501f203d40a88e48804f007c00a842708a2005407384710bee17d4232800b1d720f3c757807d052d005600a802708ca007a013cdb90bee0f3c0058eaf08223ae2012c5f50a0600940b384ca802b0054006825c804b17d4075868b0a0611d4261844d0bb5005600a8db91d5e016475c80251d62103c210800a804b17dc8b24015802a003474d8db91d7a3ae45c484110cee002c8a8883908363ac200ac00d04b611441638015011a0384065401583de00541e1800d0bee17e4012822f058601540198e9b1b72376c742802704fa019a012c00d0c7a18ec917829a802b00342fb85f504b6154475c841b16d900360598015057a060c0178eb9002a) (ReplayFast.packedGroup 6 0x2011c363034a016404f82908043001c1c0401d81720002008c0270021005e25d8000802b01cc000400d89620002003c01f000212fc00b4001800e01c40068023001a0d7401485b1003e195c0e980010472221c0ea82cd05ca00941b3817b1d7e01843ba8175005216e43b386f7283e00ba006c071006200140248047006a00a42c88015001a142c028802f00a60c0c1b783630df6099c00f801d137e1eec0ba810d02223d7c03d401d86de011428585910376072c382878f240e381432582d90c0e06b4026811d095e1104033857e802b00a4023803500a200bc0348053006644fc0ba8589003a00549308020806b011c0148007005e0dbc181812d009100a603f801f000a014401a802f00520034038803b00be014c10e8048806b00e4006801f08ca009a019c0470d821e5401a401d8b1217b402187af1bbd0056010932f0029001e00280508003000400b87d500e1000600b800105ca01c46e88089070d000602080010c2e005c17b804b000e016c09784af007e0284256400785d60bdc0028007042a014c0248025003a0034285803280b7001400b805100ba005c02d80070c120c0487586e10dd6022c19c405d802e00c2025c0171d46018a000c041000e01740f68fad0002012a02ec017082601c2020c017000a01e417582f7000e0124036850f00a60074019c2db005d00ae089896e802f12c400b8ea30faa3744025921c802f12c425d8f71000a001c093800f9f5a003c7d393891f52002c77c80e700d5003e043805c800f00cc0028065002e075c0378f71011a209c07880410052001c2c190c1124621140158027001d01060198005002e075c037808d01e22074020805786f2015a020c033000a005c0eb806f1ee2209c0328a03008220741328605011a03c40ec86470f2619bc2db82cd0dd208c49c24017800a00cc03e84bf00ae00cc002807d097e0234078865703fe211440e8f71002d02360198005097e1ee4258804a802f209c00b890880fb00cc0384065800a00cc25d84bd00dd015e02b8940806704346028b0d03a613dc1c88033095e12c405894a500fa12740324033821a30140e980e1161a3a8c1c480b122e600cc046804b0faa04940a784bf004a401c0e48f48811b043460281d301c22c348b98019218a02c41ae819f1c5a01f47b8829c8113195c09e8ea30faa061c274804a805b1324188862a803b0074016400b881e002a043c40b001501de1f0800a80cf15bc005402189ae0082021c48b004100fe2418020807718b40104007800a001a01ad3a5010d00b603b8049169600ec01682ad006a010c0448079007e4c5c35987931cc60d9c0a18070808700ec024802d003e2d2c0338089007e0854006804301172cec038408982ba0dbc2e5812c810f30ec03c400d801a34b203fc00d1a7d01f600680d280f700344bb4079801a34d203bc00d14b501c60068a2280df003445c406d801a2782034c00d1115019e00687f680c700343e2405b801a2f2a029c00d156501460068b4c809b00346844049801a34ea023c00d191501160068884807f0034595403b801a2c5201ac00d160100c60068d42805f0034618402d801a2dfa015c5650015009617b82e505ea007c012800d000a0bdc00e82eb005600bc696801f097a002c69f802d009900be006801f05ee27842c692eb005e016c1ae8062805f0bdc00f82e505ea0092015c00d15d62b9c2c88aee804b0034010805b0212120c0dc84c8803b00345bf803516950056269802080274e8401040118056021a006c01f002601f40068029002230b40f28c2e8023004c03e91fb0ef21b8c008800c8027003400a801301be080c00e8b75172d007600e800d0026037c101801523f21afc3c186250c4e2f5c2b9807a803b003400980df040600540148b7517f5004e619800d015a1de4371801181360052006c011002a0034009802f003e004400e401380220094209801e8023009400f8015001a02b43bc801106ba37443ea81d307220d9c16681cb18b2314c14c8c54802300c4008800d1851004600a8013015a1de437187830d8a1ddc85386f7008a0042018c00d190500960068a1a802b07d40028b4f003e009400a800516962d2487b87830d8a1ddc85385fd05ae001414c8e05059a0d9c5d5803a804b00140068b44802b003400f8029007d004e0068d2e8023011c8fc400d84b2004400680ad0efe19bc0228c2d185e4c7c6194011801a00440098025002a0114056877908ce42d41e283c91d4e17f43bb90a70eb2196c0f5830d00623224702834d1f0100c605687830d8a1ddc85380450c924fb49038031115e112406c81ad0552220408b4015943e0d8c0028014804b34f402280ad0ef2119c37190b509220a0c0028b4e8027004c056877908ce011400880491a79004e00680ad0ef21b8c233801100a2009410191f9019a004410b8d6d061e0114056877908ce080c29485071a7221fc09c8d310c32004c0104051815a1de42338045002201267538203004b029c011cb0d003d003600280ad0ef20034101804508ce3a9c5a48045041900360108011014e0d8c2c3800d003d005605687790dee1b8c0228c2d1692321c0818d3c8023005400880fd0046009400f8005015a1de437183911692014c5424025800a008c00880fd015a1de402290471691008e00f801500220bdc07e8045015a)) (q (ReplayFast.packedGroup 4 0x3f32008c0070062005c0088fc88027036c002866b049a093c04282951089004606d906f1f0a1dac01e8185200205440d481c4801f209c05580770a8a05443868026801700140188007024e003400b800e801300140038031024e003400b800f103a015c07840078042001c01f8031002e0034004800b0022003c28180391e7e3f148d28ffc802300c4002801721dd002e00480070a0613dc006800500260372003c03f001a005c0048007006200bc0028503003600942f080110032002c783935100aa0a7200cc5370a66431431f941c8017005c018802b20fa41e40058f408023005c006801b09ee00c4021804100320044015401b802e425a008c0170b4a00442234019801a00c400b883d1f8e41e483d849702b6340c4be86d1130100260048031002e231c00d800d005e00b420184230032039404c8251049e008406d80050a0603ec0118db5006601d401d90231f064f44825827f123100260108031002e036c006800509ee140c79e80e701f6020472b83630032006c39c8009006a09d40424009801a00c47e2906327a241cc027906e800f001c0044001a1f20002021d291000101063fa8000807f3e64000403b800e1fe201cc007104500d600388548067001c5fe4031897e0002017c64f000100a63098000804f001c63e40258c56) (q (ReplayFast.packedGroup 2 0xe00f803f001a005c84b8031000a001c0058009001a005c001800f002202ac7a1906f006e1dac0c291a9200100460028031000e049c4d380830ed60612007c00300160024003800d0062005c0028fc91f8a02ac3b58185134d000e0188005000e002c0788827103a002400680170026000c008800f0a86) (ReplayFast.packedGroup 0 0xa801d000a000c00080290295001600280ff001a11b2002c01d0296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34398 : (runProg 6 (evenMask 217) (s34398,get4 s34398 0) p34398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h79 h84 h92 h93 h102 h104 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s34398 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4322,(R (R Z7446 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z859,(R Z4989 u14 14),Z859,Z859⟩,⟨Z1814,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1814,Z1814⟩,⟨(R u57 Z3021 57),Z6136,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z189,(R (R Z4541 u38 38) u102 102),(R (R Z7753 u28 28) u92 92),Z189⟩,⟨Z1088,(R Z5229 u93 93),Z1088,Z1088⟩,⟨(R u57 Z2099 57),(R (R (R Z5601 u38 38) u48 48) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3359,Z6448,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4743 u14 14) u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5325,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z5719 u38 38) u102 102),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3613,(R Z6746 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4873,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5418 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z5849 u48 48) u117 117) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3863,(R Z6990 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4368 u127 127),(R Z7520 u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5009 u14 14) u38 38) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5531 u93 93) u127 127),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6208,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4634 u45 45) u117 117),Z294,Z294⟩,⟨Z1129,Z5256,Z1129,Z1129⟩,⟨(R u108 Z2221 108),(R Z5635 u48 48),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3428,Z6508,Z3428,Z3428⟩⟩,⟨⟨Z483,(R Z4783 u127 127),Z483,Z483⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5345 u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2560,(R (R (R Z5735 u38 38) u48 48) u102 102),Z2560,Z2560⟩,⟨Z3670,(R Z6791 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R Z702 u110 110),Z4901,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1658 u92 92),(R Z5436 u48 48),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2857,(R Z5867 u127 127),Z2857,Z2857⟩,⟨(R (R Z4006 u38 38) u102 102),(R (R Z7097 u28 28) u92 92),(R (R Z4006 u38 38) u102 102),(R (R Z4006 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4416 u93 93),Z7612,(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R (R Z5052 u14 14) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1992 7),(R (R Z5561 u45 45) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6288 u116 116),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4682,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5284 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2288 108),(R (R Z5657 u38 38) u102 102),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3498,Z6572,Z3498,Z3498⟩⟩,⟨⟨Z529,(R (R (R Z4815 u38 38) u93 93) u102 102),Z529,Z529⟩,⟨(R Z1388 u92 92),(R (R (R Z5365 u38 38) u45 45) u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2620,(R (R (R Z5751 u38 38) u102 102) u127 127),Z2620,Z2620⟩,⟨Z3780,(R (R Z6840 u28 28) u92 92),Z3780,Z3780⟩⟩,⟨⟨(R Z779 u14 14),(R Z4946 u14 14),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1706,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1706,Z1706⟩,⟨(R u104 Z2914 104),Z6002,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R Z4092 u14 14) u45 45),Z7229,(R (R Z4092 u14 14) u45 45),(R (R Z4092 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4490,Z7672,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,Z5209,Z1025,Z1025⟩,⟨(R u104 Z2062 104),(R (R Z5581 u93 93) u117 117),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3320,Z6370,Z3320,Z3320⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4712 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1209 84),Z5304,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2425 u45 45) u48 48),Z5693,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3563,(R Z6668 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z574,(R Z4841 u45 45),Z574,Z574⟩,⟨(R u126 Z1545 126),(R Z5400 u48 48),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2667,(R (R Z5824 u45 45) u117 117),Z2667,Z2667⟩,⟨Z3823,(R (R Z6891 u28 28) u92 92),Z3823,Z3823⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4966 u14 14) u93 93),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1773,(R (R Z5487 u45 45) u127 127),Z1773,Z1773⟩,⟨(R u121 Z2955 121),Z6070,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4249 u127 127),Z7323,(R Z4249 u127 127),(R Z4249 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4340 u45 45),Z7468,(R u1 Z13 1)⟩,⟨Z882,(R (R Z4995 u14 14) u48 48),Z882,Z882⟩,⟨Z1818,(R Z5515 u93 93),Z1818,Z1818⟩,⟨(R u57 Z3031 57),(R Z6162 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4547 u38 38) u102 102),Z7769,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R (R Z5234 u93 93) u127 127),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R (R Z5605 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z6460,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4747 u14 14) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),(R (R (R Z5329 u38 38) u93 93) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2509 57),(R (R Z5723 u38 38) u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z6755,Z3619,Z3619⟩⟩,⟨⟨Z679,(R Z4883 u48 48),Z679,Z679⟩,⟨Z1606,(R (R Z5423 u45 45) u93 93),Z1606,Z1606⟩,⟨(R u126 Z2816 126),Z5855,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,(R (R Z7000 u28 28) u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4386 u93 93),(R Z7564 u116 116),(R u65 Z30 65)⟩,⟨Z908,(R Z5026 u14 14),Z908,Z908⟩,⟨Z1871,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1871,Z1871⟩,⟨(R u108 Z3103 108),Z6236,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4646 u45 45) u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),(R (R (R Z5261 u38 38) u48 48) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2230,Z5641,Z2230,Z2230⟩,⟨Z3443,Z6532,Z3443,Z3443⟩⟩,⟨⟨(R Z490 u106 106),Z4796,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1336 u92 92),Z5349,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R (R Z5739 u38 38) u102 102) u117 117),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3715,Z6806,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z710 7),(R Z4922 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1668 1),Z5440,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2874 u117 117),(R (R Z5871 u117 117) u127 127),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4026,(R (R Z7130 u28 28) u92 92),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4426 u38 38) u102 102),(R Z7641 u116 116),(R u65 Z63 65)⟩,⟨Z969,(R (R Z5056 u14 14) u127 127),Z969,Z969⟩,⟨(R u7 Z1997 7),(R (R (R Z5565 u45 45) u93 93) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6310 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4688,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5289 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5661 u38 38) u102 102),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3505,(R Z6596 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z543,(R Z4823 u93 93),Z543,Z543⟩,⟨(R Z1392 u92 92),(R (R (R Z5369 u38 38) u102 102) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2635,(R (R Z5792 u45 45) u117 117),Z2635,Z2635⟩,⟨Z3786,(R (R Z6847 u28 28) u92 92),Z3786,Z3786⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z4950 u14 14),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u42 Z1732 42),(R (R Z5461 u38 38) u102 102),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u57 Z2939 57),(R Z6022 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4204,(R (R Z7250 u28 28) u92 92),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4508,(R (R Z7696 u28 28) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R Z5214 u45 45),Z1041,Z1041⟩,⟨(R u104 Z2075 104),(R (R Z5585 u93 93) u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3325,Z6404,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z368 71),Z4724,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,(R (R Z5309 u117 117) u127 127),Z1217,Z1217⟩,⟨Z2432,(R Z5697 u127 127),Z2432,Z2432⟩,⟨Z3570,(R Z6710 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4850 u38 38) u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1554,Z5406,Z1554,Z1554⟩,⟨Z2672,(R (R Z5831 u45 45) u127 127),Z2672,Z2672⟩,⟨Z3828,Z6939,Z3828,Z3828⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R Z5495 u117 117),Z1789,Z1789⟩,⟨(R u121 Z2959 121),Z6092,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4271 u38 38) u102 102),(R (R Z7361 u28 28) u92 92),(R (R Z4271 u38 38) u102 102),(R (R Z4271 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R Z7486 u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R Z5000 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1834,(R Z5519 u93 93),Z1834,Z1834⟩,⟨(R u121 Z3046 121),Z6176,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4601,(R Z7785 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z5241,Z1118,Z1118⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5621 u117 117),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3388,Z6472,Z3388,Z3388⟩⟩,⟨⟨(R u42 Z456 42),Z4769,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 Z1270 121),(R Z5335 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2524 57),(R (R (R Z5727 u38 38) u45 45) u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3645,Z6763,Z3645,Z3645⟩⟩,⟨⟨Z684,Z4891,Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5427 u93 93) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2827,(R (R Z5859 u117 117) u127 127),Z2827,Z2827⟩,⟨Z3883,Z7046,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4397 u93 93),(R (R Z7578 u28 28) u92 92),(R u65 Z34 65)⟩,⟨Z917,(R (R (R Z5035 u14 14) u45 45) u127 127),Z917,Z917⟩,⟨Z1908,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1908,Z1908⟩,⟨(R u126 Z3197 126),Z6252,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4652 u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5265 u38 38) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2274 108),(R Z5646 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3449,(R (R Z6542 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨Z496,Z4800,Z496,Z496⟩,⟨(R Z1340 u92 92),(R Z5355 u45 45),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2596,(R (R (R Z5743 u38 38) u102 102) u117 117),Z2596,Z2596⟩,⟨Z3753,Z6812,Z3753,Z3753⟩⟩,⟨⟨(R u7 Z719 7),(R Z4932 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5448,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2878,Z5964,Z2878,Z2878⟩,⟨(R Z4046 u127 127),(R Z7172 u116 116),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4452,(R (R Z7649 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R (R Z5197 u38 38) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5572 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3303 126),Z6328,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4698,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1191,(R Z5295 u48 48),Z1191,Z1191⟩,⟨(R Z2342 u110 110),(R Z5681 u45 45),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3522,(R Z6622 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z547,Z4829,Z547,Z547⟩,⟨(R (R Z1469 u30 30) u61 61),Z5384,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2658,Z5802,Z2658,Z2658⟩,⟨Z3795,(R Z6854 u116 116),Z3795,Z3795⟩⟩,⟨⟨Z798,(R (R (R Z4955 u14 14) u38 38) u102 102),Z798,Z798⟩,⟨(R (R Z1760 u102 102) u106 106),Z5476,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u57 Z2947 57),Z6040,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4221 u45 45),(R Z7263 u116 116),(R Z4221 u45 45),(R Z4221 u45 45)⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4524 u38 38) u45 45) u102 102),(R (R Z7735 u28 28) u92 92),Z163⟩,⟨(R Z1072 u117 117),Z5219,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5590 u45 45),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3337,Z6416,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),(R Z4734 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,(R Z5313 u93 93),Z1223,Z1223⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5701 u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3578,Z6724,Z3578,Z3578⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4854 u38 38) u102 102),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1559,Z5410,Z1559,Z1559⟩,⟨Z2680,(R Z5838 u48 48),Z2680,Z2680⟩,⟨Z3833,Z6950,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4975 u14 14) u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,(R Z5499 u117 117),Z1796,Z1796⟩,⟨(R u121 Z2963 121),Z6104,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4291,Z7387,Z4291,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4358,Z7503,(R u65 Z22 65)⟩,⟨Z897,(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),Z897,Z897⟩,⟨Z1848,(R Z5526 u93 93),Z1848,Z1848⟩,⟨(R u121 Z3059 121),(R (R Z6194 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4624 u45 45) u48 48),(R Z7840 u116 116),(R (R Z269 u14 14) u38 38)⟩,⟨Z1125,(R (R Z5247 u38 38) u102 102),Z1125,Z1125⟩,⟨(R Z2212 u44 44),(R (R Z5628 u45 45) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3422,Z6492,Z3422,Z3422⟩⟩,⟨⟨Z472,Z4779,Z472,Z472⟩,⟨(R Z1282 u93 93),Z5340,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2542 121),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,Z6780,Z3656,Z3656⟩⟩,⟨⟨Z692,(R Z4897 u127 127),Z692,Z692⟩,⟨(R Z1654 u92 92),Z5431,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2839,(R Z5863 u117 117),Z2839,Z2839⟩,⟨(R Z3976 u14 14),(R (R Z7072 u28 28) u92 92),(R Z3976 u14 14),(R Z3976 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4408 u93 93) u117 117),(R (R Z7591 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z5044 u14 14),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5556 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 Z3203 126),Z6264,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4668 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5279,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2278 108),(R Z5652 u127 127),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3472,(R (R (R Z6562 u28 28) u92 92) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z514,Z4810,Z514,Z514⟩,⟨(R Z1364 u28 28),Z5360,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2611,(R (R (R Z5747 u38 38) u102 102) u117 117),Z2611,Z2611⟩,⟨Z3763,Z6822,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z725 7),(R Z4939 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5452,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R Z5990 u28 28) u92 92),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R Z4060 u14 14),(R (R Z7205 u28 28) u92 92),(R Z4060 u14 14),(R Z4060 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4468 u127 127),Z7654,(R u65 Z71 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5205,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u71 Z2021 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3315 u127 127),Z6356,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4706 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1202,Z5300,Z1202,Z1202⟩,⟨Z2401,(R Z5687 u48 48),Z2401,Z2401⟩,⟨Z3546,(R Z6648 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4834 u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u126 Z1539 126),(R Z5391 u45 45),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2662 u116 116),(R Z5810 u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3803,Z6868,Z3803,Z3803⟩⟩,⟨⟨Z804,(R Z4960 u14 14),Z804,Z804⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5481 u45 45) u48 48),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u121 Z2951 121),Z6060,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4239 u117 117),(R Z7281 u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4531 u38 38) u102 102),(R (R Z7741 u28 28) u92 92),(R u84 Z181 84)⟩,⟨Z1076,(R Z5223 u93 93),Z1076,Z1076⟩,⟨Z2083,Z5595,Z2083,Z2083⟩,⟨Z3352,Z6428,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R Z4738 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),Z5318,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2486 108),Z5705,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3593,(R (R Z6738 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z4858 u38 38) u102 102) u127 127),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1566,(R (R Z5414 u117 117) u127 127),Z1566,Z1566⟩,⟨(R Z2690 u20 20),(R (R Z5843 u48 48) u117 117),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3859,Z6973,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z851 65),(R Z4985 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,(R (R Z5505 u117 117) u127 127),Z1803,Z1803⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6124,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4312 u127 127),Z7416,(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4326 u38 38) u102 102),(R (R Z7450 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4990 u14 14) u127 127),Z864,Z864⟩,⟨Z1815,(R Z5512 u93 93),Z1815,Z1815⟩,⟨(R u57 Z3022 57),Z6144,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z194,(R (R Z4544 u38 38) u102 102),(R (R (R Z7757 u28 28) u92 92) u116 116),Z194⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5230 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),(R (R Z5602 u38 38) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3372,Z6452,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4744 u14 14) u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5326 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z5720 u38 38) u102 102),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3614,Z6747,Z3614,Z3614⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4875 u127 127),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5419 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5851 u48 48) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3864,(R (R Z6992 u28 28) u92 92),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4372 u93 93),(R (R Z7522 u28 28) u92 92),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5010 u14 14) u38 38) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1857 104),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6212,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4636 u45 45) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5257 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2222 108),Z5638,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3430,Z6512,Z3430,Z3430⟩⟩,⟨⟨Z487,(R (R Z4788 u38 38) u102 102),Z487,Z487⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5346,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2564,(R (R (R Z5736 u38 38) u48 48) u102 102),Z2564,Z2564⟩,⟨Z3708,Z6792,Z3708,Z3708⟩⟩,⟨⟨(R Z703 u110 110),(R Z4902 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1659,Z5437,Z1659,Z1659⟩,⟨Z2858,(R Z5868 u127 127),Z2858,Z2858⟩,⟨(R (R Z4007 u38 38) u102 102),(R (R Z7108 u28 28) u92 92),(R (R Z4007 u38 38) u102 102),(R (R Z4007 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4418 u93 93) u127 127),Z7622,(R u1 Z44 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5053 u14 14) u117 117) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1993 7),(R (R (R Z5562 u45 45) u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3231,Z6292,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z326 71),Z4683,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R Z5285 u45 45) u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R (R Z5658 u38 38) u102 102),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3500,Z6576,Z3500,Z3500⟩⟩,⟨⟨Z535,(R Z4817 u93 93),Z535,Z535⟩,⟨(R Z1389 u92 92),(R (R (R Z5366 u38 38) u48 48) u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2623,(R (R (R Z5752 u38 38) u102 102) u127 127),Z2623,Z2623⟩,⟨Z3782,(R (R Z6841 u28 28) u92 92),Z3782,Z3782⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4947 u14 14),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1712,(R (R Z5458 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u104 Z2920 104),Z6004,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4114 u14 14),(R (R Z7238 u28 28) u92 92),(R Z4114 u14 14),(R Z4114 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4494,(R (R Z7688 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5210,Z1032,Z1032⟩,⟨(R u104 Z2064 104),(R (R Z5582 u93 93) u117 117),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3321,Z6392,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z365 71),(R Z4716 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,(R Z5306 u127 127),Z1212,Z1212⟩,⟨(R Z2427 u45 45),(R Z5694 u117 117),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3564,Z6672,Z3564,Z3564⟩⟩,⟨⟨(R u108 Z576 108),Z4843,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u126 Z1546 126),(R (R Z5402 u48 48) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2668,(R (R Z5827 u45 45) u127 127),Z2668,Z2668⟩,⟨Z3824,Z6902,Z3824,Z3824⟩⟩,⟨⟨(R Z809 u79 79),(R (R Z4967 u14 14) u93 93),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1782,(R Z5488 u48 48),Z1782,Z1782⟩,⟨(R u121 Z2956 121),Z6074,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4252 u127 127),Z7342,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4345,Z7471,(R u1 Z15 1)⟩,⟨Z884,(R Z4996 u14 14),Z884,Z884⟩,⟨Z1821,(R Z5516 u93 93),Z1821,Z1821⟩,⟨(R u57 Z3032 57),(R Z6164 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4548 u38 38) u102 102),(R Z7774 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5235,Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R (R Z5606 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z6462,Z3384,Z3384⟩⟩,⟨⟨Z436,(R Z4748 u14 14),Z436,Z436⟩,⟨(R u57 Z1253 57),(R Z5331 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2512 57),(R (R (R Z5724 u38 38) u102 102) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z6757,Z3620,Z3620⟩⟩,⟨⟨Z680,(R Z4886 u48 48),Z680,Z680⟩,⟨Z1614,(R (R Z5424 u48 48) u93 93),Z1614,Z1614⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5856 u127 127),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3880,(R Z7020 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4390 u45 45) u93 93),(R (R Z7568 u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z909,(R (R (R Z5029 u14 14) u45 45) u48 48),Z909,Z909⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z5537 u38 38) u93 93) u102 102),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6240,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4648 u45 45) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5262 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2233,(R Z5642 u127 127),Z2233,Z2233⟩,⟨Z3445,(R (R Z6534 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R Z491 u106 106),Z4797,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1337 u92 92),Z5350,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5740 u38 38) u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3716,(R (R Z6808 u28 28) u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z713 7),(R Z4925 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5441,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5872 u127 127),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4030,(R (R Z7134 u28 28) u92 92),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4440 u45 45),(R (R Z7643 u28 28) u92 92),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),Z5193,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5566 u48 48) u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6312 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4692 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1177,(R (R Z5291 u45 45) u127 127),Z1177,Z1177⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R (R Z5662 u38 38) u102 102) u127 127),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3517,Z6598,Z3517,Z3517⟩⟩,⟨⟨(R Z544 u79 79),(R Z4824 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1393,(R (R Z5370 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2637,(R Z5793 u45 45),Z2637,Z2637⟩,⟨Z3787,Z6848,Z3787,Z3787⟩⟩,⟨⟨Z795,(R (R Z4951 u14 14) u127 127),Z795,Z795⟩,⟨Z1741,(R (R Z5462 u38 38) u102 102),Z1741,Z1741⟩,⟨(R u57 Z2941 57),(R Z6024 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4210 u38 38) u102 102),(R (R Z7254 u28 28) u92 92),(R (R Z4210 u38 38) u102 102),(R (R Z4210 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4510 u127 127),(R Z7716 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z5216,Z1044,Z1044⟩,⟨(R u104 Z2076 104),(R (R Z5586 u93 93) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3326,Z6408,Z3326,Z3326⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4728 u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1219 84),Z5310,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2438,(R Z5698 u117 117),Z2438,Z2438⟩,⟨Z3572,(R Z6712 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z583,(R (R (R Z4851 u38 38) u45 45) u102 102),Z583,Z583⟩,⟨Z1555,(R Z5407 u127 127),Z1555,Z1555⟩,⟨Z2674,(R (R Z5832 u45 45) u117 117),Z2674,Z2674⟩,⟨Z3829,Z6940,Z3829,Z3829⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4972 u14 14) u48 48) u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1791,Z5496,Z1791,Z1791⟩,⟨(R u121 Z2960 121),(R Z6094 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4272 u38 38) u102 102),Z7363,(R (R Z4272 u38 38) u102 102),(R (R Z4272 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4352,(R Z7488 u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),(R (R Z5001 u14 14) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5520 u93 93) u127 127),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u121 Z3047 121),Z6184,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4603,(R Z7796 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R Z5243 u117 117),Z1121,Z1121⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),Z5622,(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,⟨Z3390,Z6484,Z3390,Z3390⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4773 u38 38) u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5337 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2525 57),(R (R (R (R Z5728 u38 38) u45 45) u102 102) u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3647,Z6766,Z3647,Z3647⟩⟩,⟨⟨Z686,Z4892,Z686,Z686⟩,⟨Z1640,(R Z5428 u93 93),Z1640,Z1640⟩,⟨Z2828,Z5860,Z2828,Z2828⟩,⟨Z3884,(R Z7051 u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z35,(R Z4399 u93 93),(R (R Z7588 u28 28) u92 92),Z35⟩,⟨Z935,(R (R Z5037 u14 14) u48 48),Z935,Z935⟩,⟨(R Z1919 u102 102),(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z3199 126),(R (R Z6254 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4656 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R Z5266 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2275 108),(R Z5647 u117 117),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3469,(R (R Z6544 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z499,(R (R Z4802 u38 38) u102 102),Z499,Z499⟩,⟨Z1341,(R Z5356 u48 48),Z1341,Z1341⟩,⟨(R Z2607 u116 116),(R (R Z5744 u38 38) u102 102),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3754,Z6817,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z720 7),(R Z4934 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5449,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2885,Z5980,Z2885,Z2885⟩,⟨(R Z4057 u14 14),(R (R Z7192 u28 28) u92 92),(R Z4057 u14 14),(R Z4057 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4456 u117 117),(R (R (R Z7650 u28 28) u92 92) u116 116),(R u65 Z68 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5199,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2016 71),(R (R Z5573 u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3304 126),Z6340,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4700,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R (R Z5297 u48 48) u127 127),Z1196,Z1196⟩,⟨(R Z2344 u110 110),(R Z5682 u45 45),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3524,Z6632,Z3524,Z3524⟩⟩,⟨⟨Z548,(R Z4830 u45 45),Z548,Z548⟩,⟨(R (R Z1470 u30 30) u61 61),Z5385,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2659,Z5804,Z2659,Z2659⟩,⟨Z3799,Z6855,Z3799,Z3799⟩⟩,⟨⟨Z800,(R Z4957 u14 14),Z800,Z800⟩,⟨(R Z1761 u102 102),(R Z5477 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6044,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4224 u45 45),Z7272,(R Z4224 u45 45),(R Z4224 u45 45)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4526 u38 38) u48 48) u102 102),(R (R Z7738 u28 28) u92 92),(R Z164 u20 20)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5220,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5591 u48 48),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3339,Z6418,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R Z4735 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,Z5314,Z1224,Z1224⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5702 u117 117),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3579,Z6725,Z3579,Z3579⟩⟩,⟨⟨(R Z593 u92 92),(R (R (R Z4855 u38 38) u102 102) u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1560,(R Z5411 u127 127),Z1560,Z1560⟩,⟨Z2683,(R (R Z5839 u48 48) u117 117),Z2683,Z2683⟩,⟨Z3835,(R Z6957 u116 116),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4976 u14 14) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z5500,Z1797,Z1797⟩,⟨(R u121 Z2964 121),Z6108,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4296,(R (R Z7401 u28 28) u92 92),Z4296,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4362,(R Z7510 u116 116),(R u65 Z23 65)⟩,⟨Z899,(R (R (R Z5006 u14 14) u38 38) u102 102),Z899,Z899⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5527 u93 93),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u121 Z3060 121),(R (R Z6196 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4630 u45 45),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1126,(R Z5251 u48 48),Z1126,Z1126⟩,⟨(R Z2213 u44 44),(R Z5629 u45 45),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3424,(R (R Z6494 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z477,(R Z4780 u117 117),Z477,Z477⟩,⟨Z1288,(R (R Z5341 u38 38) u102 102),Z1288,Z1288⟩,⟨(R u121 Z2547 121),(R (R (R Z5732 u38 38) u48 48) u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,(R (R Z6783 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨Z695,(R Z4898 u117 117),Z695,Z695⟩,⟨(R Z1655 u92 92),(R (R Z5432 u38 38) u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2840,(R Z5864 u117 117),Z2840,Z2840⟩,⟨Z3986,Z7075,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4409 u93 93),(R (R Z7594 u28 28) u92 92),(R u1 Z39 1)⟩,⟨Z943,(R (R Z5046 u14 14) u127 127),Z943,Z943⟩,⟨(R Z1923 u117 117),(R (R Z5558 u93 93) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3204 126),Z6268,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4672 u48 48) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5280,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2285 108),(R (R Z5654 u38 38) u102 102),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3488,(R (R (R Z6564 u28 28) u92 92) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z515,(R Z4812 u127 127),Z515,Z515⟩,⟨(R Z1365 u28 28),Z5361,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2612 u116 116),(R (R (R Z5748 u38 38) u102 102) u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3775,Z6828,Z3775,Z3775⟩⟩,⟨⟨Z758,(R Z4940 u14 14),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5453 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z5992 u28 28) u92 92),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R (R Z4068 u14 14) u93 93),(R Z7213 u116 116),(R (R Z4068 u14 14) u93 93),(R (R Z4068 u14 14) u93 93)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4470 u38 38) u102 102),(R Z7658 u116 116),Z87⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5206,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u71 Z2022 71),(R (R Z5577 u93 93) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3317,(R (R Z6362 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),(R Z4707 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),Z5301,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2418,(R Z5688 u48 48),Z2418,Z2418⟩,⟨Z3547,Z6650,Z3547,Z3547⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4835,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u126 Z1541 126),(R (R Z5396 u45 45) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2663 u116 116),(R Z5815 u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3805,Z6871,Z3805,Z3805⟩⟩,⟨⟨(R Z805 u79 79),(R Z4961 u14 14),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1765,(R Z5483 u45 45),Z1765,Z1765⟩,⟨(R u121 Z2952 121),(R (R Z6062 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4240 u117 117),(R Z7290 u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4532 u38 38) u102 102),(R (R Z7745 u28 28) u92 92),(R u84 Z183 84)⟩,⟨Z1077,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1077,Z1077⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5597 u127 127),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3353,Z6440,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R Z4739 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,Z5321,Z1228,Z1228⟩,⟨(R u108 Z2487 108),(R Z5706 u127 127),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3594,Z6741,Z3594,Z3594⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z4868 u45 45),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1574,Z5415,Z1574,Z1574⟩,⟨(R Z2692 u20 20),(R Z5844 u48 48),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3860,(R Z6980 u116 116),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z853 65),(R Z4986 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,(R Z5507 u127 127),Z1805,Z1805⟩,⟨Z3018,Z6128,Z3018,Z3018⟩,⟨(R Z4314 u93 93),(R (R Z7424 u28 28) u92 92),(R Z4314 u93 93),(R Z4314 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4327 u38 38) u102 102),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u1 Z7 1)⟩,⟨Z871,(R (R (R Z4991 u14 14) u38 38) u102 102),Z871,Z871⟩,⟨Z1816,(R (R Z5513 u45 45) u93 93),Z1816,Z1816⟩,⟨(R u57 Z3029 57),Z6148,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4545 u38 38) u102 102),(R (R (R Z7766 u28 28) u92 92) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R Z5231 u93 93) u117 117),Z1103,Z1103⟩,⟨(R u121 Z2123 121),(R (R Z5603 u38 38) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,(R (R Z6454 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R Z4745 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5327 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2499 108),(R (R (R Z5721 u38 38) u102 102) u117 117),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3615,Z6751,Z3615,Z3615⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4876 u45 45) u48 48),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z5420 u38 38) u93 93) u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u126 Z2809 126),(R Z5853 u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3866,(R (R Z6994 u28 28) u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4379 u38 38) u93 93) u102 102),(R (R (R Z7529 u28 28) u92 92) u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),(R (R (R (R Z5011 u14 14) u38 38) u102 102) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1859 108),(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6224,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4640 u45 45),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5259 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2224 108),(R Z5639 u117 117),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3437,Z6524,Z3437,Z3437⟩⟩,⟨⟨(R Z488 u106 106),Z4793,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1322,Z5347,Z1322,Z1322⟩,⟨Z2576,(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),Z2576,Z2576⟩,⟨Z3712,(R (R Z6796 u28 28) u92 92),Z3712,Z3712⟩⟩,⟨⟨(R Z704 u110 110),(R Z4903 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1663 1),Z5438,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5869 u117 117),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4014,(R (R Z7128 u28 28) u92 92),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4420 u93 93) u127 127),(R (R Z7633 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R Z5054 u14 14),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1995 7),(R (R Z5563 u45 45) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6304,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4684,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5287 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R (R Z5659 u38 38) u102 102) u117 117),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3501,Z6580,Z3501,Z3501⟩⟩,⟨⟨(R Z540 u79 79),(R Z4820 u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1390 u92 92),(R (R Z5367 u38 38) u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2632,(R Z5790 u45 45),Z2632,Z2632⟩,⟨Z3783,(R (R Z6845 u28 28) u92 92),Z3783,Z3783⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z4948 u14 14) u117 117),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u42 Z1720 42),(R (R Z5459 u38 38) u102 102),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u104 Z2924 104),Z6008,(R u104 Z2924 104),(R u104 Z2924 104)⟩,⟨(R Z4116 u14 14),(R (R Z7248 u28 28) u92 92),(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4502,(R (R Z7690 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,(R (R Z5211 u38 38) u102 102),Z1034,Z1034⟩,⟨(R u104 Z2073 104),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3322,(R Z6394 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4720 u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),(R Z5307 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2428,Z5695,Z2428,Z2428⟩,⟨Z3566,(R Z6704 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z577,Z4846,Z577,Z577⟩,⟨(R Z1547 u93 93),Z5403,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2669,(R (R Z5828 u45 45) u117 117),Z2669,Z2669⟩,⟨Z3826,(R (R Z6907 u28 28) u92 92),Z3826,Z3826⟩⟩,⟨⟨Z811,(R (R (R (R Z4968 u14 14) u38 38) u93 93) u102 102),Z811,Z811⟩,⟨Z1787,(R Z5491 u48 48),Z1787,Z1787⟩,⟨(R u121 Z2957 121),Z6076,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4266,(R (R Z7353 u28 28) u92 92),Z4266,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4346,(R Z7472 u116 116),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z4997 u14 14),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,(R (R Z5517 u93 93) u117 117),Z1822,Z1822⟩,⟨(R u57 Z3033 57),Z6168,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4550 u38 38) u102 102) u127 127),(R Z7780 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R (R Z5236 u38 38) u102 102),Z1115,Z1115⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R (R Z5607 u38 38) u102 102) u127 127),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3385,Z6464,Z3385,Z3385⟩⟩,⟨⟨Z440,(R Z4749 u14 14),Z440,Z440⟩,⟨(R u57 Z1254 57),(R (R Z5333 u48 48) u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2515 57),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3642,Z6758,Z3642,Z3642⟩⟩,⟨⟨Z681,Z4889,Z681,Z681⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5425 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R Z5857 u117 117),Z2825,Z2825⟩,⟨Z3881,Z7040,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4392 u45 45) u93 93),Z7571,(R u65 Z32 65)⟩,⟨Z910,(R (R (R Z5032 u14 14) u45 45) u117 117),Z910,Z910⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6244,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4649 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R Z5263 u38 38) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2241,(R Z5643 u117 117),Z2241,Z2241⟩,⟨Z3446,(R (R Z6536 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R Z492 u106 106),(R Z4798 u127 127),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R Z1338 u92 92),(R Z5351 u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5741 u38 38) u102 102),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3718,Z6809,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1677 1),(R Z5442 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2876 u127 127),Z5954,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4038,(R (R (R Z7135 u28 28) u92 92) u116 116),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4444 u48 48),(R (R Z7644 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),Z5195,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5569 u48 48) u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3301 126),Z6316,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z334,(R Z4696 u117 117),Z334,Z334⟩,⟨Z1182,(R Z5292 u48 48),Z1182,Z1182⟩,⟨Z2334,Z5674,Z2334,Z2334⟩,⟨Z3519,Z6600,Z3519,Z3519⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4825 u93 93) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1458,(R (R Z5371 u38 38) u102 102),Z1458,Z1458⟩,⟨Z2655,(R (R Z5795 u45 45) u127 127),Z2655,Z2655⟩,⟨Z3789,Z6849,Z3789,Z3789⟩⟩,⟨⟨Z796,(R (R Z4952 u14 14) u93 93),Z796,Z796⟩,⟨Z1754,(R (R (R Z5463 u38 38) u102 102) u127 127),Z1754,Z1754⟩,⟨(R u57 Z2945 57),Z6028,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4212 u38 38) u102 102),(R (R (R Z7255 u28 28) u92 92) u116 116),(R (R Z4212 u38 38) u102 102),(R (R Z4212 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨Z141,(R Z4512 u127 127),(R (R Z7733 u28 28) u92 92),Z141⟩,⟨Z1046,Z5217,Z1046,Z1046⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5587 u38 38) u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z3333,(R (R Z6410 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4730 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1220 84),(R Z5311 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2449 u79 79),Z5699,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3574,Z6716,Z3574,Z3574⟩⟩,⟨⟨(R u108 Z585 108),(R (R (R Z4852 u38 38) u48 48) u102 102),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1556,(R Z5408 u117 117),Z1556,Z1556⟩,⟨Z2677,(R (R (R Z5834 u45 45) u117 117) u127 127),Z2677,Z2677⟩,⟨Z3830,Z6943,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4973 u14 14) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1793,Z5497,Z1793,Z1793⟩,⟨(R u121 Z2961 121),(R Z6096 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4284 u45 45),Z7369,(R Z4284 u45 45),(R Z4284 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4356 u117 117),(R (R Z7491 u28 28) u92 92),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),(R (R (R Z5003 u14 14) u38 38) u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1845 104),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z3048 121),Z6188,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z247,Z4614,(R Z7821 u116 116),Z247⟩,⟨Z1123,Z5244,Z1123,Z1123⟩,⟨Z2189,(R Z5624 u127 127),Z2189,Z2189⟩,⟨Z3412,(R Z6486 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z467,Z4775,Z467,Z467⟩,⟨(R u121 Z1276 121),(R Z5338 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2535 121),(R (R (R Z5729 u38 38) u45 45) u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z6770,Z3649,Z3649⟩⟩,⟨⟨Z689,(R Z4893 u127 127),Z689,Z689⟩,⟨Z1642,(R Z5429 u93 93),Z1642,Z1642⟩,⟨Z2830,(R Z5861 u127 127),Z2830,Z2830⟩,⟨Z3886,(R (R Z7058 u28 28) u92 92),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4400 u93 93),(R (R Z7589 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R (R Z5039 u14 14) u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5553 u93 93),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 Z3200 126),(R (R Z6256 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4660 u48 48) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2276 108),(R (R Z5649 u117 117) u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3470,(R (R Z6548 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨Z503,Z4804,Z503,Z503⟩,⟨Z1358,Z5357,Z1358,Z1358⟩,⟨(R Z2608 u116 116),(R (R Z5745 u38 38) u102 102),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3756,(R (R Z6819 u28 28) u92 92),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z722 7),(R Z4937 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5450 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z5984,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨(R Z4058 u14 14),Z7195,(R Z4058 u14 14),(R Z4058 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4460,(R (R Z7651 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5202,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u71 Z2018 71),(R Z5574 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3305 126),Z6348,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4702,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,Z5298,Z1197,Z1197⟩,⟨(R Z2345 u110 110),(R Z5684 u45 45),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3527,Z6644,Z3527,Z3527⟩⟩,⟨⟨Z551,(R Z4831 u48 48),Z551,Z551⟩,⟨(R (R Z1471 u30 30) u61 61),Z5387,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2660 u116 116),(R Z5806 u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3800,Z6863,Z3800,Z3800⟩⟩,⟨⟨Z801,(R (R Z4958 u14 14) u45 45),Z801,Z801⟩,⟨(R Z1762 u106 106),Z5478,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2949 121),Z6052,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4228 u48 48),Z7275,(R Z4228 u48 48),(R Z4228 u48 48)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4528 u38 38) u48 48) u102 102),(R (R (R Z7739 u28 28) u92 92) u116 116),(R Z165 u20 20)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5221 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 Z2081 104),Z5592,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3341,Z6422,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R Z4736 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),Z5315,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5703 u117 117),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3589,Z6731,Z3589,Z3589⟩⟩,⟨⟨Z599,(R (R Z4856 u38 38) u102 102),Z599,Z599⟩,⟨Z1562,(R Z5412 u117 117),Z1562,Z1562⟩,⟨(R Z2688 u20 20),(R Z5840 u48 48),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3854,(R (R Z6961 u28 28) u92 92),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4980 u14 14) u38 38) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,(R Z5502 u127 127),Z1799,Z1799⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6112,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4304,Z7404,Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4364,(R (R Z7512 u28 28) u92 92),(R u65 Z24 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5007 u14 14) u38 38) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1851 104),(R Z5529 u93 93),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z3069 u127 127),Z6200,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z287,(R Z4632 u45 45),Z287,Z287⟩,⟨Z1127,Z5253,Z1127,Z1127⟩,⟨(R u108 Z2219 108),(R (R Z5631 u45 45) u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3425,(R (R Z6496 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨Z478,Z4781,Z478,Z478⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5343,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2548 121),(R (R (R Z5733 u38 38) u48 48) u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z6786,Z3663,Z3663⟩⟩,⟨⟨(R Z700 u110 110),(R Z4899 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1656,Z5434,Z1656,Z1656⟩,⟨Z2842,(R (R Z5865 u117 117) u127 127),Z2842,Z2842⟩,⟨Z3990,(R Z7080 u116 116),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4412 u93 93),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R Z5048 u14 14),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1977,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1977,Z1977⟩,⟨(R u126 Z3206 126),Z6272,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4674,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5281 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2286 108),(R (R (R Z5655 u38 38) u45 45) u102 102),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3491,(R (R Z6566 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z519,(R Z4813 u93 93),Z519,Z519⟩,⟨Z1379,(R Z5362 u127 127),Z1379,Z1379⟩,⟨Z2613,(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),Z2613,Z2613⟩,⟨Z3776,Z6830,Z3776,Z3776⟩⟩,⟨⟨Z764,(R (R (R Z4941 u14 14) u38 38) u102 102),Z764,Z764⟩,⟨(R u65 Z1703 65),(R (R Z5455 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2907 104),Z5996,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R Z4074 u14 14),(R (R Z7217 u28 28) u92 92),(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4478,Z7659,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5207 u127 127),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u71 Z2023 71),(R Z5578 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R (R Z6364 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),(R Z4708 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),(R Z5302 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2420,(R Z5690 u48 48),Z2420,Z2420⟩,⟨Z3548,Z6652,Z3548,Z3548⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4837 u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u126 Z1542 126),(R Z5397 u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2664 u116 116),(R (R (R Z5819 u45 45) u48 48) u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3806,(R Z6872 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R Z806 u79 79),(R (R Z4962 u14 14) u117 117),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1770,(R (R Z5484 u45 45) u117 117),Z1770,Z1770⟩,⟨(R u121 Z2953 121),(R (R Z6064 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4244,(R (R Z7310 u28 28) u92 92),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4535 u38 38) u102 102),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u84 Z184 84)⟩,⟨Z1079,(R Z5226 u93 93),Z1079,Z1079⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z5599 u38 38) u102 102),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3355,(R Z6444 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4740 u14 14) u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,Z5322,Z1232,Z1232⟩,⟨(R u104 Z2488 104),(R Z5707 u127 127),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3596,Z6742,Z3596,Z3596⟩⟩,⟨⟨(R Z625 u45 45),Z4870,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1584,(R Z5416 u127 127),Z1584,Z1584⟩,⟨Z2735,(R (R Z5846 u48 48) u127 127),Z2735,Z2735⟩,⟨Z3861,(R (R Z6982 u28 28) u92 92),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4987 u14 14) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,(R Z5508 u127 127),Z1808,Z1808⟩,⟨(R u57 Z3019 57),(R (R Z6130 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4316 u93 93),(R (R Z7444 u28 28) u92 92),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4334,(R (R Z7452 u28 28) u92 92),(R u1 Z10 1)⟩,⟨Z873,(R Z4993 u14 14),Z873,Z873⟩,⟨Z1817,(R (R Z5514 u48 48) u93 93),Z1817,Z1817⟩,⟨(R u57 Z3030 57),Z6160,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4546 u38 38) u102 102),(R (R (R Z7768 u28 28) u92 92) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5232 u93 93),Z1105,Z1105⟩,⟨(R u121 Z2125 121),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3375,(R (R Z6456 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R Z4746 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z5328 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2507,(R (R Z5722 u38 38) u102 102),Z2507,Z2507⟩,⟨Z3616,(R (R Z6754 u28 28) u92 92),Z3616,Z3616⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4878 u45 45),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5422 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2813 126),Z5854,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3868,(R (R (R Z6999 u28 28) u92 92) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7550 u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R Z5024 u14 14),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6232,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4644 u45 45),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1137 7),(R (R (R Z5260 u38 38) u45 45) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2225 108),Z5640,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3441,(R Z6528 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z489 u106 106),Z4794,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1331,(R Z5348 u117 117),Z1331,Z1331⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5738 u38 38) u102 102),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3713,Z6799,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z707 7),(R Z4921 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5439 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z5870 u117 117) u127 127),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4025,(R (R Z7129 u28 28) u92 92),Z4025,Z4025⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4424,Z7634,(R u65 Z62 65)⟩,⟨Z958,(R (R Z5055 u14 14) u127 127),Z958,Z958⟩,⟨(R u7 Z1996 7),(R (R Z5564 u45 45) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6308,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4686,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R Z5288 u45 45) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5660 u38 38) u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3503,Z6592,Z3503,Z3503⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4822 u93 93) u117 117),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1391 u92 92),(R (R Z5368 u38 38) u102 102),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2634,(R Z5791 u45 45),Z2634,Z2634⟩,⟨Z3784,(R (R (R Z6846 u28 28) u92 92) u116 116),Z3784,Z3784⟩⟩,⟨⟨(R Z783 u48 48),(R Z4949 u14 14),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u42 Z1726 42),(R (R (R Z5460 u38 38) u102 102) u117 117),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2926 u116 116),Z6020,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R Z4200 u93 93),(R (R Z7249 u28 28) u92 92),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4506,(R (R (R Z7695 u28 28) u92 92) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,Z5213,Z1038,Z1038⟩,⟨(R u104 Z2074 104),(R Z5584 u93 93),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3323,Z6400,Z3323,Z3323⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4722,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1215 84),(R Z5308 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2429,Z5696,Z2429,Z2429⟩,⟨Z3568,Z6708,Z3568,Z3568⟩⟩,⟨⟨(R u108 Z579 108),(R Z4848 u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1553,Z5405,Z1553,Z1553⟩,⟨Z2671,(R Z5829 u45 45),Z2671,Z2671⟩,⟨Z3827,Z6931,Z3827,Z3827⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4970 u14 14) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5494,Z1788,Z1788⟩,⟨(R u121 Z2958 121),Z6080,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4268,(R (R Z7359 u28 28) u92 92),Z4268,Z4268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4347,(R Z7477 u116 116),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R Z4999 u14 14),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1828,(R Z5518 u93 93),Z1828,Z1828⟩,⟨(R u57 Z3034 57),Z6172,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4552 u38 38) u102 102) u127 127),Z7781,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R Z5239 u45 45),Z1116,Z1116⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5619,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3386,Z6468,Z3386,Z3386⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4750 u14 14) u127 127),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u121 Z1265 121),(R Z5334 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2518 57),(R (R (R Z5726 u38 38) u45 45) u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z6762 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z683,(R Z4890 u117 117),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5426 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2826,(R Z5858 u117 117),Z2826,Z2826⟩,⟨Z3882,(R (R Z7043 u28 28) u92 92),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4396 u48 48) u93 93),Z7577,(R u65 Z33 65)⟩,⟨Z915,(R (R Z5034 u14 14) u45 45),Z915,Z915⟩,⟨(R Z1897 u45 45),(R (R (R Z5539 u38 38) u93 93) u102 102),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z3195 126),Z6248,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4651 u48 48),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2273 108),Z5644,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3447,(R (R Z6538 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨Z493,(R Z4799 u93 93),Z493,Z493⟩,⟨Z1339,(R (R Z5352 u38 38) u102 102),Z1339,Z1339⟩,⟨Z2592,(R (R (R Z5742 u38 38) u102 102) u127 127),Z2592,Z2592⟩,⟨Z3752,Z6811,Z3752,Z3752⟩⟩,⟨⟨(R u7 Z716 7),(R Z4928 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R (R Z5443 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z5956,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4042,(R Z7161 u116 116),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4448,(R (R Z7645 u28 28) u92 92),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),Z5196,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R (R Z5571 u48 48) u93 93) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3302 126),Z6324,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4697,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,(R (R Z5294 u48 48) u117 117),Z1184,Z1184⟩,⟨Z2336,Z5677,Z2336,Z2336⟩,⟨Z3521,Z6602,Z3521,Z3521⟩⟩,⟨⟨Z546,(R (R Z4827 u38 38) u102 102),Z546,Z546⟩,⟨Z1461,(R (R (R Z5372 u38 38) u102 102) u127 127),Z1461,Z1461⟩,⟨Z2657,(R Z5799 u48 48),Z2657,Z2657⟩,⟨Z3793,Z6850,Z3793,Z3793⟩⟩,⟨⟨Z797,(R Z4954 u14 14),Z797,Z797⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5473 u45 45),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u57 Z2946 57),Z6032,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4217,(R (R Z7256 u28 28) u92 92),Z4217,Z4217⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4520 u38 38) u102 102),(R (R Z7734 u28 28) u92 92),(R Z162 u20 20)⟩,⟨(R Z1070 u93 93),(R Z5218 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5589,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3335,(R (R Z6412 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z387,(R Z4732 u127 127),Z387,Z387⟩,⟨(R u84 Z1221 84),(R Z5312 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5700,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3575,Z6722,Z3575,Z3575⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4853 u38 38) u102 102),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1557,Z5409,Z1557,Z1557⟩,⟨Z2678,(R (R Z5836 u45 45) u127 127),Z2678,Z2678⟩,⟨Z3832,(R (R Z6949 u28 28) u92 92),Z3832,Z3832⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4974 u14 14) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z5498 u127 127),Z1794,Z1794⟩,⟨(R u121 Z2962 121),Z6100,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4289,Z7382,Z4289,Z4289⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4357,(R (R Z7502 u28 28) u92 92),(R u65 Z21 65)⟩,⟨Z895,(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),Z895,Z895⟩,⟨(R u108 Z1846 108),(R (R Z5525 u48 48) u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z3058 121),Z6192,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4616,Z7822,(R Z268 u14 14)⟩,⟨Z1124,(R Z5246 u127 127),Z1124,Z1124⟩,⟨Z2207,(R Z5626 u45 45),Z2207,Z2207⟩,⟨Z3413,(R Z6488 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z469,Z4778,Z469,Z469⟩,⟨(R u121 Z1277 121),(R (R Z5339 u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2541 121),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z6772,Z3651,Z3651⟩⟩,⟨⟨Z690,Z4895,Z690,Z690⟩,⟨(R Z1653 u92 92),(R (R Z5430 u93 93) u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2836,(R Z5862 u127 127),Z2836,Z2836⟩,⟨(R Z3974 u14 14),Z7069,(R Z3974 u14 14),(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4404 u93 93),(R (R Z7590 u28 28) u92 92),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z5042 u14 14),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5554 u93 93),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 Z3201 126),Z6260,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4664 u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5277 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2277 108),(R Z5651 u127 127),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3471,(R (R Z6560 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨Z512,Z4807,Z512,Z512⟩,⟨(R Z1363 u28 28),Z5358,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2610 u116 116),(R (R (R Z5746 u38 38) u102 102) u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3757,Z6820,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4938 u14 14) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5451,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2900 u54 54) u64 64),Z5988,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4059 u14 14),(R Z7200 u116 116),(R Z4059 u14 14),(R Z4059 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4464,Z7653,(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5203,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2019 71),(R Z5575 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3306 126),Z6352,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4704,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,(R Z5299 u117 117),Z1198,Z1198⟩,⟨(R Z2346 u110 110),(R (R Z5686 u45 45) u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3545,(R Z6646 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z557,Z4832,Z557,Z557⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5389 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2661 u116 116),(R Z5807 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3801,(R Z6867 u116 116),Z3801,Z3801⟩⟩,⟨⟨Z803,(R (R Z4959 u14 14) u48 48),Z803,Z803⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5480 u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u121 Z2950 121),Z6056,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4236,Z7280,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4529 u38 38) u102 102),(R (R Z7740 u28 28) u92 92),(R Z166 u20 20)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5222 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5593,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z3351,Z6424,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4737 u14 14) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1226 84),(R (R Z5316 u38 38) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u104 Z2485 104) 108),(R (R Z5704 u117 117) u127 127),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3591,Z6735,Z3591,Z3591⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4857 u38 38) u102 102),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1563,(R Z5413 u117 117),Z1563,Z1563⟩,⟨(R Z2689 u20 20),(R (R Z5842 u48 48) u127 127),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3858,(R (R Z6972 u28 28) u92 92),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4983 u14 14) u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,(R Z5503 u117 117),Z1802,Z1802⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6120,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4308,(R (R Z7413 u28 28) u92 92),Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4366 u127 127),Z7513,(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R (R (R (R Z5008 u14 14) u38 38) u102 102) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 Z1853 108),(R Z5530 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3071,Z6204,Z3071,Z3071⟩⟩,⟨⟨Z290,(R (R Z4633 u45 45) u117 117),Z290,Z290⟩,⟨Z1128,Z5255,Z1128,Z1128⟩,⟨(R u108 Z2220 108),(R Z5632 u48 48),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3427,Z6500,Z3427,Z3427⟩⟩,⟨⟨Z480,Z4782,Z480,Z480⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5344 u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2556 u117 117),(R (R (R (R Z5734 u38 38) u48 48) u102 102) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3665,Z6787,Z3665,Z3665⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4900 u117 117) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1657 u92 92),(R Z5435 u45 45),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2848,Z5866,Z2848,Z2848⟩,⟨Z4002,Z7088,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4414 u93 93),(R (R Z7596 u28 28) u92 92),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R (R Z5051 u14 14) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1990 7),(R (R Z5560 u45 45) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3208 126),Z6284,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4681,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5282,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2287 108),(R (R (R Z5656 u38 38) u48 48) u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3495,(R (R Z6568 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z522,(R Z4814 u93 93),Z522,Z522⟩,⟨Z1384,(R (R Z5364 u38 38) u102 102),Z1384,Z1384⟩,⟨Z2619,(R (R Z5750 u38 38) u102 102),Z2619,Z2619⟩,⟨Z3778,(R (R Z6839 u28 28) u92 92),Z3778,Z3778⟩⟩,⟨⟨Z775,(R (R Z4944 u14 14) u45 45),Z775,Z775⟩,⟨(R u65 Z1704 65),(R (R (R Z5456 u38 38) u45 45) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2912 104),Z5998,(R u104 Z2912 104),(R u104 Z2912 104)⟩,⟨(R (R (R Z4080 u14 14) u38 38) u102 102),(R (R Z7228 u28 28) u92 92),(R (R (R Z4080 u14 14) u38 38) u102 102),(R (R (R Z4080 u14 14) u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4482 u45 45),(R Z7671 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5208 u93 93),Z1023,Z1023⟩,⟨(R u104 Z2061 104),(R (R Z5580 u93 93) u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3319,Z6368,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R Z4711 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),(R Z5303 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z5692 u48 48) u127 127),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3550,Z6664,Z3550,Z3550⟩⟩,⟨⟨Z573,(R (R Z4838 u38 38) u102 102),Z573,Z573⟩,⟨(R u126 Z1544 126),(R Z5398 u48 48),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2665,(R (R (R Z5822 u45 45) u48 48) u127 127),Z2665,Z2665⟩,⟨Z3821,(R Z6881 u116 116),Z3821,Z3821⟩⟩,⟨⟨(R Z807 u79 79),(R Z4963 u14 14),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1771,(R Z5485 u45 45),Z1771,Z1771⟩,⟨(R u121 Z2954 121),Z6068,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4248,(R (R Z7322 u28 28) u92 92),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4540 u38 38) u102 102) u117 117),(R (R (R Z7752 u28 28) u92 92) u116 116),(R u84 Z187 84)⟩,⟨Z1082,(R (R Z5227 u45 45) u93 93),Z1082,Z1082⟩,⟨(R u57 Z2097 57),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3357,Z6446,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),(R Z4742 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z5324,Z1235,Z1235⟩,⟨(R u104 Z2489 104),(R (R (R Z5717 u38 38) u45 45) u102 102),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3609,Z6745,Z3609,Z3609⟩⟩,⟨⟨Z632,Z4871,Z632,Z632⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5417 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5847 u48 48) u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3862,Z6983,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z856 65),(R Z4988 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1813,(R Z5509 u93 93),Z1813,Z1813⟩,⟨(R u57 Z3020 57),(R (R Z6132 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4320,(R (R Z7445 u28 28) u92 92),Z4320,Z4320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34398 ok34398)
