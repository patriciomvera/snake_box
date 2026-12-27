import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s37610 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83572212465688) (lf 7305658332095684329492) (lf 155653)) (node (lf 15369347237) (lf 1035913683047907356) (lf 15369347237) (lf 15369347237)) (node (lf 8486466157489704943750) (lf 1053965465221333050) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 1130517865746268182) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1400971) (lf 1026920779927552054) (lf 6272613645666841002010) (lf 1400971)) (node (lf 8707709976289488486540) (lf 8486403088396713525292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 1008916274136842312) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 134702523875376) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190661) (lf 1035953267681312868) (lf 7010555472807673069606) (lf 99516071190661)) (node (lf 105015777091751) (lf 900818889976905780) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107521051) (lf 136354072559706) (lf 6107521051) (lf 6107521051)) (node (lf 3195149) (lf 5903633718300100444168) (lf 3195149) (lf 3195149))) (node (node (lf 2214830093) (lf 10201579544) (lf 8191291226307494019142) (lf 2214830093)) (node (lf 175926223028272) (lf 12214845494) (lf 175926223028272) (lf 175926223028272)) (node (lf 195719848296484) (lf 9150666053121420951658) (lf 195719848296484) (lf 195719848296484)) (node (lf 3178833) (lf 6125012663782550487052) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 819740903148535836) (lf 936849887495585812) (lf 1204363)) (node (lf 12416508069) (lf 9150548916650155622428) (lf 12416508069) (lf 12416508069)) (node (lf 1646791) (lf 136347898544186) (lf 1646791) (lf 1646791)) (node (lf 131407344877774) (lf 1130494776672829472) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 774704907479523466) (lf 9060728890) (lf 936849887898239002) (lf 774704907479523466)) (node (lf 7583834161) (lf 8412697176895033917484) (lf 7583834161) (lf 7583834161)) (node (lf 8855446076609906933904) (lf 1026930674659786824) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 25233924214) (lf 138001461477438) (lf 25233924214) (lf 25233924214))) (node (node (lf 100615582834835) (lf 7379400274593406222360) (lf 7453376409769309945894) (lf 100615582834835)) (node (lf 101717107974297) (lf 8486484157588052852788) (lf 101717107974297) (lf 101717107974297)) (node (lf 630813) (lf 15436071014) (lf 630813) (lf 630813)) (node (lf 3277083) (lf 6493992579054663139336) (lf 3277083) (lf 3277083))) (node (node (lf 35736342732825) (lf 7379472334386467536924) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595545776) (lf 1053942376819408950) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911015) (lf 1130500272620437512) (lf 16040911015) (lf 16040911015)) (node (lf 3391845) (lf 8191102043237306908684) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 819749699241558060) (lf 828750302432985110) (lf 4630683653)) (node (lf 1515697) (lf 7379508371979579588652) (lf 1515697) (lf 1515697)) (node (lf 1486246157188948034) (lf 119859653066816) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 17248952529) (lf 1103486373316771876) (lf 17248952529) (lf 17248952529))) (node (node (lf 14027071633) (lf 117657073008716) (lf 882806692772347936) (lf 14027071633)) (node (lf 3959873587) (lf 1080958477025542188) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248573974) (lf 1032268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007229) (lf 1103496270666399806) (lf 2007229) (lf 2007229))) (node (node (lf 101715094462613) (lf 819738700165857304) (lf 936849889374634032) (lf 101715094462613)) (node (lf 9150449853405433594008) (lf 1053942375476838454) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123160269340878) (lf 8855464095949909688410) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473717) (lf 7674638242969750470664) (lf 3473717) (lf 3473717))) (node (node (lf 1008894837687255184) (lf 8633895967397272535068) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235342531) (lf 109956263641146) (lf 15235342531) (lf 15235342531)) (node (lf 1974501) (lf 1103473177566429196) (lf 1974501) (lf 1974501)) (node (lf 3457393) (lf 5903633724897170210836) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1630343) (lf 12080734260) (lf 7674638250666331865110) (lf 1630343)) (node (lf 26941055131661) (lf 900814488306401324) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448837) (lf 8634103152771341254720) (lf 5436448837) (lf 5436448837)) (node (lf 2023635) (lf 1103496269055787046) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 15704612970) (lf 828759099465662500) (lf 14161207443)) (node (lf 101716973625493) (lf 1116991671687921716) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430052505) (lf 125352782102604) (lf 14430052505) (lf 14430052505)) (node (lf 3195139) (lf 1130525566220091472) (lf 3195139) (lf 3195139))) (node (node (lf 1270046982634954770) (lf 83571339903000) (lf 891820490707484740) (lf 1270046982634954770)) (node (lf 35738356244535) (lf 109963377180726) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 1117015861346893920) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 8191246156226359771144) (lf 3547567) (lf 3547567))) (node (node (lf 29140078338083) (lf 7896071240443822080028) (lf 29140078338083) (lf 29140078338083)) (node (lf 47833655337027) (lf 15033172026) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411962059) (lf 138001058529300) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359103) (lf 6125039689778361270292) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 1026904286984699928) (lf 828755799856988180) (lf 548883)) (node (lf 99517413499013) (lf 85770363306012) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 1035953265466703930) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523751535) (lf 1130494776270176282) (lf 8523751535) (lf 8523751535))) (node (node (lf 1206988891270258692) (lf 100064618856502) (lf 7305631313796454940698) (lf 1206988891270258692)) (node (lf 401447) (lf 1026915279751970860) (lf 401447) (lf 401447)) (node (lf 1513271052884082760) (lf 123158724870216) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7986798679) (lf 1103489672657010736) (lf 7986798679) (lf 7986798679))) (node (node (lf 810733705035423890) (lf 125353386295396) (lf 882806693175001126) (lf 810733705035423890)) (node (lf 105015642841255) (lf 98964502839348) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 128657893703776) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 828744803935240200) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186389) (lf 8855401009271242670104) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421881) (lf 981884782781349942) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676933) (lf 1130480481410842632) (lf 15906676933) (lf 15906676933)) (node (lf 3342673) (lf 7010456379322219577356) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 10470088732) (lf 7305793440084505690132) (lf 1597587)) (node (lf 11879637129) (lf 8634085118581622439964) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 8633977051981774651456) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317723713584) (lf 1130507970812559392) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695889) (lf 13422878792) (lf 6125057710773940551712) (lf 1695889)) (node (lf 11879686289) (lf 8855446056262632734764) (lf 11879686289) (lf 11879686289)) (node (lf 5839151123) (lf 8855491107652069310536) (lf 5839151123) (lf 5839151123)) (node (lf 2105593) (lf 134703731900490) (lf 2105593) (lf 2105593))) (node (node (lf 963853893275631750) (lf 774702702684110872) (lf 8191291208715307974694) (lf 963853893275631750)) (node (lf 136902151184567) (lf 1035926878798266420) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701911) (lf 136355548954736) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 7010510420318724866056) (lf 3244321) (lf 3244321))) (node (node (lf 1297089473536073756) (lf 774704906270769180) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 9445602263833815416992) (lf 900825483422728250) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 127008828350631) (lf 1103489669972656136) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359079) (lf 828759097855049740) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074084997) (lf 11543830572) (lf 828752501456273430) (lf 11074084997)) (node (lf 1400875) (lf 8855247897879028072492) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 128655746220096) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 1130496976098770982) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 131950455947340) (lf 999900283084193824) (lf 1543675923)) (node (lf 12282388643) (lf 8043600170231632674868) (lf 12282388643) (lf 12282388643)) (node (lf 14967038151) (lf 117656200593484) (lf 14967038151) (lf 14967038151)) (node (lf 1720444884563640414) (lf 1103490773510832196) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805780631) (lf 8486322012608304431128) (lf 7305766433879904206896) (lf 10805780631)) (node (lf 1414164371814629402) (lf 864791189114060854) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 8855491117547673960538) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 891813890416492552) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 900805692213379100) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1117002666804314170) (lf 1613893) (lf 1613893)) (node (lf 1974473) (lf 1130500272888872972) (lf 1974473) (lf 1974473)) (node (lf 3473779) (lf 7010438369321756573716) (lf 3473779) (lf 3473779)))) (node (node (node (lf 145140366778372) (lf 1116991672695062580) (lf 936849887629803542) (lf 145140366778372)) (node (lf 97318390292645) (lf 1035922479140782124) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 8634112159970596012096) (lf 14027448519) (lf 14027448519)) (node (lf 2056371) (lf 1103512761730449446) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 1106046) (lf 891813892295540772) (lf 1220629)) (node (lf 9002839869819446395028) (lf 105565196386356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950489) (lf 136347898544204) (lf 16711950489) (lf 16711950489)) (node (lf 3449251) (lf 5682227753418909384712) (lf 3449251) (lf 3449251))) (node (node (lf 119857237680266) (lf 109961363914776) (lf 1071964475802632260) (lf 119857237680266)) (node (lf 8523358271) (lf 1053942375476985910) (lf 8523358271) (lf 8523358271)) (node (lf 15369789635) (lf 8855491123045232099428) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 6051198665889813790732) (lf 3211591) (lf 3211591))) (node (node (lf 55528357404677) (lf 864776898818342940) (lf 55528357404677) (lf 55528357404677)) (node (lf 1468229558448218178) (lf 16107044922) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9224444023324234498218) (lf 1130491477466808342) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3473791) (lf 7231844334202947633172) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 1053925885017407512) (lf 7010555462912068419604) (lf 1138821)) (node (lf 1368103) (lf 125354795368476) (lf 1368103) (lf 1368103)) (node (lf 1477224663142137864) (lf 1080990361923141690) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8523735143) (lf 138001058578458) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887797121271134789636) (lf 117656804573242) (lf 828753601236353050) (lf 9887797121271134789636)) (node (lf 516139) (lf 123156845821996) (lf 516139) (lf 516139)) (node (lf 132506252353743) (lf 131954818023496) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130775) (lf 1130514568956166192) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 1080992562758418538) (lf 999900283486847014) (lf 1237015)) (node (lf 7010591510958326464662) (lf 125356405981236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331803290) (lf 126459138850916) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211543) (lf 5903651732698609958920) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638221) (lf 1008889887871205400) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389089) (lf 9150593966940080570422) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 1130485978969063432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 828750301761896460) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 1008892087498440732) (lf 8191246162823429537812) (lf 872488965)) (node (lf 1368201) (lf 8486529180390187106332) (lf 1368201) (lf 1368201)) (node (lf 1712329) (lf 963875879145537600) (lf 1712329) (lf 1712329)) (node (lf 132507192107217) (lf 1103473179177041956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731940489) (lf 1035937874518523976) (lf 828753601639006240) (lf 9731940489)) (node (lf 12953460881) (lf 1026915281496997932) (lf 12953460881) (lf 12953460881)) (node (lf 14430134419) (lf 14362001484) (lf 14430134419) (lf 14430134419)) (node (lf 2056411) (lf 134705074077790) (lf 2056411) (lf 2056411))) (node (node (lf 1253401) (lf 774702707247513624) (lf 999900283755282474) (lf 1253401)) (node (lf 106115288703129) (lf 1116991672091082804) (lf 106115288703129) (lf 106115288703129)) (node (lf 1576329145255452758) (lf 8634058128869695373398) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3309861) (lf 7674593206973476683784) (lf 3309861) (lf 3309861))) (node (node (lf 123705863938201) (lf 810733699934355484) (lf 123705863938201) (lf 123705863938201)) (node (lf 5570601027) (lf 981890277923356730) (lf 5570601027) (lf 5570601027)) (node (lf 16175128805) (lf 1103496267042521096) (lf 16175128805) (lf 16175128805)) (node (lf 3359083) (lf 882806691430170636) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 1053936880133685292) (lf 7231871356900223533078) (lf 13221601413)) (node (lf 7181131819) (lf 7084369473998944649260) (lf 7181131819) (lf 7181131819)) (node (lf 1053962173196812426) (lf 963875881829974080) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1666396739890462770) (lf 138001058676774) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3422740499) (lf 14362435670) (lf 7674728328156437577760) (lf 3422740499)) (node (lf 169328347856932) (lf 864790088797077556) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430036119) (lf 1053962166686400588) (lf 14430036119) (lf 14430036119)) (node (lf 17249018097) (lf 1130514570432561222) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805780629) (lf 864774695634288664) (lf 8191237171017337569328) (lf 10805780629)) (node (lf 12953559221) (lf 8265006136212335362102) (lf 12953559221) (lf 12953559221)) (node (lf 15101321377) (lf 8855464099248444571744) (lf 15101321377) (lf 15101321377)) (node (lf 3473723) (lf 1071957875511640072) (lf 3473723) (lf 3473723))) (node (node (lf 12013838499) (lf 1026906483658801180) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 119852807847994) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 1130485979774369812) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 8191029990041315360788) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10268778629) (lf 900819990092513334) (lf 7305793441184017317910) (lf 10268778629)) (node (lf 95119232770189) (lf 7379562415175108132908) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 9150639008433912496192) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 134702523826218) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29138736029701) (lf 1117010364392734806) (lf 7305793448880598712356) (lf 29138736029701)) (node (lf 34638307581975) (lf 8855301945472603127860) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354475983000) (lf 131955757547606) (lf 136354475983000) (lf 136354475983000)) (node (lf 3383707) (lf 5903624711100845686792) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236565) (lf 10201169944) (lf 936859785516154954) (lf 18143888236565)) (node (lf 8523341879) (lf 117659958689846) (lf 8523341879) (lf 8523341879)) (node (lf 15504007331) (lf 1080989263351119972) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 828743704692031500) (lf 3342663) (lf 3342663))) (node (node (lf 10773348927598900822020) (lf 8265042150715703230492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127007083520195) (lf 1008923970718318650) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177963) (lf 1103478675795738646) (lf 16175177963) (lf 16175177963)) (node (lf 774702707851493400) (lf 6493992585651732906004) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 1138823) (lf 83571944439832) (lf 855785094202769428) (lf 1138823)) (node (lf 15503515811) (lf 136349911810076) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 1117021358502264890) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957436268774) (lf 1130517866014703642) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 95118293049477) (lf 128652189450298) (lf 7010528444612839030810) (lf 95118293049477)) (node (lf 909375) (lf 131952938975276) (lf 909375) (lf 909375)) (node (lf 1080987069898670280) (lf 963880279876485192) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577650871) (lf 1130525564072607792) (lf 16577650871) (lf 16577650871))) (node (node (lf 1252030384833749010) (lf 136348502573176) (lf 8781505954281794551846) (lf 1252030384833749010)) (node (lf 9076653869361651826838) (lf 136351522422836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 745549) (lf 15301853284) (lf 745549) (lf 745549)) (node (lf 3490073) (lf 828750301493461000) (lf 3490073) (lf 3490073))) (node (node (lf 846764701413228684) (lf 1035911485635477528) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115288670369) (lf 8855473083357955145782) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911075) (lf 1103473177297993736) (lf 16040911075) (lf 16040911075)) (node (lf 3318163) (lf 7010501415318493364236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 1080949681804935196) (lf 7674539171474529533974) (lf 1409392645)) (node (lf 12416491657) (lf 9150638988642703196188) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 1080969471202000960) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194289) (lf 1103478676735262756) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805715081) (lf 109960223506504) (lf 7674593220167616217120) (lf 10805715081)) (node (lf 1080969475564863632) (lf 8855491092258906521644) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1761367) (lf 15435874380) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 1103489673596534846) (lf 2105589) (lf 2105589))) (node (node (lf 18143619751945) (lf 9150395792063801491480) (lf 8781505956480817807402) (lf 18143619751945)) (node (lf 136901614280857) (lf 963870381587251254) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610245099727) (lf 8634085152666482901082) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 7010555456314998652936) (lf 3244337) (lf 3244337))) (node (node (lf 106113677861009) (lf 819740897981153308) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161584323) (lf 1053947873035026490) (lf 14161584323) (lf 14161584323)) (node (lf 16175128777) (lf 1130534357481406472) (lf 16175128777) (lf 16175128777)) (node (lf 3285391) (lf 1071957875780075532) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 1116987274916986924) (lf 7453250300183650320406) (lf 7231862348606289805445)) (node (lf 1053936882281627786) (lf 8633895976193365557292) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388921869) (lf 981890280339488832) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 1103490771497566246) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 15301927012) (lf 828753601907441700) (lf 12013707411)) (node (lf 103915996995749) (lf 981883680853540916) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101255881) (lf 1053965465221333068) (lf 15101255881) (lf 15101255881)) (node (lf 17248952513) (lf 1130534361642156102) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416458905) (lf 1008889885857628184) (lf 909831590682116158) (lf 12416458905)) (node (lf 12685058205) (lf 8855301946572114755638) (lf 12685058205) (lf 12685058205)) (node (lf 17248821409) (lf 1035951068054077536) (lf 17248821409) (lf 17248821409)) (node (lf 3408193) (lf 8781505937789120135176) (lf 3408193) (lf 3408193))) (node (node (lf 12013887651) (lf 85770363158556) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 131948912148538) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407546245347) (lf 1130496974890811412) (lf 131407546245347) (lf 131407546245347)) (node (lf 3539321) (lf 6493947549655459119124) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13490135177) (lf 12214951990) (lf 7674737329858134196246) (lf 13490135177)) (node (lf 130304007577741) (lf 8633941012189639344172) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1116998269160849472) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1130514568553513002) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190675) (lf 1053962168901124186) (lf 8191291207615796346916) (lf 99516071190675)) (node (lf 11437512784544503578646) (lf 109963242962996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 125358956118106) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 7231790284410349322248) (lf 3260681) (lf 3260681))) (node (node (lf 1946378261) (lf 126454038577176) (lf 7674728344649111994430) (lf 1946378261)) (node (lf 12886466742) (lf 126456051843126) (lf 12886466742) (lf 12886466742)) (node (lf 1876069) (lf 1053968765098475622) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 7231799293808627335180) (lf 3162443) (lf 3162443))) (node (node (lf 99517413499043) (lf 900805695837372444) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 1026940568519524410) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175177901) (lf 1130507970141470742) (lf 16175177901) (lf 16175177901)) (node (lf 819738704393715736) (lf 7674584206371291693076) (lf 819738704393715736) (lf 819738704393715736)))))) (node (node (node (node (node (lf 286725) (lf 10201653272) (lf 7674593213570546450452) (lf 286725)) (node (lf 12148056197) (lf 1053928081825824796) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 1080987063388209210) (lf 1646665) (lf 1646665)) (node (lf 69826572574827) (lf 1130491477735243802) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1663115) (lf 1035927978913873974) (lf 6493974574551758274586) (lf 1663115)) (node (lf 8707709974640019669132) (lf 900814491930394668) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 109959619117128) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 138001058758704) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516339626117) (lf 1080989263955099748) (lf 7305703377987562766374) (lf 99516339626117)) (node (lf 105015777091735) (lf 12080218164) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 14630764634) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 6051207670890045292552) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 8043744270026546003992) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 963870384271835190) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676963) (lf 1080992561886003306) (lf 15906676963) (lf 15906676963)) (node (lf 3211601) (lf 6272586616372495335436) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 819740903416971292) (lf 999900282278887444) (lf 1335435)) (node (lf 11208532105) (lf 8486484144393913319452) (lf 11208532105) (lf 11208532105)) (node (lf 13490512009) (lf 900825483691229248) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 1130496975696117792) (lf 1974385) (lf 1974385))) (node (node (lf 774704907278172292) (lf 12886007872) (lf 999900282681540634) (lf 774704907278172292)) (node (lf 62126769446957) (lf 8634058105779951190060) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898621072) (lf 8634112164368642523208) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 25233924214) (lf 134703329247300) (lf 25233924214) (lf 25233924214))) (node (node (lf 118209782161559) (lf 85772107743256) (lf 7674737338654227218470) (lf 118209782161559)) (node (lf 136901614297269) (lf 8855419039062914973748) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 131957099724906) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 828752500516749320) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293657) (lf 94568469331996) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 9150666024534118629430) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 134702523547656) (lf 16577781959) (lf 16577781959)) (node (lf 3424613) (lf 6494019602851450667020) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 94567328596012) (lf 7305631311597431685142) (lf 4630814725)) (node (lf 1450121) (lf 98967589650476) (lf 1450121) (lf 1450121)) (node (lf 120410416439491) (lf 123158187999296) (lf 120410416439491) (lf 120410416439491)) (node (lf 16174948529) (lf 1103489671851704356) (lf 16174948529) (lf 16174948529))) (node (node (lf 14027202705) (lf 119856096297036) (lf 891813892027105312) (lf 14027202705)) (node (lf 12282405043) (lf 1116987274044571692) (lf 12282405043) (lf 12282405043)) (node (lf 14967038163) (lf 981902372551442508) (lf 14967038163) (lf 14967038163)) (node (lf 1941693) (lf 1130517868430622782) (lf 1941693) (lf 1941693))) (node (node (lf 10268893333) (lf 100065759117336) (lf 999900284157935664) (lf 10268893333)) (node (lf 34638576115755) (lf 1080963973643714614) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610177982670) (lf 8634112174264247173210) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522869) (lf 8191147077034557440008) (lf 3522869) (lf 3522869))) (node (node (lf 1008911880453062808) (lf 8855256896282189807644) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14161633475) (lf 13422362682) (lf 14161633475) (lf 14161633475)) (node (lf 2040037) (lf 1130494775330652172) (lf 2040037) (lf 2040037)) (node (lf 3482023) (lf 6124994653782087483412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 963869285364187188) (lf 855785094336987158) (lf 1122313)) (node (lf 24741897609229) (lf 11543199788) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 8855464081656258527296) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 1130517866820010022) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 16107233392) (lf 7010555471708161441828) (lf 12013756563)) (node (lf 103915996881045) (lf 98964502691892) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711868569) (lf 1080992560946430028) (lf 16711868569) (lf 16711868569)) (node (lf 3227907) (lf 1130534362313244752) (lf 3227907) (lf 3227907))) (node (node (lf 1270064574820999186) (lf 105563317338136) (lf 909834889216999492) (lf 1270064574820999186)) (node (lf 69823350956091) (lf 8486403093894271664182) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 8634112179761805312100) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 8191291192222633558024) (lf 3178821) (lf 3178821))) (node (node (lf 55528357404707) (lf 8043645193033766928412) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687899719) (lf 15301640250) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 1130507970007253012) (lf 131407411962027) (lf 131407411962027)) (node (lf 3383707) (lf 6272613642368306118676) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 1026904287253135384) (lf 7010528441314304147476) (lf 548899)) (node (lf 125906229502117) (lf 117658213859356) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 1117018059967332410) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 1130496975293464602) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1207006483456303108) (lf 109960223064122) (lf 6272631660065350516762) (lf 1207006483456303108)) (node (lf 516145) (lf 1116987273641558060) (lf 516145) (lf 516145)) (node (lf 1513271053890756684) (lf 125357748158536) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7986798647) (lf 1103490772168654896) (lf 7986798647) (lf 7986798647))) (node (node (lf 810731505810817156) (lf 1053968765970890854) (lf 891813892429758502) (lf 810731505810817156)) (node (lf 105015642841239) (lf 117659824472116) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 131956428636256) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 7231799291609604079624) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186381) (lf 963853891597418520) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421873) (lf 8412724203990356328502) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369543845) (lf 1103463281693196296) (lf 15369543845) (lf 15369543845)) (node (lf 3277139) (lf 7305604284502109274124) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597603) (lf 10470121500) (lf 7674728321559367811092) (lf 1597603)) (node (lf 1450151) (lf 8855446047466539712540) (lf 1450151) (lf 1450151)) (node (lf 1646789) (lf 9150485886046581620800) (lf 1646789) (lf 1646789)) (node (lf 1657386792661942320) (lf 1103490771094913056) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695883) (lf 13422911560) (lf 828752502127362080) (lf 1695883)) (node (lf 16174686381) (lf 1008900882987483180) (lf 16174686381) (lf 16174686381)) (node (lf 12470404365078690807826) (lf 1053952272424058952) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17249018041) (lf 138002266783818) (lf 17249018041) (lf 17249018041))) (node (node (lf 7896026202252887867526) (lf 94568200896536) (lf 828759099868315690) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 9150639001836842729524) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451415) (lf 16107159664) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 7231871349203642138632) (lf 3277089) (lf 3277089))) (node (node (lf 1297089473536073752) (lf 810733698726395932) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1597507) (lf 105558217064506) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 1130511267736879112) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408231) (lf 7010555458514021908492) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221568645) (lf 11543863340) (lf 7305649325995941199894) (lf 13221568645)) (node (lf 3959791659) (lf 9150395803058917769260) (lf 3959791659) (lf 3959791659)) (node (lf 981897982089117834) (lf 131954281152576) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 1103478676869480486) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 136348502523980) (lf 1071957877122252832) (lf 1812111379)) (node (lf 12282388627) (lf 8412535051706494795828) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 1008926169741606988) (lf 16577716439) (lf 16577716439)) (node (lf 1720444884563640382) (lf 1103496271069052996) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10268893321) (lf 8855256894083166552088) (lf 8781505959779352690736) (lf 10268893321)) (node (lf 1414164371814563866) (lf 105565330604086) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510223393) (lf 1053962168028708954) (lf 6510223393) (lf 6510223393)) (node (lf 3359035) (lf 909828288926007304) (lf 3359035) (lf 3359035))) (node (node (lf 2617548835) (lf 85767007715356) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 109959619084346) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040009) (lf 138001058463756) (lf 2040009) (lf 2040009)) (node (lf 3252619) (lf 7231799298206673846292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989885655097348) (lf 1116991672963498036) (lf 999900282413105174) (lf 1188989885655097348)) (node (lf 97318390292621) (lf 1053936877918699564) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 8855473088855513284672) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 1130534359494672422) (lf 1859795) (lf 1859795))) (node (node (lf 15944596496403) (lf 981902375571374166) (lf 936849888569327652) (lf 15944596496403)) (node (lf 9002857884217955877012) (lf 8043645206227906461748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711753881) (lf 125358687682646) (lf 16711753881) (lf 16711753881)) (node (lf 3482023) (lf 5903588682303826657288) (lf 3482023) (lf 3482023))) (node (node (lf 981870491076804746) (lf 8486403077401597247512) (lf 936857586492899398) (lf 981870491076804746)) (node (lf 4228341815) (lf 1080963973643862070) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 9150639028225121796196) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 6124985642184786214924) (lf 3227975) (lf 3227975))) (node (node (lf 55528894275589) (lf 900805692481929244) (lf 55528894275589) (lf 55528894275589)) (node (lf 1468229559387750471) (lf 16643981370) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 9224444023324234301610) (lf 1103473178237517846) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539327) (lf 7305631310497920057364) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 1080947482513244184) (lf 7231916391796985692180) (lf 1204357)) (node (lf 6912663591) (lf 126454307012636) (lf 6912663591) (lf 6912663591)) (node (lf 114912455614661) (lf 1117019159478976570) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192090855) (lf 1130507970409906202) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 86321394720901) (lf 119856096297018) (lf 7305658335394219212826) (lf 86321394720901)) (node (lf 909355) (lf 125355869110316) (lf 909355) (lf 909355)) (node (lf 132506252353737) (lf 136352864600136) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130743) (lf 1103496269726875696) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238247673875) (lf 1117021359777448042) (lf 1071957877524906022) (lf 30238247673875)) (node (lf 9076653869361651925158) (lf 126455917625396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 128658162139236) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227927) (lf 7231817306008113594376) (lf 3227927) (lf 3227927))) (node (node (lf 103914386137229) (lf 9150611964845915668504) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691323553) (lf 1008906380545622070) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012121219142) (lf 1130488177992351752) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162463) (lf 7010483400919983849484) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409359877) (lf 1026906486276390940) (lf 5903651740395191353366) (lf 1409359877)) (node (lf 12416589989) (lf 1026906485403975708) (lf 12416589989) (lf 12416589989)) (node (lf 14027399305) (lf 981890277923455040) (lf 14027399305) (lf 14027399305)) (node (lf 132507192107185) (lf 1130494776941264932) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805715085) (lf 1053952273028038728) (lf 7231871362397781671968) (lf 10805715085)) (node (lf 16174817457) (lf 8634112148975479734316) (lf 16174817457) (lf 16174817457)) (node (lf 14698569923) (lf 14630469708) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 138003608961118) (lf 2105595) (lf 2105595))) (node (node (lf 18143619768341) (lf 810731499703140376) (lf 1071957877793341482) (lf 18143619768341)) (node (lf 136902151184565) (lf 900819985864540214) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195735) (lf 981902374967394390) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309863) (lf 8191102041038283653128) (lf 3309863) (lf 3309863))) (node (node (lf 106113677893777) (lf 98966515908636) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 1008911876090232890) (lf 5033746499) (lf 5033746499)) (node (lf 16711999717) (lf 1130517864806744072) (lf 16711999717) (lf 16711999717)) (node (lf 3391851) (lf 891813890684928012) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 1080958477629521964) (lf 7305658333195195957270) (lf 11074183301)) (node (lf 129204227498147) (lf 7379517379178834346028) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 8265123235300205346880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023669) (lf 1103486373450989606) (lf 2023669) (lf 2023669))) (node (node (lf 5570256915) (lf 14630871130) (lf 8191237162221244547104) (lf 5570256915)) (node (lf 169328347856916) (lf 900818886352912436) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577650839) (lf 1117012562409111628) (lf 16577650839) (lf 16577650839)) (node (lf 17249018081) (lf 1103496271203270726) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268876937) (lf 83567984459800) (lf 7674737344151785357360) (lf 10268876937)) (node (lf 12953559213) (lf 8412580088802280210486) (lf 12953559213) (lf 12953559213)) (node (lf 123710025113761) (lf 9150612004428334268512) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 7231979435594699227144) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 1035913683047759900) (lf 15235063971) (lf 15235063971)) (node (lf 125357748953282) (lf 123151745384506) (lf 125357748953282) (lf 125357748953282)) (node (lf 1630363545429098570) (lf 1130491477332590612) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3449251) (lf 6051225691885624573972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490004101) (lf 100064618446902) (lf 7674728322658879438870) (lf 13490004101)) (node (lf 130303739125901) (lf 105564659515436) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1053947874377547840) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 138001058709546) (lf 2040053) (lf 2040053))) (node (node (lf 83417800140907063963435012) (lf 117656804900950) (lf 7674728330355460833316) (lf 83417800140907063963435012)) (node (lf 65424633159703) (lf 9150449850652492824628) (lf 65424633159703) (lf 65424633159703)) (node (lf 136353804779672) (lf 136353804124246) (lf 136353804779672) (lf 136353804779672)) (node (lf 3178761) (lf 6124985639985762959368) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 117657945423896) (lf 999913478834339920) (lf 18143888236557)) (node (lf 12886466742) (lf 119858981978166) (lf 12886466742) (lf 12886466742)) (node (lf 15772442819) (lf 1117018060370149476) (lf 15772442819) (lf 15772442819)) (node (lf 3424585) (lf 7010429357724455305228) (lf 3424585) (lf 3424585))) (node (node (lf 11611185315) (lf 8412616103305648078876) (lf 11611185315) (lf 11611185315)) (node (lf 118211393151171) (lf 1035945568885194810) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906726117) (lf 1130500273559961622) (lf 15906726117) (lf 15906726117)) (node (lf 810731504870522904) (lf 828752501322055700) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 1204359) (lf 83572212875288) (lf 882806691967041556) (lf 1204359)) (node (lf 15503646887) (lf 10470015004) (lf 15503646887) (lf 15503646887)) (node (lf 14027399367) (lf 128651317035066) (lf 14027399367) (lf 14027399367)) (node (lf 1080995317913796814) (lf 1130525562596212762) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 6346382602072256233604) (lf 131950724382778) (lf 855785094605422618) (lf 6346382602072256233604)) (node (lf 1450033) (lf 136350985551916) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 9150566955237920948296) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1117028512710705334) (lf 1103512762401538096) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1252047977019793426) (lf 136348771008632) (lf 7305793449980110340134) (lf 1252047977019793426)) (node (lf 9076653868811560468630) (lf 12080627764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 745501) (lf 128658296356966) (lf 745501) (lf 745501)) (node (lf 3162395) (lf 7231844327605877866504) (lf 3162395) (lf 3162395))) (node (node (lf 846763051944411276) (lf 9150638986443679940632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197695649) (lf 9150620988537844842550) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007367) (lf 1130494775062216712) (lf 15504007367) (lf 15504007367)) (node (lf 3342687) (lf 828753600296828940) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483134469) (lf 1116978478555529244) (lf 6051252714582900473878) (lf 2483134469)) (node (lf 1515685) (lf 9150666010240467468316) (lf 1515685) (lf 1515685)) (node (lf 58829979607107) (lf 1116998268757835840) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507191877809) (lf 1130500274499485732) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456905) (lf 1105996) (lf 8191102054232423186464) (lf 11879456905)) (node (lf 1466419) (lf 9150638997438796218412) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 15704342604) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105581) (lf 1103490773108179006) (lf 2105581) (lf 2105581))) (node (node (lf 1261025489527685140) (lf 810731504266543128) (lf 855785096081817648) (lf 1261025489527685140)) (node (lf 12953526425) (lf 981884780365168694) (lf 12953526425) (lf 12953526425)) (node (lf 1008928926708973774) (lf 8855446081551400173658) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375413) (lf 7231916385199915925512) (lf 3375413) (lf 3375413))) (node (node (lf 123708011454617) (lf 7084369465202851627036) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235326147) (lf 1080969471201902650) (lf 15235326147) (lf 15235326147)) (node (lf 1974503) (lf 1130484879725854732) (lf 1974503) (lf 1974503)) (node (lf 3375473) (lf 7231979437793722482700) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122439) (lf 819754097556504628) (lf 8191120063133374562326) (lf 1122439)) (node (lf 128654337392778) (lf 9150404810258172526636) (lf 128654337392778) (lf 128654337392778)) (node (lf 5167996997) (lf 9150593972437638709312) (lf 5167996997) (lf 5167996997)) (node (lf 2007219) (lf 1130512369261789222) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 15301959780) (lf 7305658340891777351716) (lf 14161191059)) (node (lf 103915996995733) (lf 1035926877187293236) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950551) (lf 1080987063388209228) (lf 16711950551) (lf 16711950551)) (node (lf 17248821441) (lf 1130517869235929162) (lf 17248821441) (lf 17248821441))) (node (node (lf 6789122479188201341064) (lf 1053925882802421784) (lf 936853188446388286) (lf 6789122479188201341064)) (node (lf 12684992669) (lf 9150449851752004452406) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564843680) (lf 8855491120846208843872) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440961) (lf 7453367386077380771848) (lf 3440961) (lf 3440961))) (node (node (lf 15235113123) (lf 7379562406379015110684) (lf 15235113123) (lf 15235113123)) (node (lf 125357547602052) (lf 8456339514) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407546245323) (lf 1103478675661520916) (lf 131407546245323) (lf 131407546245323)) (node (lf 3187075) (lf 828747003763834900) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7379382255801213173892) (lf 963870384875814966) (lf 8191246163922941165590) (lf 7379382255801213173892)) (node (lf 6936768500368374268044) (lf 9150449846254446313516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 13422395464) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523817079) (lf 1130517867088445482) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516339626131) (lf 1117012563684425818) (lf 828755801064947750) (lf 99516339626131)) (node (lf 11437512780695877238806) (lf 8043681235024925491252) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087627) (lf 126458467762266) (lf 6376087627) (lf 6376087627)) (node (lf 3293449) (lf 7305577260705321746440) (lf 3293449) (lf 3293449))) (node (node (lf 1946378253) (lf 128653061865496) (lf 7674737351848366751806) (lf 1946378253)) (node (lf 1564854) (lf 128655075131446) (lf 1564854) (lf 1564854)) (node (lf 195719848542276) (lf 9150666050922397696102) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195211) (lf 7674521151578461880332) (lf 3195211) (lf 3195211))) (node (node (lf 125906229436579) (lf 10469605404) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 1053962166686400570) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 1103489670912180246) (lf 15906676909) (lf 15906676909)) (node (lf 83572212318232) (lf 6272640663966070390804) (lf 83572212318232) (lf 83572212318232)))))) (node (node (node (node (node (lf 548869) (lf 10201686040) (lf 8191102047635353419796) (lf 548869)) (node (lf 15369412773) (lf 1080949679992700956) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453701) (lf 1117015860944044090) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574823) (lf 1130493676758532122) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155085) (lf 1053942377691824182) (lf 828750302701420570) (lf 1155085)) (node (lf 8707709976289488437388) (lf 11543347244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 117661166649416) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800663) (lf 1103486374122078256) (lf 8523800663) (lf 8523800663))) (node (node (lf 6641530511650192507012) (lf 1080989264223535204) (lf 7453277330577507614758) (lf 6641530511650192507012)) (node (lf 135802505339063) (lf 981883680853688372) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 125359358771296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 6124994647185017716744) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 8265105198911463276568) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047604256) (lf 8412697182392592056374) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789637) (lf 1117021358905032810) (lf 15369789637) (lf 15369789637)) (node (lf 3244369) (lf 6493947545257412608012) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 85771235573788) (lf 1071957876316946452) (lf 1597579)) (node (lf 1368229) (lf 981870489130188828) (lf 1368229) (lf 1368229)) (node (lf 14027399365) (lf 109964048269376) (lf 14027399365) (lf 14027399365)) (node (lf 62129856716849) (lf 1103478676466827296) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 12886040640) (lf 1071957876719599642) (lf 1187979)) (node (lf 1369155863667154988) (lf 8855419034664868462636) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1728595) (lf 8855473093253559795784) (lf 1728595) (lf 1728595)) (node (lf 3080313) (lf 134703463465030) (lf 3080313) (lf 3080313))) (node (node (lf 118209782145171) (lf 702645113209454616) (lf 8191246172719034187814) (lf 118209782145171)) (node (lf 12953526455) (lf 981883683269722164) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 136355146301546) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 6494001586253917896712) (lf 3178785) (lf 3178785))) (node (node (lf 1297071879269613592) (lf 8486276978811053899804) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 9445602264933595480224) (lf 1080963974583681078) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15503777959) (lf 138001058430984) (lf 15503777959) (lf 15503777959)) (node (lf 3457381) (lf 828755799320117260) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9463472261) (lf 900814492802809900) (lf 7674566193072293806102) (lf 9463472261)) (node (lf 1515657) (lf 8043591158634331406380) (lf 1515657) (lf 1515657)) (node (lf 129206509461699) (lf 125357211287616) (lf 129206509461699) (lf 129206509461699)) (node (lf 141303419117745) (lf 1103490771363348516) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7674638256168252833928) (lf 123154362794060) (lf 909828290536620064) (lf 7674638256168252833928)) (node (lf 12148170915) (lf 7379517383576880857140) (lf 12148170915) (lf 12148170915)) (node (lf 14430134471) (lf 1008923970718318668) (lf 14430134471) (lf 14430134471)) (node (lf 1153058959936815292) (lf 1130525565012131902) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 88520954929289) (lf 7896026202248525037592) (lf 1071957878195994672) (lf 88520954929289)) (node (lf 34638576050203) (lf 1116992771199549494) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 8855473103149164445786) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 855785093397463048) (lf 3359031) (lf 3359031))) (node (node (lf 1008911880453062800) (lf 819740902544556060) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235375299) (lf 1008916274136809530) (lf 15235375299) (lf 15235375299)) (node (lf 1876169) (lf 1130496974353940492) (lf 1876169) (lf 1876169)) (node (lf 3359091) (lf 6272568606372032331796) (lf 3359091) (lf 3359091)))) (node (node (node (lf 145137145552900) (lf 1026919680415924276) (lf 882806692101259286) (lf 145137145552900)) (node (lf 26941055082509) (lf 981879282807029804) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 9150611986836148224064) (lf 5436448781) (lf 5436448781)) (node (lf 2056419) (lf 1103503965637296166) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 16644104312) (lf 855785095276511268) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 7379562419573154644020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950537) (lf 1117021358502264908) (lf 16711950537) (lf 16711950537)) (node (lf 3260675) (lf 1130534363252768862) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 8265006119719660945432) (lf 936856486981271620) (lf 120407060603027)) (node (lf 4362592311) (lf 900819989488533558) (lf 4362592311) (lf 4362592311)) (node (lf 6913024035) (lf 8855473108646722584676) (lf 6913024035) (lf 6913024035)) (node (lf 3227973) (lf 5534689831825006821388) (lf 3227973) (lf 3227973))) (node (node (lf 55528894275619) (lf 8265006121918684200988) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687883331) (lf 15435874362) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411765419) (lf 1103489670777962516) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408255) (lf 828750302298767380) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1161964990027153412) (lf 1035911486239457304) (lf 7305676346494193844244) (lf 1161964990027153412)) (node (lf 125906229436549) (lf 119857237147676) (lf 125906229436549) (lf 125906229436549)) (node (lf 1477224663142154308) (lf 125352782102586) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7449960551) (lf 1103478676064174106) (lf 7449960551) (lf 7449960551))) (node (node (lf 1207006484530044932) (lf 1105978) (lf 6493992588950267789338) (lf 1207006484530044932)) (node (lf 909361) (lf 117659287601196) (lf 909361) (lf 909361)) (node (lf 1513271053890756680) (lf 126457259802696) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7986667575) (lf 1130512369932877872) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 1080990363466727526) (lf 909828290939273254) (lf 810733704834072708)) (node (lf 105015642742935) (lf 119858847760436) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868874) (lf 136354475212896) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277077) (lf 7305586267904576503816) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 8265123213309972791320) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421857) (lf 8634085132875273601078) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003074083391570215076) (lf 1130484879457419272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342675) (lf 6051252709085342334988) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7158066364012550996100) (lf 963856091493089308) (lf 8191237155624174780436) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 9150593952646429409308) (lf 12416508041) (lf 12416508041)) (node (lf 13490495625) (lf 900825487046672448) (lf 13490495625) (lf 13490495625)) (node (lf 202317723467824) (lf 1130512368859136032) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695879) (lf 963880280480464968) (lf 7231862355198526914592) (lf 1695879)) (node (lf 106114751766673) (lf 8634103141776224976940) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 1080973870188331080) (lf 14698602707) (lf 14698602707)) (node (lf 2039993) (lf 134704134553680) (lf 2039993) (lf 2039993))) (node (node (lf 963870386017198214) (lf 7895981166252251250712) (lf 7453277332776530870314) (lf 963870386017198214)) (node (lf 16711622839) (lf 1053941277307781172) (lf 16711622839) (lf 16711622839)) (node (lf 1576312652513886294) (lf 16644030584) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3326241) (lf 7305658325498614562824) (lf 3326241) (lf 3326241))) (node (node (lf 10625756967207516209176) (lf 7084360458003596869660) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4765294659) (lf 12885426234) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1103490769484300296) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424615) (lf 7231916387398939181068) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000375941) (lf 981879286095626284) (lf 7674584207470803320854) (lf 10000375941)) (node (lf 7181017131) (lf 810742499382820908) (lf 7181017131) (lf 7181017131)) (node (lf 1053955576127045770) (lf 136352327729216) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 811091) (lf 1130500274633703462) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 136348770959436) (lf 7231979448788838760480) (lf 5570207763)) (node (lf 819754100241744018) (lf 8633895980591412068404) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14967038103) (lf 1026940568519524428) (lf 14967038103) (lf 14967038103)) (node (lf 1720444884563509310) (lf 1103503967650562116) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12416393367) (lf 9150404799263056248856) (lf 7305793455477668479024) (lf 12416393367)) (node (lf 1414162721943142426) (lf 7896071254737473241142) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321425) (lf 9150666044325327929434) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 936849886690279432) (lf 3391803) (lf 3391803))) (node (node (lf 2885984291) (lf 10469457948) (lf 2885984291) (lf 2885984291)) (node (lf 11953832472922519257092) (lf 622650) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117024664420122824) (lf 1130507969470382092) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3375481) (lf 7305586274501646270484) (lf 3375481) (lf 3375481)))) (node (node (node (lf 145140366901257) (lf 100064618299446) (lf 1071957876451164182) (lf 145140366901257)) (node (lf 130304007577771) (lf 1116987273641410604) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 9150620994035402981440) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 1103478677137915946) (lf 1859763) (lf 1859763))) (node (node (lf 29138736029715) (lf 1035945571099918422) (lf 7231979450987862016036) (lf 29138736029715)) (node (lf 9002857885867424645268) (lf 8486367063997741006900) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354475983048) (lf 126458199326806) (lf 136354475983048) (lf 136354475983048)) (node (lf 3514795) (lf 6124949611188743929864) (lf 3514795) (lf 3514795))) (node (node (lf 119857170497674) (lf 8633977029991542095896) (lf 999907981276201030) (lf 119857170497674)) (node (lf 69823216705591) (lf 1116992771199696950) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772475619) (lf 1053967665586847844) (lf 15772475619) (lf 15772475619)) (node (lf 3260743) (lf 6272559594774731063308) (lf 3260743) (lf 3260743))) (node (node (lf 10773132750418740527108) (lf 109961632350236) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468229559387742274) (lf 1032250) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 9224435015574619766954) (lf 1130494776001740822) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 702645113813434392) (lf 7674566191972782178324) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 1335429) (lf 1080947482781679640) (lf 7305703368091958116372) (lf 1335429)) (node (lf 1324114369164140578) (lf 128653330300956) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13490512069) (lf 126452293746746) (lf 13490512069) (lf 13490512069)) (node (lf 132507192090831) (lf 1130512368456482842) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 95117487743109) (lf 123154631229498) (lf 8191102050933888303130) (lf 95117487743109)) (node (lf 516135) (lf 126455380754476) (lf 516135) (lf 516135)) (node (lf 123709085524113) (lf 13422805064) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 1130517867491098672) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830433718291) (lf 128652189614186) (lf 7231979452087373643814) (lf 47830433718291)) (node (lf 9076653869361651925142) (lf 128654940913716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 131956697071716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 6125039683181291503624) (lf 3277079) (lf 3277079))) (node (node (lf 720662262378037388) (lf 1026904286380720152) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197744801) (lf 9150611981338590085174) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012121219110) (lf 1130491476527284232) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211615) (lf 7305631306099873546252) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483101701) (lf 1035913685531148316) (lf 6272586621870053474326) (lf 2483101701)) (node (lf 11879620745) (lf 8855473069064303984668) (lf 11879620745) (lf 11879620745)) (node (lf 1646729) (lf 1008911876090331200) (lf 1646729) (lf 1646729)) (node (lf 17248952559) (lf 1103475378200330276) (lf 17248952559) (lf 17248952559))) (node (node (lf 11879456909) (lf 1080973870792310856) (lf 7305658338692754096160) (lf 11879456909)) (node (lf 16174686353) (lf 9150620983040286703660) (lf 16174686353) (lf 16174686353)) (node (lf 14698569875) (lf 15033172044) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 134706147819630) (lf 2056429) (lf 2056429))) (node (node (lf 13745439023113) (lf 98966247473176) (lf 7231979454286396899370) (lf 13745439023113)) (node (lf 12416622745) (lf 100060658876470) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195727) (lf 1035945570495938646) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 6494019600652427411464) (lf 3391789) (lf 3391789))) (node (node (lf 123705863938193) (lf 8264952078723155656732) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 1026926274868150330) (lf 13356277955) (lf 13356277955)) (node (lf 1892581) (lf 1130525561388253192) (lf 1892581) (lf 1892581)) (node (lf 3441003) (lf 909828289194442764) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 1080958477897957420) (lf 7674593214670058078230) (lf 13221666949)) (node (lf 94569476931722) (lf 100067101294636) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921925) (lf 8412697187890150195264) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 1130507971215212582) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 15033491552) (lf 8781532972581023940640) (lf 10134659219)) (node (lf 169328347742228) (lf 98961147248692) (lf 169328347742228) (lf 169328347742228)) (node (lf 118211661586583) (lf 119855223881804) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018049) (lf 1130517868967493702) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416393365) (lf 10201022488) (lf 882809992917844030) (lf 12416393365)) (node (lf 12953559197) (lf 8486367065097252634678) (lf 12953559197) (lf 12953559197)) (node (lf 17248821457) (lf 1026943868799320160) (lf 17248821457) (lf 17248821457)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 1080949679992553500) (lf 11476983971) (lf 11476983971)) (node (lf 109964384813188) (lf 126450682921018) (lf 109964384813188) (lf 109964384813188)) (node (lf 1630363545429098538) (lf 1103472078591655956) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473785) (lf 6125012668180596998164) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10268844169) (lf 100064886882358) (lf 8191237156723686408214) (lf 10268844169)) (node (lf 97318390243469) (lf 8043645201829859950636) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 9150666030031676768320) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 1130507971483648042) (lf 2007269) (lf 2007269))) (node (node (lf 10182728842672787832836) (lf 1008926172627337306) (lf 7674737337554715590692) (lf 10182728842672787832836)) (node (lf 11437260579116744491030) (lf 864790092957876276) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1117015867253129368) (lf 14362329174) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3211529) (lf 6493920521460625080328) (lf 3211529) (lf 3211529))) (node (node (lf 2214830107) (lf 119856968712216) (lf 1071971072872398928) (lf 2214830107)) (node (lf 12886466742) (lf 123157516910646) (lf 12886466742) (lf 12886466742)) (node (lf 15772442787) (lf 8855491124144743727206) (lf 15772442787) (lf 15772442787)) (node (lf 3457353) (lf 5682272791614206427148) (lf 3457353) (lf 3457353))) (node (node (lf 12148056227) (lf 8486403079600620503068) (lf 12148056227) (lf 12148056227)) (node (lf 127008023044291) (lf 117656200593466) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906726061) (lf 134702523662358) (lf 15906726061) (lf 15906726061)) (node (lf 810731505138958360) (lf 7010501419716539875348) (lf 810731505138958360) (lf 810731505138958360))))) (node (node (node (node (lf 1335431) (lf 774704907143184412) (lf 891813891221798932) (lf 1335431)) (node (lf 1035927981061849222) (lf 8043744272225569259548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399367) (lf 1117024657037197370) (lf 14027399367) (lf 14027399367)) (node (lf 131957436268750) (lf 1130534358689366042) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 702640716170477700) (lf 136348502523962) (lf 882806692369694746) (lf 702640716170477700)) (node (lf 4362477613) (lf 11543756844) (lf 4362477613) (lf 4362477613)) (node (lf 1080978823360086160) (lf 981894678385999944) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2039929) (lf 1130534360165761072) (lf 2039929) (lf 2039929))) (node (node (lf 1252047979033067543) (lf 702645108646051864) (lf 7674728331454972461094) (lf 1252047979033067543)) (node (lf 106115288719541) (lf 8265123228703135580212) (lf 106115288719541) (lf 106115288719541)) (node (lf 794701) (lf 131956831289446) (lf 794701) (lf 794701)) (node (lf 3195163) (lf 7305631303900850290696) (lf 3195163) (lf 3195163))) (node (node (lf 846764701413179532) (lf 9150666008041444212760) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197630113) (lf 1035927978309894198) (lf 141300197630113) (lf 141300197630113)) (node (lf 16577847527) (lf 1130496974085505032) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 7231871351402665394188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 1116978478823964700) (lf 6125039690877872898070) (lf 4630618117)) (node (lf 1351817) (lf 1080949680932519964) (lf 1351817) (lf 1351817)) (node (lf 1486237360156401730) (lf 105561572606016) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 16175177937) (lf 134702523777060) (lf 16175177937) (lf 16175177937))) (node (node (lf 14026940553) (lf 1138764) (lf 8781397864592202580000) (lf 14026940553)) (node (lf 3691421747) (lf 1053936879261270060) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 16107044940) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105533) (lf 1130512370872401982) (lf 2105533) (lf 2105533))) (node (node (lf 88520954929301) (lf 819738698957897752) (lf 882806693846089776) (lf 88520954929301)) (node (lf 16711688377) (lf 1026920777309962294) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373654) (lf 1008926171754922074) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391797) (lf 7305703361494888349704) (lf 3391797) (lf 3391797))) (node (node (lf 123708011454609) (lf 819740899189112860) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 1116998268757737530) (lf 13624729795) (lf 13624729795)) (node (lf 2040039) (lf 1103472078054785036) (lf 2040039) (lf 2040039)) (node (lf 3408241) (lf 7674728317161321299980) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 98965375107124) (lf 828759098526138390) (lf 1237127)) (node (lf 1417261) (lf 819749698637578284) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1008911878103760960) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 1103492970520854566) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 15436144742) (lf 828755800930730020) (lf 10403111059)) (node (lf 99517816152213) (lf 1053941275965210676) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255833) (lf 1117015860944044108) (lf 15101255833) (lf 15101255833)) (node (lf 1157561459784024256) (lf 1130525565817438282) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1269787) (lf 1080947480969297944) (lf 999903583229689918) (lf 1269787)) (node (lf 864795044384964764) (lf 864791192469504054) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1859683) (lf 1053965466563592288) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 7674728314962298044424) (lf 3473729) (lf 3473729))) (node (node (lf 8338730055520019054755) (lf 864776895462899740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125357748953220) (lf 14362001466) (lf 125357748953220) (lf 125357748953220)) (node (lf 130307900334283) (lf 1130500273425743892) (lf 130307900334283) (lf 130307900334283)) (node (lf 3219847) (lf 7010456383720266088468) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155211) (lf 981884783653765174) (lf 6051252716781923729434) (lf 1155211)) (node (lf 8707709976289488486564) (lf 864785694911365164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 963880277192048712) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 1130525563669954602) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657349) (lf 119856096591962) (lf 7453250308979743342630) (lf 86321931657349)) (node (lf 11437512784544503480342) (lf 8265042163909842763828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6376087579) (lf 128657491050586) (lf 6376087579) (lf 6376087579)) (node (lf 3326217) (lf 7674512142180183867400) (lf 3326217) (lf 3326217))) (node (node (lf 18143888187405) (lf 131951596797976) (lf 8191246189211708604484) (lf 18143888187405)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 1080990362862747750) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244363) (lf 5903651734897633214476) (lf 3244363) (lf 3244363))) (node (node (lf 12148121765) (lf 963856087936237596) (lf 12148121765) (lf 12148121765)) (node (lf 8486466154191170060422) (lf 1080983764853276730) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080994218402152620) (lf 1103490770423824406) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 900803497418096664) (lf 828753600833699860) (lf 900803497418096664) (lf 900803497418096664)))))) (node (node (node (node (node (lf 286739) (lf 963853892201398296) (lf 6494019607249497178132) (lf 286739)) (node (lf 15369281669) (lf 1116978477548535836) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 123153758814266) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211047) (lf 1103473178505953306) (lf 7584211047) (lf 7584211047))) (node (node (lf 42334217805837) (lf 1116992772206690358) (lf 7010483408616565243930) (lf 42334217805837)) (node (lf 401451) (lf 1008900880974053420) (lf 401451) (lf 401451)) (node (lf 1513262256791060552) (lf 119860189937736) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8523800631) (lf 1130507971886301232) (lf 8523800631) (lf 8523800631))) (node (node (lf 702645114753925252) (lf 1117018061242564708) (lf 855785095410728998) (lf 702645114753925252)) (node (lf 101717107859607) (lf 1008905279020564532) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 126458870415456) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 6493929528659879837704) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 8412679151501408124952) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 8634058111277509328950) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909316706469) (lf 1117024657439916144) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260753) (lf 828747003226963980) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335443) (lf 85770967285788) (lf 7231979442191768993812) (lf 1335443)) (node (lf 12416589991) (lf 8412724189696705167388) (lf 12416589991) (lf 12416589991)) (node (lf 14027399365) (lf 8265042170506912530496) (lf 14027399365) (lf 14027399365)) (node (lf 202317723713616) (lf 134702523744288) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187975) (lf 109960491532360) (lf 7231979445490303877146) (lf 1187975)) (node (lf 12953460909) (lf 8412724198492798189612) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 1035937873914544200) (lf 5839151171) (lf 5839151171)) (node (lf 2040055) (lf 138001998348358) (lf 2040055) (lf 2040055))) (node (node (lf 819738705199775878) (lf 6715389545532692463640) (lf 8191264187117543702566) (lf 819738705199775878)) (node (lf 106115288719513) (lf 1026919679543509044) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825498701915) (lf 15704506474) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 828753600028393480) (lf 3211553) (lf 3211553))) (node (node (lf 1297089471455658008) (lf 9150359765465805717532) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 9445602264933327044768) (lf 1116992771602710582) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526599) (lf 1130507969201946632) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539301) (lf 7674611223571009454092) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000343173) (lf 94567060308012) (lf 6125057705276382412822) (lf 10000343173)) (node (lf 828759099600830600) (lf 8486313016404165951532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314800843) (lf 126456722931776) (lf 129207314800843) (lf 129207314800843)) (node (lf 9445818464107209818288) (lf 1103475378334548006) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1204243) (lf 128652189450316) (lf 936849888300892192) (lf 1204243)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 14430134423) (lf 1035945568885194828) (lf 14430134423) (lf 14430134423)) (node (lf 69826438225983) (lf 1130534361105285182) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349911) (lf 8412535036313332006936) (lf 7231979457584931782704) (lf 101715631349911)) (node (lf 1414164371814629418) (lf 7379562420672666271798) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338081) (lf 1035947769519194202) (lf 6510338081) (lf 6510338081)) (node (lf 3424567) (lf 882806691161735176) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880453030032) (lf 864776894657544220) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8338874188302428700867) (lf 1035937872303685690) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040049) (lf 1103478675124649996) (lf 2040049) (lf 2040049)) (node (lf 3391859) (lf 828744804740546580) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1188989885655097348) (lf 1053941278180196404) (lf 891813891356016662) (lf 1188989885655097348)) (node (lf 1351106279510458404) (lf 1026915279751823404) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 1026926276613275712) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 1130525563401519142) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 16644137080) (lf 882806693040783396) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 864790089602433076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101141145) (lf 1117024657037197388) (lf 15101141145) (lf 15101141145)) (node (lf 3326211) (lf 5534653800828964536328) (lf 3326211) (lf 3326211))) (node (node (lf 85772310036618) (lf 864774699795087384) (lf 999906881764573252) (lf 85772310036618)) (node (lf 69823350956087) (lf 12214435894) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772459235) (lf 1035953267077333092) (lf 15772459235) (lf 15772459235)) (node (lf 3162439) (lf 5682263784414951669772) (lf 3162439) (lf 3162439))) (node (node (lf 55528894341157) (lf 9150449837458353291292) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468220762355195970) (lf 15704342586) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9224444023324234498250) (lf 1130488178931875862) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3441023) (lf 7010483405318030360596) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 1035911486507892760) (lf 828759098391920660) (lf 1106053)) (node (lf 8412526040113556504708) (lf 123155772080156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477220814650114056) (lf 1053968763756265530) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8523735147) (lf 1130500273828397082) (lf 8523735147) (lf 8523735147))) (node (node (lf 1207006484530167821) (lf 1138746) (lf 6272640667264605274138) (lf 1207006484530167821)) (node (lf 352295) (lf 119858310889516) (lf 352295) (lf 352295)) (node (lf 123709085573321) (lf 128656283091016) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130791) (lf 1103492971191943216) (lf 16712130791) (lf 16712130791))) (node (node (lf 810733705035423876) (lf 1117019160754192486) (lf 936849888703545382) (lf 810733705035423876)) (node (lf 135802505322647) (lf 123157382692916) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331868826) (lf 15033417824) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162391) (lf 7674521149379438624776) (lf 3162391) (lf 3162391))) (node (node (lf 103914654638229) (lf 981868290106933272) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691389105) (lf 8855446061760190873654) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 1103464381204840456) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 6272613637970259607564) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 981870490002604060) (lf 7674737328758622568468) (lf 1089541)) (node (lf 1515687) (lf 1008892086894460956) (lf 1515687) (lf 1515687)) (node (lf 13490495625) (lf 12885524544) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 1130514567882424352) (lf 16175194349) (lf 16175194349))) (node (node (lf 113259362467974) (lf 1026930675263766600) (lf 6494001599448057430048) (lf 113259362467974)) (node (lf 132504104607917) (lf 9150611975841031946284) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134467) (lf 1117002667207360584) (lf 14430134467) (lf 14430134467)) (node (lf 2056427) (lf 138002669437008) (lf 2056427) (lf 2056427))) (node (node (lf 963870385950048390) (lf 9150359763266782461976) (lf 909828291207708714) (lf 963870385950048390)) (node (lf 12953526453) (lf 1080962875072053300) (lf 12953526453) (lf 12953526453)) (node (lf 1576329145255452762) (lf 8265123247394833252438) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3195173) (lf 7453232278088559411208) (lf 3195173) (lf 3195173))) (node (node (lf 106113677893785) (lf 7379508363183486566428) (lf 106113677893785) (lf 106113677893785)) (node (lf 5033730115) (lf 963875879145439290) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 1130514566271811592) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 855785093665898508) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 1008900883591462956) (lf 828753600967917590) (lf 11074117765)) (node (lf 58827831877675) (lf 819749694074175532) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173398212746) (lf 12885934144) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 811059) (lf 134702523793446) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 14362402902) (lf 7305793446681575456800) (lf 1812127763)) (node (lf 1482805) (lf 9150404814656219037748) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 1035947767908483148) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884026638398) (lf 1103512763743715396) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88520954912905) (lf 819738703521300504) (lf 7674728336952530599984) (lf 88520954912905)) (node (lf 11584834533905444192282) (lf 8043645207327418089526) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 17248821471) (lf 1080983765792981082) (lf 17248821471) (lf 17248821471)) (node (lf 3440955) (lf 999900281473581064) (lf 3440955) (lf 3440955))) (node (node (lf 11476967587) (lf 1008892084880883740) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 117653516156986) (lf 125907571876035) (lf 125907571876035)) (node (lf 1925227) (lf 1130514566540247052) (lf 1925227) (lf 1925227)) (node (lf 3408249) (lf 7674521155976508391444) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9731907717) (lf 100064886734902) (lf 7305766419586253045782) (lf 9731907717)) (node (lf 103915460059301) (lf 94566456180780) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 1035933475868033088) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 1130500274902138922) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 1080981567373705302) (lf 8781505953182282924068) (lf 29139004497941)) (node (lf 1499191) (lf 8633941016587685855284) (lf 1499191) (lf 1499191)) (node (lf 123159665246360) (lf 128657222615126) (lf 123159665246360) (lf 123159665246360)) (node (lf 3547567) (lf 6493884492663606050824) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 900803496814116888) (lf 1071965575314260038) (lf 1286173)) (node (lf 8523341883) (lf 100064014467126) (lf 8523341883) (lf 8523341883)) (node (lf 15504007363) (lf 9150666049822886068324) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 6493920523659648335884) (lf 3293511) (lf 3293511))) (node (node (lf 10773348923200854310916) (lf 8043681221830785957916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497987) (lf 981902372551442490) (lf 118210990497987) (lf 118210990497987)) (node (lf 9224444022773874507946) (lf 1130496975025029142) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 702645114081869848) (lf 6272631656766815633428) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 1597573) (lf 1116976279532273688) (lf 7674638249566820237332) (lf 1597573)) (node (lf 12282290339) (lf 131951865233436) (lf 12282290339) (lf 12282290339)) (node (lf 13490512069) (lf 1080992560946430010) (lf 13490512069) (lf 13490512069)) (node (lf 131407411994831) (lf 1130514567479771162) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 95118293082253) (lf 128651921014842) (lf 6494019610548032061466) (lf 95118293082253)) (node (lf 909351) (lf 128654404042796) (lf 909351) (lf 909351)) (node (lf 132506252353681) (lf 8486466154184659615816) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781943) (lf 1103503966308384816) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 1117024658312331376) (lf 7305766428382346068006) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 131953475846196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794715) (lf 136354743648356) (lf 794715) (lf 794715)) (node (lf 3326231) (lf 6493974564656153624584) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413228692) (lf 9150620972045170425880) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557105825) (lf 1026920779055136822) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400238163494748198) (lf 1130493675550572552) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244383) (lf 828752500785184780) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630585349) (lf 1053928084040663068) (lf 7231817313704694988822) (lf 4630585349)) (node (lf 1450149) (lf 1035913684658733084) (lf 1450149) (lf 1450149)) (node (lf 1663051) (lf 1035933474257207360) (lf 1663051) (lf 1663051)) (node (lf 16175194321) (lf 1130496975964553252) (lf 16175194321) (lf 16175194321))) (node (node (lf 14026940557) (lf 1117002667811340360) (lf 7453232291282698944544) (lf 14026940557)) (node (lf 132504104607889) (lf 1035922480751755308) (lf 132504104607889) (lf 132504104607889)) (node (lf 981902380672499858) (lf 15301640268) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056381) (lf 138004682702958) (lf 2056381) (lf 2056381))) (node (node (lf 18143619768329) (lf 8486313005409049673752) (lf 7453340383171314171946) (lf 18143619768329)) (node (lf 16711622837) (lf 12214288438) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162959) (lf 8412724223781565628506) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440941) (lf 828759097586614280) (lf 3440941) (lf 3440941))) (node (node (lf 123708011454621) (lf 810733703289798684) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 1035933474257109050) (lf 13624713411) (lf 13624713411)) (node (lf 16712081639) (lf 1103512759717183496) (lf 16712081639) (lf 16712081639)) (node (lf 3457387) (lf 936849886958714892) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 1116987274648551468) (lf 828755799991205910) (lf 13221798021)) (node (lf 128654404575370) (lf 8486322023603420708908) (lf 128654404575370) (lf 128654404575370)) (node (lf 5436448843) (lf 8855419045659984740416) (lf 5436448843) (lf 5436448843)) (node (lf 2007267) (lf 1103489671985922086) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 15033524320) (lf 7674737335355692335136) (lf 10403094675)) (node (lf 101716973740181) (lf 12080070708) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1026943867054456908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952545) (lf 1103503967784779846) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805780617) (lf 981868287690752024) (lf 891817192172601406) (lf 10805780617)) (node (lf 12685058221) (lf 8633941017687197483062) (lf 12685058221) (lf 12685058221)) (node (lf 15101206689) (lf 8855473106447699329120) (lf 15101206689) (lf 15101206689)) (node (lf 3375425) (lf 7674701293364533772296) (lf 3375425) (lf 3375425))) (node (node (lf 15235080355) (lf 1116978477548388380) (lf 15235080355) (lf 15235080355)) (node (lf 1026930679425286276) (lf 128649974612026) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630361895557480490) (lf 1103473178103300116) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506553) (lf 6272586620770541846548) (lf 3506553) (lf 3506553)))) (node (node (node (lf 110511187435657) (lf 12214919222) (lf 8781532967083465801750) (lf 110511187435657)) (node (lf 130304007577765) (lf 8412580083304722071596) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 1080969472141819968) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 1130512369530224682) (lf 2007221) (lf 2007221))) (node (node (lf 86321931657363) (lf 1035947770391609434) (lf 8191246171619522560036) (lf 86321931657363)) (node (lf 11437512784544503578662) (lf 900818886621462580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354475868312) (lf 123159932829786) (lf 136354475868312) (lf 136354475868312)) (node (lf 3227913) (lf 828743704423596040) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 125354526933016) (lf 7305793463174249873470) (lf 15944730714125)) (node (lf 1573055) (lf 125356540198966) (lf 1573055) (lf 1573055)) (node (lf 8634112179769926238370) (lf 9150639029324633423974) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490121) (lf 828744804203675660) (lf 3490121) (lf 3490121))) (node (node (lf 15369281699) (lf 9150485866255372320796) (lf 15369281699) (lf 15369281699)) (node (lf 127008023109831) (lf 1008926169741606970) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 138001058545686) (lf 16175177957) (lf 16175177957)) (node (lf 819738704125280280) (lf 7305649324896429572116) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 1597575) (lf 810733704162213916) (lf 909828289731313684) (lf 1597575)) (node (lf 11879637157) (lf 8412679153700431380508) (lf 11879637157) (lf 11879637157)) (node (lf 114912455614601) (lf 131949851967546) (lf 114912455614601) (lf 114912455614601)) (node (lf 131957436235982) (lf 1103473178908606496) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 774698310208405636) (lf 136348770959418) (lf 891813891624452122) (lf 774698310208405636)) (node (lf 7583703085) (lf 8265123224305089069100) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898670224) (lf 8634103157169387765832) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 25233924214) (lf 134702926594110) (lf 25233924214) (lf 25233924214))) (node (node (lf 1252047979033059346) (lf 7084252369413516525592) (lf 8191237165519779430438) (lf 1252047979033059346)) (node (lf 12416639157) (lf 8412697181293080428596) (lf 12416639157) (lf 12416639157)) (node (lf 794653) (lf 136354877866086) (lf 794653) (lf 794653)) (node (lf 3244315) (lf 7674566185375712411656) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 1116976278928293912) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 9150639002936354357302) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911047) (lf 1103478674856214536) (lf 16040911047) (lf 16040911047)) (node (lf 3375461) (lf 7305658327697637818380) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483200005) (lf 85771236130844) (lf 6493974572352735019030) (lf 2483200005)) (node (lf 12416589961) (lf 810742494819418156) (lf 12416589961) (lf 12416589961)) (node (lf 1486246156249423938) (lf 117660629778496) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 132507057660081) (lf 138001058660388) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879587985) (lf 117656804573260) (lf 855785095008075808) (lf 11879587985)) (node (lf 3959857203) (lf 9150666019036560490540) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856248672278) (lf 16643981388) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007277) (lf 1130514569895690302) (lf 2007277) (lf 2007277))) (node (node (lf 84122774184073) (lf 7084369463003828371480) (lf 891813893100847152) (lf 84122774184073)) (node (lf 16711622809) (lf 1035927976698921014) (lf 16711622809) (lf 16711622809)) (node (lf 123160269373646) (lf 8634103167064992415834) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424565) (lf 7453277314084833198088) (lf 3424565) (lf 3424565))) (node (node (lf 864779649611399312) (lf 100066027552796) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14161600707) (lf 105561572507706) (lf 14161600707) (lf 14161600707)) (node (lf 1892553) (lf 1130493675819008012) (lf 1892553) (lf 1892553)) (node (lf 3441009) (lf 5682272796012252938260) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1368199) (lf 12080701492) (lf 7305703369191469744150) (lf 1368199)) (node (lf 26941055131685) (lf 864785690750566444) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996941) (lf 8486529200181396406336) (lf 5167996941) (lf 5167996941)) (node (lf 2023651) (lf 1130514568285077542) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 15704580202) (lf 7010528450110397169700) (lf 12013723795)) (node (lf 103916265447573) (lf 1080962874132086836) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868617) (lf 123153758814284) (lf 16711868617) (lf 16711868617)) (node (lf 3162371) (lf 1130534361910591562) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 1116976278525132824) (lf 1071961177267748926) (lf 50031738724379)) (node (lf 1564735) (lf 900819986133090358) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 1080987064327864416) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 8191237149027105013768) (lf 3522881) (lf 3522881))) (node (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 14630469690) (lf 1630279) (lf 1630279)) (node (lf 130307900137643) (lf 134702523645972) (lf 130307900137643) (lf 130307900137643)) (node (lf 3416479) (lf 6051252713483388846100) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1269899) (lf 1026920779659116598) (lf 6125039693076896153626) (lf 1269899)) (node (lf 8707655931444491223180) (lf 109962706092076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 981894675969966152) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 1130534359763107882) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339658901) (lf 1080987064931844192) (lf 828759099599880230) (lf 99516339658901)) (node (lf 105015777091763) (lf 8486403092794760036404) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586635) (lf 131956025983066) (lf 6107586635) (lf 6107586635)) (node (lf 3178765) (lf 5682272789415183171592) (lf 3178765) (lf 3178765))) (node (node (lf 2214830101) (lf 136349643374616) (lf 8191291225207982391364) (lf 2214830101)) (node (lf 35738356162593) (lf 136351656640566) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 1117019159881777254) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 6051225687487578062860) (lf 3342667) (lf 3342667))) (node (node (lf 11611185285) (lf 1026906483658948636) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489772093574) (lf 119855223881786) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1957999) (lf 1103496267982045206) (lf 1957999) (lf 1957999)) (node (lf 83571944030232) (lf 7231871355800711905300) (lf 83571944030232) (lf 83571944030232)))))))
set_option maxRecDepth 524288 in
private def p37610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5456682e701ae05b2577c6690cba1abc57792bf23ba0c545664aef8d6e195433486af15de2d5c18f82e4970f0974357922f1c150d0e1a18b87047638426aec22b06252e1e702825f1c1e2cb61208e1086870d0c1af86af170e0db41b08c73165a357435b86b31c7e09041d24e3f84920e649268dbf1b92098c71d4d5d8d6e1acc1d1924d1b96098c71f4b2d8d621abc6a5807f0d6e1acc59683a302d206dc28b8d5c965b077c357833d065e361459692c985a22e363a187610fb246325c3d22106860d7c334865d0d5e4b1c1b18b8d03be2e1c110831b16ae4afc19e8b9f05a24a3633d928a970f488403f86b70d6219a432e86b30d5e2e1a5c6d22100fe1adc35886690cba1acc357928d170f0c545c38b57074605a40db851717194a3633486af251a0c7c8ee8b56a51b488496386b70d661abc9648acd16ae0cf45cf867b251a097c1318241074a49346e452c98cd2197496252c78cd219743578ba1062a4b16117831a8697092c1a552c39ba60ea211cc23f0472383c12f8e04a58301fc3588031006637346f180d7030e05aa95fc325065e2b3295ec60524594aee35b86b31b92493494c83a8a573488435b86690cba1acc14d929906f60ddc18b83a9249a08946df521d85820db41a44dd3816648726ddc137026a374c9268dbaa56f1abc23686370c391f863f187e1241d4ad670585d11c2d46a68d48d929db7120c21c8edaa56748c438992aca563167c31052a38d5e4a8a957c46d015d4ab614392ab85123922932c4790a7d1c4e14d92710d5e0ddc1be837b05de086c18686190c42188c23b847925520a9439c87cb0e260a1c08fce7d1cee499408f52a9850e37ba953c30306f54a9606b9216a54718842dd861ca53b017418181269c6f0afc94e4dbf9c6e36fc6e24e3784ca098471b52a18e524a7e3e586f6a4e348b41469270a53b0b448fa8348a5371f8c3a5529986ee4a5e192837aa52b1ac4949c6af24f54a4619d928f86560dd2946c2d1251748243504dbf84be36fa0a7c047029d4a260198064a47719a432e923924753b4672f85911da14a1e3ee8700813f01f404f5285a3221e7a941c04f01354a060db83a8a4ff01f4027809f816e027a93ec6031a8d49ee041844ea4f31abc60a8603181d49de0228047033549d60418467089d49ae233926a8edf1f2c3b547338e661e643b7527388e2150a938d21b245a49be14b8e4ca4db097404f526b80fa1ac4357844ea4d3009c12d52678182155c0e3522180fe488290dd22d243648e41468e82a4371adc359921b06020dea932c0c7019e485c70552638ba23aaa930c08324bf119c057525d8f961c4a92dc07d013d49661498e72a43b01f40c6921c8e1f1f6c387411f8976047a92bc22f1ce51c863dc8720a4ab1abc0ea825aa4a70e3c1808374a4a30a9c1bb524f80fa0272926c18524811c763ee871ca4971adc35a86af05020a14924c081039e096a923c7db0ecd49161c98376a4871c940d352418d6248fe03f8168a47b19a432e805d00be48ee18b837aa4730e441bb523781aa049a91ac70f0fb61bca919c7270e131f7438451c5808a4712918c6af245f020412b522d86ee0dec1928eb6a45706dc2ad52298fca1ece3ef87b2a4431ac49105227860648961c88374a44701fc910c0dd02d9487e11b83a8a43b013404d47c18fd218a4375c6eb0f81486e1d48376a43308148ee52178d62465603f816c8e9319ec8ca46ef8dde1d228fad1f50e9548568fe86f18de21f82909c123062d484633e869ea41f19ec36651f1a3e21d2a906c2bf24171a8c16992098f9e1cf63ef873ca40b19dc90246e98fa21ba43ad83808de31bc43e686a2a40f0d64362520585860b9a901c67b0d4548060e9802ca3ff1bc43ab51fd8d0e1b328fdc6f10eae0e0a8fcc38305f21d5c3a2c7e30e891cfe39f83830dd21d6a8fbc7e123eb1f8c39d51f3857a0b4a544c11705f11c66553851d15111bb63768718a3e31f8c3e651ef8dd21d1c17c478f8fc61e3a8f6d1e90ce147ae3e9873e856f0adc057462f8c5e1b128f4c027005215da25fc68d022e12fa8f3c3cd001a1d8c3ed86dea3cb1b2431384a38fc21f8c3dd4499893202a425151e38d0e0d9c17b51e1802600a41ea426f839e09bc12a51ab877a46aa8efc08308de0ef422951dd8cee0cbc1a882e4a3b704f406a8104a3b30d4c36251d7815207028eac06107f61a541fc414f80b602e40a7807aa3a71db48e8c7b90e29473e1fd91cd8b36168c33851cb815602b401641d383a2074c33851c980c211bc1fc51c78d5a056427b51c580b603040ab91c3886601ea8e0c479015d12de06d84b6a37f02e40a281c0a37b02e402d8157085a01ea8ddc15109ed1e4e3ed8792a37304f48dbc0d5020d46d62a9846b094146ce3578c1aa36302fc15c51af890e46b63b387db0f0146ae041846f089546a66d785031b69468e23491a2a34f154c235853ea34b016c234841f07f510a602d80bd085201ea8d1c41f0941468625784b10cde196417281fb841a07ec016519f86aa1b128cec1d504a9466e350857d23331f3c3d0c7df0f41125633786610656086c18b448f891e125405751978cf616bc2ff91958d421b2c8c9c7cd23231f8c3f0518f8cfe1a8a8c6c6810d45462e351864b05a14626151862ca30f0b041b08346a30b075410e51838546099a206c3e30819) (ReplayFast.packedGroup 6 0x11c414b8e5e8e0300c41d9845901161c0c38087cb0fba1dac3c192cca61b017c057530b8816121a95fc6af257d39fe1488e7ea59b1ac420483e7259a121a227c08308e2113a97fc37f13b539fe14c92f925fe39fc040925506be39aa97fc6af08f24afc97f930985160a5472652b18d5e4ac2983c54d1cf54bfe23c92d4a5f34be427e92ff1dcb0a4c77252ffa5f213f477292ff010639f492a82971ccd4c1675e8377071e3a9a981ce5526060dda97dc0830d621abc23380c325f6114a981c38f1ca13b1e9168ec6a60300c404652f98d621abc97c92fea52b11cc94a52ff89fa140476e52fd876610241f452dd856e0e3c91e4dcf9b9e0a0413092dca5f7007c05752f79cf2020492a92f6a5f3020c239844ea5ef0a5472f52f58d5e18742d58e8d0c763b52979c55709354bc69298e72a5df47ec73952eda5da0a441498ebd0b563b1a976d1fb1cea39dc2d592c6a5d74b1c73a82931d8d4ba609a811aa56b04dc08d4e1d84724ad470e52e78d621b1c2818a24a58f0a4496352e58d621abc3c287cb0ed60fa41d583b30522114c73c52e3a53e1e122d5c6af0b554b862808bfaa5bf04dc63852dd86fe0d1452f52dba5924b661458e74a5af167c7464e6b9cd60a5c14c8e549cd739ac14a8ec6a5ab1abc8ff47c78fbe1f1c3284b898d622e241b0836717fd31663588b4f18b20db45d852d3876a0f52968c4c91d794b3e2a68ec2a59b12e42a2853ca59700d403252c985220a1c7434bf18a9212ec5f845ab8b561882963c2991cfd4b162a4848ca57f16843104b898d622e2495ec3631675492692e871e9c771abc71d92491cdd4aee02e84cd02511d963e58764a54f035494e52838eaa1dc2928c07d0d5e09ac12b51ff8c7218728fdc08124a946ce56683869d074a840d24e3f8112019c6fcd29f0e0537a606781189ba3485c06b819c9b7f0d8c1c04dbba4424a940ad4d5d8fca1d363ef874c98e3069408c8c01a4ba1ca20b4c6b700fe1ac40b4921701ae067404292211b76374409c8de8970f1e24577c7550e0d2b7603e80b504ea4a0a566c7d10eb529e658a897b01de285244bc63b0c39214620e849c8e9747ec3a547d18fa61f42389ce13244237e2125c2bf05a508e611c824b0e26214444b495b848a369a428c85112b61ac4357816d004e096c74382871ce9256e91086b70d661ad44ad8a7915ba2e1c1d083a5249a08ec1424a7990a21adc334865d0d6a0c6c18a925504420c9413e8a7892b7214435b86690cba1ad41be8a7912b60c6c18a925515dd256e1be86af12b62b348d94ba18516383a5c3c6af170d2e7e3128c1694f31abc5358abd06c629e25c3c95b17712b763578add14d5214635b86b50d5e020403e828110a1225e1258e0f0e260a2c7094713849608e444b8e0f0e260a247044713a566492c03e92550e252bbe110827c912f19a432e86af00fe48841bd92172532009c18b825b0e263a0a125c2390cd21974357824b112e2bbc910837b25320ddc18b82a70566086c55c8619257a2aca596c38f1c212bbe57782a72462382c115828f1c112bbe11c83770495225e12586af24a22af2125c24b0cd2197444b8e1315de0a9c4ad82411ab92bbe44b8e13049619a432e86af157a0d8c1b68a7914b20c946ae4add957a0db452c495b8d5e256c1b0836d18e5256e3578ba106c62d5a44bc241112d24561c091ff0e95225e910824b0cd219743578315112e0a9c55e891514b1225e334865d062a092c357889716ae31cc48ac36d1d41225e334865d062a092c3578ea106c60d845d0424b8cd2197435791b314d60a9c5dc8377165a48841208315170d08e6334865d0d5e092c8d98239112e2454910837b25320ddc18b82b30436305c60786192579245644b8239049638449228e030d5e4a4411f92a7122a256a44bc2390496225c5964acd86ce2d0244cc21f0625225e8d986690cba1abc9108241062a2d0444b8aef1771225e357889711321ac45fd91b30d6e1acc1d182b30562305c0b480af036e30042938eb308d63abc2418bd68473092c8d986690cba1abc11c8acd24422e7c56e8e871b7e31c45dc4dbf84ba0d2c73792211be63a1c5cf86b70d661abc19283a5168238fc17882211c992b765cf825d06961abc35b86b3053a2ee4192833d065e0e945a08c1915ba0af49268dbf03be4b22702d20905a131c61b392c516812e7e91091b30d6e19a432e86b30d5e0e8418a8bb9170f2d04577c3671d412b367088e0f0d5e092c44c825d04ae382c12f823b1c090d0e31186188473097435792310686382c708929124724a9c11c895b1c0624566f381371b250d0e12e923125724a64741424b84ba19a432e824b24620d0c48a922106f64ae418b837704564aec7378263044a38ea48ac3431c211b3634285290d990d0e94c824b8686384c12e824a8cab0afc168424b8696092c73a434b80fe1abc566434384ba1abc1a1834b06da245432a82571c151956357891504ba488432a8acd84b2009c90b46559bde0bc492b8e4886970d0c1a5874b0fc61f3412e86af159a0d8c32a8b8700fe095c7394acd86860d7c9639221170d19563578655064a0cb4639920318e119563578ba116ae0cf49018b9e869719a432e86af06960d7c1a1834d05820afc5c39221258e0d8c577865504424afc18d8b568cab488403f86b70caa1ac4334865d0d5e)) (q (ReplayFast.packedGroup 6 0x1d9c39c92fd054a163c1a14c71815a1dc47488e3b076600d403486f30fb61d9c36f83e7001a12e425d80cb1be637740a1812897ab4aac73748f58ee223d472a8aef85123a1a47ac7712611224e3b8877ba5b239ba3b8c77b0ee247ec02f829b11262bbc922837706f60df4177830d11ea4bd491682931cf6388c6f780c3026e033c0578c7100fa05cc6e248f597aa0a4c47a4bff8d620d143638bfe91eb23d477184691db12f5673d84691ced23d623684771da9224e3bd877123f61c04577837b24a60c344498bd5245a34bc47a8d4b05264b32449caef0ee20dec18692450ef647ec3808893245a34bc47a8d4b08d60a4c73d48f587be1974333852309ae23d2697caef0ee20dec18691fb052637ba47ac6b10d5e12ec698860f1a65224e1ef86b10cba1acc357866708f211b4426855b09ae39ec7008dcb09760944698484d88f211b4770477b9a5e1dc48fd86b10ef6213444992bf245a23d4968854291eb0a4c73e4893909a1dec3b8837724a649141af8d2f08fa47ec38086b10d661abc29192590ab63b1c2d5861d1c5a4b742a488f4909b1dec3b88d2f1bda213444988f7852648b2449d25311ee3aca426c77b1bda0f7c3b8837b061a0ddc929924506be34bc23e91fb0e021ac432e86b30d5e199c29192590ab6135c7638dcb0c3a4b7415788f9049e21323bdcd2f0ee24bb4697877123f61dec975877123f623dc4498ec491ef102435885430a7e12e42a28ed091270a4473e477b8ee247ec9758d2f0ee247ec02f87010d62224c3bd8e29017e02bc03e80831b9a3afc22c88c28ef7148c3bd48938ee234bc35786210b1e187431191fb00be1c0435888f7017e02bc449836f11f923de291840908fa1c04359855b11ee1ac42a492c511ea4b92697c77123f62bbc9298d2f1c4249649164e2188ee3a9a600cc01035534be5778d2f245a0a4c6f6c77124a64bba6a5cee51cf934be577877124a611e4759866715de1dc41bd830d0cba0f7c23c84d708fa4914359855b23f61c0435886af1a5e372c1288d4b1a7214a46984dcb8d622ffc5fb852917dd351e0678d3b8976046a697c6670cba0f7c26b847d0d66156c3588e231bde152425d8d2e95df2bbc69d82911d4134ee3b891fb15de39ca3bdc47d0d66067c2a4855b0ef52bbe113877091ef38a41488e228ef71ac43578bf71a7a34e4128836f1ce91dc63b88377071e48f438086b10d5e1dec57788f71cc6030c97d8897015e397c916808111f2174472448f78ee21c043bd8aef1a7648b41bb838f247a1ac435788f71d4e3abc8ef80c31d5602bc04088f90ba239ca69dc377071e2f5644b8eae91ef2bbc3bd877106ee0e3c91e87010d62199432e83df25aa48b42d785911d5e23dc06180ae95df1dec3b88377248a1c0435886b30d5e11f496b855b15de388473385491a7a34e447a92dd0c3a34ec301922c95df0ddc1af86af052e3b1c159861c8ef71dec3b8922d06ee0e3c14b8e508ef71dc41bb838f08da3abc3b8847706ee0e3c753877106ee0e3c728877108e60ddc1c7828f17aa3aac1d992fd06ee0e3c38087690fba1dec21e84591ce649446e547718ee22bbc7618d471cd6225e35788969a8f1dc45778ec31caa1c0435886650cba1abc234846d1d7a16bc76385911a86351c30186431a892bbe6f68aee9cff05cc9734ded9cd61dc423682951cc52f563578bd49b871da4665c7dd0ef51dc6577877108f239aa3b8c77115dd2f5e05f80ae8ee31dc45eb8ebd08ee39aa5ebc7711cd611dc14a8e5a8ee31dc4577d2d51cd51dc63b88e551cd61c0435784731d7e0ecc5778bd525f92bbe3b487dd0ef610f422c828f1b9a494473a47719cd602b405586af17ae1dc425c8291052a399c72484bb04b637b4013814902511dc623980ab08121abc148829525ee39241d9925104ae0f9c6e1825d0ee21164577930097af11cc23e87010d621acc2ad8291052a4bdc7338e491c4249442a48dc308b2332a5eac58f0c721862380ce7f0e024be4358854317aa2f5c95f8ec723f64b4626482931ced2f5e97c870125a22f5c93892d78d62150c334865d06ee0dec1c784cd062d4b465ea87010d5e4b54310859f25ae4b3e1448e5a97af2f5497c86b10e02150c73f92d097ab4be435887010a7e39fc5eb930317aa4afc90d92ce97ab2f5c73f8bd526062f5c38086af0c3a18dc73182891d294c0e5eb86b125f21c0429f85450a8612e473f8409260647ec7688ec724360a4c73a530397ae1ac497c87010a7e15142a184b91cfe2f542048ed097af08ac5eb52f1861a0dea966d1fb0d624c1c29f4ed18d5e187431086230b1e3b4293cc6b10d5e114e0418452a4df48f40574ed187d646b42464bd79cfe1c0496a8ec7052e4c0a380ce7f25f211d423c87011d7a49c473f92f908ea4c14380ce7f25f211e423587011d8649c473f92f908d61c047618377071e3aba380ce7f25f211e4763829325f211e473f870117ae47ec90d8e7497af4be423c87011cfe2f56763876b851a49ba380ce7f0e0247ec9788e748e0339fc97c84791d8e11c423a80ab0cca19742d7870117aa1dac9669251052e39223b5c4590ed52f563578e791da23afc12b927906ee0abc608476b8d5e2f5c5ed860b17a91c0673f92f902be1dac38092cd24a239d41bb838f1ce54b3673f92f908f23b1c14b8dc28ed739fc97c84791d8e) (q (ReplayFast.packedGroup 6 0x210c42688970442369244bc11f1b421adc35886b51b2e09f444b48f580be0c1c093484d823e21348d44843823e36846d786b10d661ad46dc88f5234e191c47b477b86de47ec92b471386de08a4389476780560f6a389c11f044e36922dcc5b912b11bde6d3822d1d4116e635986b70b720e941b791fb023e1abc37b8daf1d2238bc73c877b06fe0d1402280b1177e2ee4421884d1dbe180c3058bbb0b762eda37bc36f0b721acc35b83a5046247ec08f86b10d5e36746d087131b2916e61b7811f0ece0dbc08f86f70b720dbc11491fb023e1ac43578db91b3a17441a292e08b731abc2dc847923fd16e61b7811f0b721d9e1148da68b730dbc08f85b90def08a46d745b986de16e411486f68b730dbc8fd87670452047c6ce83450b7110a6025842886df0dbc4accea112af047c4ad436f86de4c2212bc25706c62dba47bc11f0d5e36746d983450ba22e7a47ac11f1b3a46a45ff8db4912f097c532470d80b61c32421c6b117622efc08f8daf00b63b742958527175e1c345d9477b9cf23a4435b86b51b9d1c4e1a2837f17722ec421c8baa8e1b137426c807a8e030114058925a8def047c35b8db9235236d46ca8bff1b3a49440cc8e7f1b1116e6359855b023e1ac48d48db51b6636542a48bf684af1ac43578b4104ae2cea1b7c11f06de05b221dc0c308d202ba1b7c24306010d0e061846b015d0c0608f82951b35095e21c8b3482db090c6d341698f721c3208fc36f023e095c0b49295243505a61b7811f04ae0dec18682ef06ee0df48fd80830d6249140b4924102da1c040b780c708e623dc21d416986de1c4c12b411f86de095c1bd830d06020ddc8fd86b70d661bdc03f9241254a05bc0b4921b075249340d9924b0b721dec08f92b92565047e08f82391bba39bc6e483431d2a00cc09a824d081238fa3bdd2a91be505a635886f700fe05b4063924102de0dbc1bd82ef06ee0df408f823900c61acc922870102d236ec21d829304a20934916895712521d9c23c82af0ab6254c4ae8edb12b11bde1b78377023e08e435786f71c160a1c128824d1c1e49143b3877b0c3a4b7415788428ef738647018de70cba1acc333847908ee386c26b855b17e23852389c37b0602047c708425786de1ac4334865d0d5e0ddc1bd837d05de1c4c03f9221248205b491d831702de009c063838f04b6095c21d471386de0ddc08f8e0905122cb4707436f8e260dbc3bd87151ca9213623c92be8ef70dbc3898aee8e2b47ec38a47398c4a1222389c7130e7247ec963473986de4c22389d2a306de1ac435780ab0e2605b4013825b0e2b4b243bd4713823e2e82380c6b70d622e2237bc11f1c3910ee6f792df1c450dbe1158e6b023e1adc358876706de384c761807f248205b400d80d711ea047c3898e130d6201fc0b680d71bc604d4960847308f211dc75f8ec51d7a0ecc44b436fa5aa10ec3b3811f0d621974333847908ee1bdc3808e19109a488470084d7097634cc1b78bee8def11dc05582910ded1c0623980ab0e2a0a4438047158e7247ec23c80ad01561ac45ea922102da009c06380d718b2163c97e876d05221ee473e8def1bb21c5425d92e898b319a432e821d044e0c525eac73923f6047c1488e0a8e7302ac35886af0e7205b4013825b05220a547244739823e0a54704443b8ece047c35b86b10e72384c761807f248205b400d80d711ea047c3898e130d6201fc0b680d71bc604d4960823908e611e423b8ebf1d8a10ec75e4b8980fe49040b6801b01ae23d65c480ae8e730a443b3811f0d6e1ac439c91fb1cf6382c03f924102da035c47a930d171302d405f819c91eb047c70592211bde1ac403f816d01ae376409a8033047211cc23c84770e0239f437b843b8876225e20484bb1127019c3b8c3e70ed7491c379476788da225a39cd2d501560a5439c46f7823e1ac43578e150dee39da39cc11f0d621abc70486f71c911c0608f86b10d5e385c73c86f7a4d205b22dcc46d247249ba2d5c5bb093907265c48c58823f1dc42d5927103920a1c0e4811f256e39ec04092550512398a2d5c1c90ee216ac47a41c98ee207242dc927083931dc474381c90b731dc408f92b71d29047e3b8811f24e2047c39c811f1cd5072614c8e9c823f047c0e4837b0b724afc1808e208b731dc41a185b905124ac472d45b988ee4b3a1a1ce8d08ee4ac20e4c11f0ee20d0c0e485aba3f64b6a0e4c11f0686072408f828b06871dc47438e8d08ee16ac984411f88fa1dc438086b10cca197435986b50d5e0f7c08f86470dee486c91685af0b720d0c726859124fa350a37bc11f0dee1ce68fd92ea8def047c73545b98c4a0d0a08fc11f08121c0435886af0bfe1bdc1af861d0c4216e42db8c9d0e92326a37bc11f257e23d20e4c2891ca9047e3b881c923f6047c90d92ea854b123428e8488823f11cc23c81c923f610241ef87710e021ac432e86af0cce0a941bd82ef061a135c08f82870dee34c41288bee8def3a6425d8df2823f0f7c73e8e791bde0ecc08f84bb0e2e4a0c1f342a58ee24b240e491fb112507263b881c905490d0e35886af1a9e35243058d44854b39ac3b5922c839311e43b881c91cce0a2474c41c98ee207241248257a55a0a3c72641c991ea0ddc1be8473015610243b886af17aa096c12b80270392073c12e8c710512397c719803500d21bcc37b87db0f96) (ReplayFast.packedGroup 6 0xce491ac0ff05cd48860fe82e4a4371b5436251ff895a143a087c0d702cd04260878013021147ee30186caa39f17c436251c9877a0fea368c57b0ef21ed22bfc6d10d890f76327857e87a70f4c00b83dca38701448dec3b707a946d63a182d0a35319b42c651a786620bb28d1c123233b1a6426b51858d320c52897c351040a0bb2896c6d70d89441615e836705f143f61a886c49e970b0c1744ee586a20b9a771c69902460c52770c5230a1d3b7e2b385e69dbb06dc1d14edb8db20acc1d44ed98f9e1a8a76ac6d90d893b462b5856900593b163518ec3959a0e0a75fc1b5015d3af615f834c9d67073c12c4eab8fa21ed2753c2a70741175e2b085d69d4301f405980ae9d3b0ed420a83f89d3302dc74ac051249d3a4694387689d1b0fa4743c76b00d13a0e2b685e69cff00dc20383e90ed6019a73ec5391cf712b42864e7981ba059a73bc0a90c3e15b430e472781121c9c0d34e7581c6059a737c2f1023139ae25685330a19399e266812e9cc7035c0c181669cbf00f4231808c9b8b17cc6e24e5b82ce48fc072850c9cab1bcc0344e4d80a2496a724c03500d1256e2ba895a9c7713e42a14e33886a01ea717c3c1077e19c2716c1071c530d641724e2382b2071a710c7c307a938761ce83970d89380e20d83fe9b37090c7a547339c0644bc1208d9a842b1ccc10a4e1b85860b9270cc41707f5385e026925a9c2b00c420584631c27019c6fc808a9c23003c9274e0f8e1e490a701c28f1c05191602e80ae8c7f191431f86c49c1700c40324e098d5a13da701cd9b04824432700c35b0bf20a0a6fbc107021e03641724df38c3e18746f7c56d0bd937b61d683e69bcf18540574de381aa04ba328c6eb0ca1377602e92ae9bb304a401483f89b9f069c0458727a50e1c9a6e6c7c307b1372e23c861e9b930c3c18586709b8b159c2f647338e660faa6ddc5f10bd936e695081a69a8b162c6a24db588ea0fe26d9c51d034d36be15f83469b57118c0454da180aa4b4a6cdcd9b1b4244126d3c46907f13696168873d0eb20e026d0c28f2259367608d91d10dc91906320863d0d89366e143828921f9365e28985429b2b046c924816282d303d40b486e49b2717b42b38575041d135626a87ac9b23074c1074d8da53e01a26c4c477076a0fea6a7c6770ce60d026a5c3ad07d109fe2fa827c84f709fc361827a9a8b0ed420b83d891eb02cc92d47e3804e037c173820e8fbf4a7c03647dda53e01923edc04d01451f4e05b849c8f9717d414047c9a46a01923e2c75f07051f0e1dd83b90ce11ee603292351bd11ede3a2873a8f5f014c3d747b18182126a18cc31902510276026809c8f5f0b8408543198d320c4a188c3110cc60c623d6c061239d10ee030843a8f47047c8d44147828e23d23cec7d30f591dce3e987728e8f1f4c3a347798fa61e8a39ac7df0e691b8e3e586e28e171f2c38546df8fb61b7a3b0c7db0ef11d7e3b0875e8ea71d843a947438ec21d0a3bbc79d0eed1ea63e187b68f4b1f0c3d747758f861dd23cdc7c30f491e2e3f1878a8f331f8c3d847558fc61ea2255c75509551e363aa879a8f131d543c447318f321cc2373c7b90dcd1cae3dc872a8dc31f74370472f8fba1cba328c7c90ca11e2e3e2865089571e3425546e78f1612aa006c6e700191b96372800c8dc71b8c00646e18dc2003236fc6df001909be040826e9a8702f48d14d33818246d2225c0830895028e03e80a285d319dc17442eb8cee0baa226c0830899114604184508bd31abc2f4421d80be087212dc08104b5095604082549a6302048ce425981020962287c6b10a1d17b635785ec8a231ac428845138d62144a286c6b10a190fee03083fa825b0174096412f80ba04ba03dc05b00f5026e03e809a814301f4050412b80ba04aa094c05d0251163633a858c8bd71abc2f545ef8d5e17ba2f3c6af0bcd0b9e33b82e685db19dc17642e58cee0b920b3c07f02cd05ae03f816a8a2b1ac428a43fd80c20ff21ffc06107fd0fe603083f8828305049534d2f877a472264dc04b237931c602f918498b3047c6da4bff823e36ca5f8c11f1b552fbe08f8da097ab047c6ce4bb9823e366a5d0c11f1b212e7e08f8d8c9713047c6c44b3b823e369a04ec18d01392cb6741806495df017409e923692b715cc016495981aa049e02e812691ef04e40b88e832511225e026924e909b0d4c13e4843808a02c4927409d80fa02cc04e477f8b160f5a3bdc07d24d91c6e2ab84a08e2b15440e0440180c21002389c53f0a8212b428943a7818212721cfc3a70d7a0e7a37bc7550efd095e2dc816d047f0e3c1bb422d8fb61c6a0b6c23f1d5608fc750816d0e2a08b40ae86690cba488411f831504721acc0b686b70742095a11fc16d047d0c06132803b011108fe122811f1b4e0a2c6d04227819204cc08c416d823e05b411382291b49072601483da82db08b4910811f0cd2197418d830102da48840ae82390392090c2dc41c9873208fc0e445b9823e36920e4c1c9023e366c6d78d9105e216e2180c11f060205b212bc257039110e69318eb686df016c8e14301860208fc35b86b3074608b491086690cba0c6c75581c92442057411c8257887237dc1b782568b7310e412b436f85e2394212bc257169108b608f836f0b72364c1168e108b730dbc08f86f706de08c43bd83450e2616e41b791fb023e)))) (q (q (ReplayFast.packedGroup 6 0x155c2a890a31186231c4608801049e045c81a48c3814a004403d8083004a02046e2873307b2230440081171185217647e87fb00420044274810711a621f4041807f0a220dec2a8885c897f12fc4734875897e21d447348d786a20b92468c2651f4921d646b8875261e145c469487590ea2342470c4810c4d230e03e807f11c2230c45385031dfe40e420590369ecb020c03f851091c323847bd84551ef1238622c845d20e521d643a84b906aa01f403f8199035e23825c6c637094123f601185bd043921d642580ab014a020c03e8025002202042e5849b07aa20ac46b88bd1156021c23f8fa71f7a093c1e5887491c3172c277488183760ea225fc4bf110220ac29088bc910b464436548818ff6235a25fc51f097d20160f38654897f21e4041807f105621bc28b880511a6463498785110a261f344688523094a1e3c25f487591c2371446d486f80fa01fc98248678bda17bc2f8861e90cb17fc365485b9fca3f6c0b98f708ff31f3c39e824a8feb0cf447387f50ff2212c153885a90bb3e3c47e83451fa9216e1a9807d01020a0413d85f50bf6077c197885b0d461f3c3d0873d0caa219c7ee886490b71924340885b1102195441bc57d105b1e6c3a047f9867a1fe4473482586a601f404082af262d208e15e80ef05a5204603e807f03351fd619e88e70fea1fe63fc886e8ff70d5403e807f1f891fe619d832f0ff6217415e87f9104a03bc5c682d28ff3217415e807d00fe0d548c687cf0e7a3efc16947f5a0fe0cbc19d825d10fa020c03e802100220204011807f020a1fd41cc83911022208c12787f9105a3e148198221041e3e046e28087118d20b60108011020a01f41a288611ee6098480847f9849e0974041807d00220204011885b0ff222140778dc51ece083c440834503ce3e62411c39107320084008810500fa0204411885b0ff203bc7b6808710e9208e0108011020a01f4040807f10463e8c4308f6d04ca3d948058fef05e208847fd48239f0640d484b909905e2099484782212115204603e808100fe208c40f82c1102220b41a68f83212e1d3c132882fa3d61952416c25d010600440408023049e3e1441b90331b8a083a408c7ef014a070404180811eea20b408b882f049e0d1441b8dc5102120be0528083010201fc82c87150a22416c281882e9eeb020c0408e6b107e20bc1b688111b8a20dc1278501226d204640f825d00fa00440408023041e20cc0f38f9921bd1fd619d832f067a239c3fa8823103e21845c6824a8feb008419d8011065e041412e887d010601f4040802300fe3e3c1278f931ece3f647ba8f7d026620443fa8dc5041e202c0f38f7e9f270cec1978021002204147c7807d068a0dec7c94f699fbe05cc7b44fd984c2098c0be9083046641f27b3c07d00fe3d9c13082631fb208cc7e94f8986da1d227c0cf751f020bc47c44fd580fa01fc7ea88fc9f4701f40408fa302ee401a7d5c26304be3eaa7ebc7cf0e7a19527c2c07d00fe098c12f8f849f333e6413090e29f1f02047eb8f8f02e605dc7f14f8f9fae01f40408f6d02e23e3a840c0831f930dec0b64fc5836e06627dfc0e903353d967e28f6507223f22430c82b100a03bc4304f659f7e3d940b98fc09f8b3f141a28fbe8d1b1a34544507f86aa01f4010801100fe0cec197810b033540ce03e808100fe3dfc845826121193f567ea82f11f7e40cc0be8f748b3316643384fd580fa01fc83f8fd502fa3e0243ec021025e049c43e91ef21024be428d92f6a6331bac31353178bf20a02989c7a90ea14bde271883ca3df0084987812ea103138c47d4fd780fa020403f8f83210205f47eb4fdd8ac215f247ec07d00fe22567c98fdc90fb2254010812710fa05340a4814325f24c5c415487d804204bc9878895022221f416088fd0d024c4a7c9d2f71fce05dc7c95087a3de1f9a7eecfdd210d4c4698882f8a62f057c98ac07d00fe42147c3817d1fb54c4e17c86a326231bbc3ec50fd8cee43f2987c08300fe4c36256851291fb0db447e53098062019c983cdf926014be601092f9024d4c161aa81af0331481e33b9206a60701f403f81b1033147e634082c106c247e297dc07d00fe066244ac021024e225441292f980fa01fc0a18149032922560108127025e137444a523786a648da7eecfdd02fa3e2297bc17102e63dca44ac51f11294bd60ec81db0ce14bbe04f835b249d4bb62a88540a5d7072c36f4e19876a3862853d0cd02e6429a0f6c1cb03d94ba608082eca5cf02d4135925aa5cb1a0c36552e1a042102c80d52df88ee0ffa96ec64325b711a424e426984d24b660e78254a5af430c89f915725ab0e4c1b9518b8fa2462a969c04900f51f863f087cca5a315848cd52cf8b0246668cc86a0a59b146465d52c98c524b1e37587d4a5833b0c8c652bf889617ba17ec5bd07f50bd617a864b05f94ae6018845901154ade281843ca563014c08552ad8e421c140454161819e0582955c7dd0e054aa66fc8088a54f020405752a3a4b617ec1ed52958806126a93ec6e10de949be05c815700f549b62b786970ce149a606e812ea4b3132492bc47507fd472623791c89fa33f442648fcca4ab0b0c1ac82e6a4a713641ea525184f2493605a925aa49347ac3ad5243849e180c89c521586da485291ec55f0af948ee2ca92398eaa1e7a328c6510c5148de15383a88673) (q (ReplayFast.packedGroup 6 0x41c42a88ff69bcb37948bf90730aa204dc8684de58a9a155c83a813721a523fe8b2854d22cd213e1ad884e918b23141eb84810b8223fa0f8c1f100c2379481790291ff3100c9974de580c207c4818854d173f11fc46a41f1a40e100c0f890e30812405c81041f18806481c2038de50812016c5cf847f00be017400f800f205a1534801902b0aa2153c7f68fcf0efe4c7c1ec8ff90d8a15e401a81cb25961bd437c872f0e5607c40f781a703560b3c12e816f06fa0d7299ac641093940b6816932f803e003c1ea520780b6481c77b53278a123fea903c05b00be3bcc14482411de9420e34f878b0f9911fe20180ad014e016c2a2800708fe420c24d8efca107151420180ad014e11fc24d9082a1d7006c007810b240e041a3bbc7770fad420e02d80071e9a100c005908288ff002c201847f210643aa8d4c73d05a943ae23f80070806438c80b4e23814e388a80bc05f2006090414490169bcb007c007867507b23792844c159235111fe201800b08fe04c427b4f95a0ca04dc860447f88fe3e52825d16b18b3101c8b2447f800e100c62c805f00ba007c00d800f003a12e423f840720f63ab48b9910f20d2459426584c307b21dfc2bc858521d6412c338507b8806438a3bfc01f001e1dfa837c193013511fe05680a700c2126c8b5400788063164005806100be017402d801f0036003c00e847f000e3a947a4910b20ce45b499184f709da0f6409884b90996130c2bc85850b1619c4874904b806a4b2c0e586f30dea1c3c397811d03e20bbc16782cc9c23029c7084007800e3e56201800b09d93e2e7c5908902ee3e527c5c17d02e23e2a806c00b09e93fde09b90ce800f001c0988403001613da7e8c5890d893cf6030805d208604d47f5400789723cf4205847f0806018402e801f001e4cbc993800707b23f42003c0070972102c030805d1fa340a48388159006603247e890ce800f12e462c806100be01740ac800720a642d4800803301923f463e492b4800f162c2c286750af2018402e801b003a001c7e8907b209600cc26584c303964b2c33886f50e5e07c41678ff720de0bfc1664ff780c20174145824120bd001e2bc84b900c2403412e933500c21bcc37a870f0e5e046c0008007019207bc7fb500d80c240343799335a5964a247fb500d80c20074387811b01920a3c12a900ca66319ec364532f82aa200a79ec47f00b6018402f8f2d047f0a541448f55047e3cf26cac24111930a2479d447f890a365423f88c8a38f007c00785f707ad420e0aa84f69eb70d8c9074d95880a102423f800b00b64cbc7a38d951ebd3c4e056801f2105365602d840500ba1024785840309ee13b48e3813102aa12e478d90290192046c3888ccb266213e46ca8f130a123d6c999c3b308794cc6056853ea65f007c00784030b820f6262cc0ad00b61ac429f8c589e231cf41684eeb8abe15ea3fcc7f90d493ba67748eeb02ee3c42774c17d02e23ba2996c1e70b014ca60538131038e4bda841c5f1089941fe14b82891ea218e479b400ba0fe1ab4005840300c2016c00f800f26523d248419322a653100c02d801f001e102420293289d1b4c8c7a4400b8b9622a2001c00b00063a32995c353055e0ea2994d0831e8d4c9e23f87fea64b016c7a3502980c24c94204840b20514c96030805b1df73bec2028ef8a5ef017402d92f6a64710242059160a6433a44045531f803e003c98ec58907b14c6e2fd86c49b4b0af46d24e7f875a39fa98ac7a724794c16341860523c94bde82092f71dee017402d92f982663c2297bc05d2082016c78c51ef8036003c083835902154106820813702723f1a820cfe5026a41028eccf0f02663bf28dac13520d1432609b90c8a353029c89bc1c706aa0702871c0ad014e126a86fc0a7038e07041aa80ad2147190425050998702425e3af87eaa0ff1ab483f4fcf826e04e47e74f839f06200a83fc5cb20fd423e030805d00b6419c7a4813721851ff640687fd07c6201a846c5fb041646a4172508b80be01741618316a0ff02b4053801f001e171c250907f2107170c1ec507f80b63d34030916b22ca101c4544b8d815a029c5c6505b8df21db420483e7000a019a82cc66b0cde077281cc4d1029604a281bc4871b1b36343c25035808a02c403d476588aa10f41e687650ef940ce23b83faa02315b42f7500b815218827fdc3b7089507162a881c49fc7032c0bb81628a0f141c8ca4fdb895e3f661e28670827b04f40944fd580aa0f6a7e2c187021d36560678171026636527dfc1a31f7b3b0c3524fa78312043a7d2c4730bc20f142264fa399fe146465e4f938f321cea7c2cb11142203bc4bb4f83905203bc42f4f818f9e1e842bd4f7d8d3219c27bac6db23b13dce2b0857a9edb0c8492a4f67895a14348e484d69c2f0f2c2bd4def8d86066470b81968da3158436885d291fb15843cf87990ba50f4630085630ba50f3e1e783d10059072600981c891cf0d9c1c148c7810602046f748c38742230614d8628911f45a47a8840722dd21e67939109080e442a43ad0fb221a1744889485d8ef21efa425c5610afa1e9e8da87a69003200425f482b80fa02042fd820b0505200603e8081054e07f413d47f583fa0bb225fc88f10f221d425f884b0ff620ac3fa88fd09b61fec43e885d09f2057c03f807d1f0e021c0108011010213a42728107262a) (ReplayFast.packedGroup 6 0x3d4385871e847f016c030805f1e5a08fc7a444f582fa373a207c69f0eee103a0f8c403015a029c0f8849b09ea3fe4030805b117e3d247a384051e9922fe7fc84f5117e07c420181551c1123ce78d8f1f080a3c72477c4051e61197679d84051e8107c627a8ff900c2016c5ff81f10cba08fc7b0805b11de155c14482411e2d23be202805b04820a247a0465d83e213d47fc806100b63d247a38f19080a155c7a641f197fe13d47fc840300c2016c0f88f491e8e10147a680ad014e016c83f849c88ff016c0308f4900ba3c2425d80ad25060fb42c785911c563d420f8cbff09ea07c402d8061047d07c60f88523033e3fe427a847f0d76156c02d865d0d563be232ec15503e2148c0cf847f0d76156c32e840320051aae20180ad014e12742fb877e88ff07c432e8ff909ea2ffc23f8d8b0d8a155447584bb0d5523ae02e805b1e161e8e2028f0e8d5707c429186ab21a63fe427a8d8b0cba2ffc23f86c50aaa22fc00d8155001e042c170858d0efe016c7ae84051b291aae27a8d8b03e219745ff847f0d8a1b5c35588f311e219ec35187d50dd61e8a45fc05b20523bf23d1c8ef117e120414b86268cbb148c056806100ba016c00f801b0cce19743588ba124f2485c26b84bb0f4623aa6c5c05b0036003c33b8d8b02aa042a715c6370c3d11fe11d8523033e1af42ad80a7001e4bbc144824100b6007477a8f211dde055483a884904aa11fa5ffc4f51ff2100c030805f00b63cb47938ef31e5605542028f3123de016c02f8d9917721ff605680a7266913d620180ad014e018402f805d023e13d43fe840b17fe442c8009053224639640aa8e090aae42d409b933502aa017c030907504763d0c12087f121b63e7c132910297ff1ff401b84f5023e018402e8ed7205641442a285570aaa2ffc715901d20ce3a94362901521aa0d5c7d38f432096427c0b98fb2a1ab006c007810ca02b0174030906702de412a715c555202a047c0aa90ea97ff047c0308feb218638ac0aa8bfea0a302b481580a7252940ae3fe840b09ea01848b582412055412e09b902f9b72019276bc7fd081613d4201904b20a2018476b902ea0971ff42058ff9080602b405380611d9a412a83bc6f300c94146356815503e2100c05680a70482414476686bb0a46156c27b50518ffa102c27a840300c23ffc815c28922a5404e132808c9fff155c87147fd89ea3fe4030805f22c2446c1208289229916ae3ea86a489eb10242038ff903e2100c05680a700ba404c7ff84f5100e1ff425d85ab20e513d62018ff9080e102405680a700be017427a907320a2127431b829720ed13d68098fff080640ac35684f50812101c7fc805f026e090486a90f52239435605680a700be127431b855721660a5c86a4fff88063fe420384091ffe0554815c409080e3fe420180ad014e018402f904b2212127414486432279404e20484071ff2100c05680a700c23ffc87c815509ba126c8254fff815a029c02f902b1ffe12743218289202543e608f8403200643de20484071ff2459402f911d048243d6144914ea007379405680a7200543ce0c2924ea02b017c03090010512090480a50f1849e461a86bc6050b25434e030805d0cd6197c26b50d18c0a0d9c97250cf8cc6135a83ac01b001e0d5c1ad8104a0df20b42c05031815a029c8e3849ca02f09248c347e18fc2480a7b1d31d0d893d7e2fc86c49e87029c007906e84af016c12b8bee9e6b1a045cfd28b23e511fe1318f3485e7007c007867507b107c65cf805b08fe07c42a68f4f00b60bcc1208f4285e7016c02f82891e6507c623f840300b60bcc0f88f63080a4cbc7af41f188fe0bcc20181f1080a016c00f800f2062405c1ea8f46a063017c02d801f001e0f547955017a65e3d8602d8d949bcb006c00786770215095e056805b003e49e412b4bffa3de1b120f8cb9f03e211fc02d8f4d00b61ab40aa8db117fe153c201801b001e47bc08584f30d8a0b5c26584c3265e19c47ae85830eff22ec1e588d885e711fc02d80611e921ab4472877f08fe016c0308f6103e2017c796805d1e1a379417982f10d3e1f348c8920f11d1218e431824b1121379602d80611e92055400d800f1bca3d54085831f065e0de26f2c05b00c23d241af8de49fef179412d4de582aa02b402f805d0036003c2a184cb02160b5c18d88768eff016c23f806103e23d240aa8b9f1ec21ab4299840309e511fe5cf81f108fe37943bf4ed7815a029c766c63d09393796203840b0792047c20180ad014e01846f2854d22da3b5c80b4de580c2017400d800f2096460483c81550aa2042c08390d705c205bc09b8ff721e91dfe5cf81f108fe100c030877f0a9a37940aa932f1d9937965cf847f03e21dfc2a6840300c2007c0078de507aa3b3699191649bcb07c45cf847f0efe15342a88ecd1bca100c030801b001e042c08382e102de4cbc81884091fee43c2818cff721e53b362018061003e003c1ea90cf081243423bfc403003e003c3bf8ecd08120f548bf855721a53b36030801f001e0f548be477f9bca018400d800f0efe45b40aa810b020e0b840b78ff721ed1dfe6f2840308123b343bf502d84824542766c11f015a029c9978ecd22ce405e0aa9003a3de4cd23bfc01b001e45fc8b981550efe041c87c816f1fef36e49654de58806007c00783d500c201746f2840922fa))) (q (ReplayFast.packedGroup 6 0x1a8a5ffc62d258e1a925d0c66f062d2e3605b80a091ff11cc2f2861a91df1a2433f86851afd23ae4ba851b124523164278ca70c0232aa427c6050c06328a217c031085d141e40c8749102d039607285069063016c05891c0827f011c06a813f020d15c62b8802c8cbb19ec32e47fd876a369a3bfc6d90c8d1dee1d7845508791bc62cf903286df02f41b7442fa55201921f0c4710a1214fa1cdc0dd25390cfe1ab908c85e70d6c36b8f5e847f181436587e70e8e1e7417b864f0b2907c62af923d0c0a48ea0c5c04b085e01ea08fc1c11eea06fa044c67d0abe3e04350400780ba016c08f8ba1067e08fc201801f001e1dfc0c580070112363c7808fff07363d8c1f0408980ba016c5d08403015a029c00f800f080e1024179849b07c241141eb839b1fa1001e3bf811f067e08fc0f88007080604e4204803300ba02b4053805f003e003c24d83e120aa0f5c2bc858b0482413483081cb25961bd4943872f011207bc3bd8f7a800f016c08f805d03161dfc11f86f107c23c3c0038403003e003c46246f180b601746c78ba1080602b405390a283170cfc3bf908900ba016c08f823f080602b405386f11e02062c24d8f0e8317016c08f805d067e07c4003823b1e06090478387fd1dce062c5ff8eff06b605c441847fd800e07c40be8265109e3962378c05d081241ec378805d00be0a2482a408982fa02223bfc11f067e08fc0f884030efe1ff420388eb05e6155402e805b174202b40538ecd0d890bce02e82f31bf523ae2ab805d00be23ac81e8241051240fa475c407080623ac053805d001e4bbc9978f7891d704e4019854502fa40ba3fec11f067e016c02e805f1e0a09041448f068eff100c11f811f265e0f82378c24120c10f8602e88eb080e1024839411f83e2047c09a877e823f047c0f8833f00b61dfc09987fd07c2155c1208f170aae1bc2464c6590ca6135a1f0c23f1ff20f823fec4031c111dfe08f88028de3016c02f82891e291aae28784528cbb1bc436444f5807213d21cdc39b1c4511fe0bf81a6823f3fe408f43898a1205aa08fc11f067e07c411f8403015a029c23f865d0ffa0e2424d450b89ae13b21c4c13102b223fc00f80ad24f223243bf83890cea1aac6ca4389814e003c97780ad003e113422583890d8249e43bf88ef0ace0dcc285830505fe19c247fc8c9075a2e32464c05f00b623223fec23f023e11fc19f813103e2017c02d87fd11fe0ecc5c688c991923caa5c6c0410192017c02d8b8d1e723c9473787110dc2072c11d8f20971b017c02d828905163ca247fc05f00b63cbc1448f3e8ffb0cfc3fe8389251d23be074805b1dd2065441447fd867e047c32e88ef11fe100c3fe48ff80b619d43bf8da891df4a440b6465d847e047c1f0c3e100b611fc144865c88ff090419f43e180be016c4778f2a823f047c11f8407067e0564201805f07c24cbc85943e19ff2047c11f840703e200cc19f8159026203241f0823b2159047e23f823f080e07c419f8403015a029c5c68289093600cc09880c9003e003c2a2854d023e0f540648e1124ba1ca40d3817d04823eb208fc11f11fe1f24708cd3b205923fe17988fe971b11fc11f840703e200cc08f81310192100c02f90e30a9a2e343e48d3b1cca23fc88f4b8d8a9a15140f880c9047e017c7fc8f9d223e05f47078d3a88ff43dc11f43e1839611fc96583e124f911fe96586f30e1e046a19fc1f101d20cfc97b805b047e100c02e847f1e1210247ff91b488ff07c419f81351ff2016c6d181f101d20cfc97b81310b7208fc2019325080a3d342ab90de867f016c19f840308fe3d3411f8405265e3d1a23fc05b067e017c793823f1ff23d1c1d68b8d0e2e38442a6847f1e9d384602d805f1e4e100c05680a720fe12825c6c403015a029c979805b067e07c402e8f09019203a4201815b023612e4806805b00ba0cfc784823f03e203a40ad8807097615347a748ffa06202b4053800f09361274977912c867f07c401980651ff21bcc387823f0812101c0f8805d22ca4194064833f0aae23fc86084bb25690cfe11f84070812459420180ad014e018402d84a1171a190c447828d227908fe0f8805d00c23844833823f026a00cc83b8e11047e07c402e806120ce04d4064833f1dea0d7c0cf870f02320bbc96b806100be0a248854ef580c2017c885829522ad3b5e56686a49c2307c411f824100c20174708813520be0174030805f0512414a044c2650111384611f81f1067e0904030803300ba0194379870f1dae0a2482f80c91cde38448a44ed780c20904019805f00ba414c88180c900c2017c03286f30e1e3b5c14591169daf0174030805f20a6384691282ef0231373e151838697ff029c007925a867f07c4030833f047e006c708816f1b9e07c411f833f17fe3846030805d208603240748f3d25121bd4384803301e90cfe7088ed7047e07c409c80330806018402e8ef522d641e4064833f25113bd611f81f1027200cc003902e9ddf412c83340078a8a001a19fd04b0de6151438792b5097213bc19f84ec9daf07c40b7801b02ce05bc03080a7001e493c7c54e59800e20c20c5c01b0316059a708c403015a029c24d823f03e204e40198e111c571f743944e118a8a08fc0f8813900c2006c0d3816f17fe373e0b38f8a9b2b15543624bff82de3842003c549000d22fe0be808a8eef) (q (ReplayFast.packedGroup 6 0x4d441af8e10a74f38145b353a583ce4036806864f0b554e8e33f86e8a7434e0c172539f86ce0e029cec4af1fb60f1a9cdc011021620427b0c6011ec12e1e5c3848aa59b4b3467e5399844a0c5a9cbc2a325b94e5619983a2a727425c36553918f8a40e29c7cccb0f054e360548542a71746d468051df889e477a9c4c6d9056e0ea29c3c51d16cd4e1634a86710ae315bc2b845ab8b5615f289ec6d922791b3681586cca70707d4101802c9e7b3cf4773538183be47729bfc51d19814df619d8edaa6f70fdc2d752138d32484a9bccb87090d4d2e3b086fe8b571e6c2d547798ef24dc2841c6812105221644287baa25f0d9c301912ea1330a8c84c4d579aae4d2c6af536583ce4d929bbc15d032d4dd63ac8dcea6e7068c4ca4a8f8a2e2a3a4c1c5270a52260a79fcf3f26e315842ea536f83ce212a8c4c2a323124db69ad8380a6d749241695369802a009c08553678a3a32da9b2c2bd26294d8e2fe86c4a6c3065c0cc935f809a042a9aec0a90a814d6e375875ca6b312bc0fd535788f214ea9aac3351df14d4e2578670a6a3180c948534f8c0640e264bc683192d4d361518628a69718046ac53498a3a2c0a686cd0d0a3a32fa9a3c47108994d1628e8cbaa553180c954528ba5164b1c90853438faa1e942ca52138656484a47ac19711ea066a9a0c01500560f52644cc7b0a3a322299fc5630c16175211fc687047d4cf615e868105ed4cee2388540a673145c67f53378cf61a0433e8b9ca66b04a4188532f8ad607dc2c652f388e24bca995c5630c021752583c3a304660e92582cb070a3a145c58252fb814a071c97d5325815214ea98fc56b03b9477e8ef8cd0a63b0a8c1c0523381ea48cc0d352f3876e1132977c67b24154b8611b858ca5bb426436552d78faa120498c52a985464a4294ac52b26614a469649202a5171814313528988ee0fe293cd03906ce42628f2c25f0c512a7e54f8519150d423624286830c0a14a48f24cd983ce19ec66c5077876e11426d2c2a303ce369269cd08d05a93366901919b0f9e193c78847a783ce4b3c996864b0f4d334609384d6945328a428e851719a128a669c851919b1280e514851f0a3a280a514ccd90a4228a2666c51d0a2e333258ec0ef03421cfa583cb070a322c7266fccdf0a2e147466a4d3d8a3a2dba66fccdf0a3234f2629d077186a146462950778a2e14746194cd799ae146469b4cdd80aa0f5a516c6950ce120de41b82d4944f289c503851d1459289e290851f19b927fe1b3918d20ee1f342a3919123f92796513851d0a3e27fa4eec9dd186a14844f249dd8a3a147c4ee4a2799ae14845134a2fa4f2337c2908a2ea4f3147428f8a08a477355491ac51d19c126c64d889b5960e14844da49b18a3a147c4d852298c16440c91492e4a44b14644fd521b96ce14645b94f258bf23c9267bccf70a2e146c5074cf799ee147c50646e98dd21a8290acc412413146461752078bfe0a6c3234cfb99f6146465c51f59a0614646604cf999f2146465b51c7a3323dca8dac519197d464e8c985190a2e32d2683ccb90a3a341a8c9ccb30a3a33da790cf21220546065868519160545fe881922922fb182c34186c8a1070af4841516d8a422a128a9cb030a4226ca8a8c5290d911d563aa87cca29f157c33e919aa29b158c3058f60a27b0acc1d0512fa13240e288fc697062d3816702918c856b0ad4057511d8a4232da051c04f0145446e0f39117857a0b427ecc3c31fb1440e2b1860b0ba521c60038870a1f343dc4fd851d141d43de28f8521196943d6027924ea1d728642908cbea1c730bc29089dea1bf0aac13e50db853609f239fc3670e7d435e1e28576a1ab119c2398646a1a7119c22650ad877a11bc22647c58f8a1faa851c20104f9381615e8e048d1f1a3c2d7509f8d2a16ba7aec3531eb93e9e7d386a2a11b482435247d18fa21d3a7b6c32506211ed61a98f6c8ef31ed43bc8f72a1130d84960507f800e22e283dc007116d41de1b392c0a0eb057c75e50618052005c085505f8ce61b4c3625053895e00b2828d1b30d4541361558284a0731a1c1b386caa06347d46d7502f86c6480c8f88daea05b4a341254e098cfa38241e8502b8fa21f9a814c6050e91405606e816aa0270304250500d9c0a1a9239fc73f23e5400e3e786a49fff1ecc3de86269e3b0a9c78e4ff98d0618143644fad9f5a348a7e8d0250c4a40827d9d2e11ded3eb63028d1a994b180c3058ca49aaf180c3058d569f57180c3058d1c9f4f46a43e74f9d896219c27ccc35f0fc13e2e258812523393e0630587488aff19cc2bf4f7b8dae156a7bcc2ad05093db6339921a9ec718046904f6187c6164a7afc6030cb93d7615382849e87213c6544f418c061d2279fc7a90fd21b2a79ed19323191f463e892029e7718149724f25855e1dfa790ceab24213c7610082849153001c45449f387c627ca0eac1d504b53c6e1b6921d1abb35743654f178d0e48523f1c0d50fc53c3e34190d68ecb0ebc3b24f079f563e62418c07d10613c0e01d901283db00d40f64eff81864b7271fc0311c7d3be61ac9234917f00e445f4ef58db24caa774c0dd20710ce61ac83389dcf0d9c8fe4bb9865e44ba12bc05b04ae017c1448bb89dbf17cc76f482b86ae20aa766c0ff1ed939be027820e9cb316ec2e483fa9c4711d42648e9c9c230a6c1d24e099d56) (ReplayFast.packedGroup 6 0x11a41ff4915a30e0d8448a5097a12e239aa71c50f08953e1e7c881711f0d42160bb9084a8e751cc31654e1920e21640f3886aa9bf00d4033411b819e046aa6ec0cf02c54c9e1aa81989c5711c499341ad9c5606b2a6dc0312095536697a82548ffb030c24e441388261ff2a6bc3b307d153560188066a9a7038409754d1886e1432a67c013299d0d261608348860f0c34183839ea99f00a41eb54cd805600a416687c29803300408c54cba2160bc48ab54c986b617d482f54c78b9640d2a62c0dd0251530e023810aa98302e40e3440188de0ef420054858be65212a5fc6270ef64eaaa5ed035048d21362fc884ca977035409554b9835e0d549be54b780ae083aa5ad3ef005a03e417354b38cd6143c28983c5268d52c6238844aa4db19dc93647958a5a058c38e8794a95f18147c448c38c0a48f494287a106be1ef446154ad89020f2c42ec62710ba15eaa2fc74928be4a42a55d45f23f552a630191c727561154313545f86be517aa53d0d50c2a179aa52c35f04220c4aa51c7a50fd152661a89498a9430d441029498a93f112428652859e764a1491e549d864e06bc1cf549b863a4812a4cc31d1c3551962b0879b0f5251942be4fff9ffe174a3dbc6870f6d421e343908723f9497e03f80c124bd525e70e81bea92b00cc06581712927058ca188066a9230ecc1f3548f8196058aa46d22f04aa076c2f34395872a0e34362548b886602f4a44c54d27d1521e2f2861ca90b159c2f45481a9021d62864c67f241941ae10985949e9f41ac8648f4ea907179422654818e9a51f2413c51d104d51fe28f882896d30af45b4547d857e0d22a3dc0ad0bb6186a950c1a52542019aa3cc15d243951de46a94758a3a22eaa39d2c70d4151c625d9110a8df017c02e946d8cda197c18b478b857e1e2aa35cf270b223d2272ac03525d63952a34c4b909e149f693e8068a8cf0b041b082f6a8cb4dc40ef824904f9518e9278284a8c31a5c845545f85360e8278ec3531e3907c634181f0a8bb04cca0c53dd86b24f72915c6db24553bfe20e8efe827b035409e545b88164ad601b8066912704dc82d840923a24ad4004800111250ce69f78338855b0ab4057545980aa47840835457808e01ea910c3572441515605e80790939514e1ab86c4a7130adc9c486c30c8d514602a83d4a89f0b1c173438585460e12a26c2bf16d303bc90549c1938214845b4536ba6d65032a25c25b05053de604b8f78a89302a430e54478bd234c42d7544586c64b72a21c07f0106144aa20c125062d088618a8221063550fe2819332a7eb4fac9fa471380fe020c3898f64a87b048418b543b86aa06dc76d543986c62b4aa1bc66d0cbe0c52a1ac21703b950ce466851911f550c638e86f4a85f0d540db819ca85b0d8c49e542b9cfa02baa14c37706294ac60ce819901ae4ac2a13c0550215503e987940900595016a078c78a77f49ec0b65353895e0f1a97cc69926a523be47793be841b0834a02512b86b206740cc80fb225549b6161926ca083093c1334f938a6647fa5f7d0411e324be477b4bd59f2617525c4cbef17aa2e22a03d40702d94dfe12f838097ef4dfc5fb851917a54dfe28b851d17a13e7634a8f9ca25701fc01650dd8d7a0672468d12b11a24372687d37f1a1d5076041941c949f0d9c1b18a4ea84b11ac2a054238a3a30ba9e0c16527813df62568f7c9ba337443625421849e0d1a959d13b1f5e09948724bd5a4624acc1308bd49b5700f46d5541f81ba049a6e8cdd1033150761db802ca83711442b483b70b195066064811aa82f0abc14254159656292aa09c3c3089550460948316a77b159c9de53598cea502c33a93f526b150161ac9404a6774cec28953f7a7ee2b0a882c6872209503e6108361174d50361b18382a8170b0c7be431986320c42a04c4b502ca50249a38512a8131434287844d02ca472a3dbd1170f6e4412a03d0d524f54c4633d9311240550160fd93ef28094f9e34b93eb0ce14f569ea93e6a80b03ec173540386c62ccaa00c36118354ffe01980669ccf399c0ad53fd989a0d8c5f553fb862e4fe6070867096572b841278b2aa7ef36141278c20a7eb1a647ce53f384aa17b29f8c0fb00594fbe16282c700594fae16493eaa787017c9e153ed8a1a4652269c4d3098e19c29ded3bd0bd14fae165802ca7d311ac24d46c98d921b3c3418c1306c631b29f3cbbd06da2d6a9f2c37706254f8e8ba86c722b54f8634c84b1059619c29efcbed0caa2c6a9eec0ff05d94f6e3378312a34713dc8d184ec96730d8c1b38b38881b120420647b9826a1ee29ecc363068d26361b08960930b3d1480c8139217d260e4c1898d0a5626124c7c98f0a4a262a9ebcbad06da2d2a9eac36706c62d129e9cb8117da461c62753d18e8e1f9a9e7c69327914f3606c80db0ce14f2e05481c6a7930b2c18950318caa0d8c81853c786da45727ebcfd724054ef62b385f50bda11cc1ad820104fa18e49de53c586c63cea9e1c05d06ee0c429e0c4b50a1d4efe33e8d34a77b16d430f483783ce20da9ddc60327370d9c3a450738f423dca838c021273541be83782d09e1741cc785840920e12bee57d851915ed4ee62b08e16a76f19ec3408ba4a76b49a40cb4b098a322c229d9c0b71c994ec62fe905ea75f115481b53ad876a0ff29d5c5610ba54ea699b869e964b2c8c5928e119e82))))) (q (q (q (ReplayFast.packedGroup 6 0x41ab01c10301f615c2b00ca1312f203bc58955ff81660282afec60326e157ee1b0836d185957e6233844a8ee31dc439855f7833201340cb5583849e4caa829c0db20a54c4eac18f6c8bab17549898346abeb17d43da55f3821e4c32af8c0d702d548161919204abdf38bc1fe55ed8dae473a5a6cb39169957ae2f695e988e63feaaf3c5f10bea0ae2956c03d02e64ab40b155e582a65562af1c33527b941362fc81ff209957861b095df83424b028e7c6af239d47de88b91f7207157761ab93ef05d5469e1a891a6a9370d44a4c805329350c86161832102020ba2771c2c306423b8aaedc249068d57660d08fbcabaf0d6c0cb55d58cf6340aae9c6a502761bb43eb536da6da18a2ae8c35703fa53b244cc3510586526418e889907410e16151838526b618a2ae7c029002e0412ae6ca1701de2c5aae5ca0d01de2c32ae4c08308e202baae3c6bb0d860e82ae2d069204204d47a655c386aa0672ae0c6610cde0c5276ec6db06aa3b72adfc2af074156f61aa8166ab7715b42b385ccab731ad42c655b78bf21272916c6af210a48b242ec55f10b956d60ae83450a2610dc91454538cee514aad9c6010c4d56c62fd858cab5f17fca4255ad86da0b0408b93109dc348741b6815d1dc21f829dac24f29e523062fa950f04fa17fc4604ed5a76a056a4c6c66d0cbe0c4a4a8c13102122fba49fc3551da91c8e49f898d06ce0db44a846f786aa0e92002c4590a06058c39187210dee1c1421e8005011556ae1a8949aab530144a0e4f6f8c32187c23985ec8d573dbc3554f7182ce55c412a4f6f9ee20a241208f6e8a77154429d45318a9214c2ad3c037081601a2ad2c59f25bd568e26881289b1b00dc2058d8c8e63102403446fb8e621bea6a5c4051a954e2636c9388ab430cac1cf559f8ace1632acec59f1c321bc430d85cd078217cc2c6471b818218dc236871aaae70ed4ab9559b829204a2accc5f50509565e1bf81aaa55f030c957453b88e214eaabcc4710a12112a7b5c545090d1aaeabc8f6a80d7474437c806a8b5b178435545a98b5216b433855958b3e4962ac9c01700f556463c48486ab1f10146f6558d877a1bc2ac5d2f504b5562625d83ea8e3710c438d55878f121c5aac2c3af087d560e114839ea7f3037c9fc4d978bca365aac0c46d0a9a1502abfc149257555f6009926eaaf7052c214550588e25412abcc22f1ee155de13a93b2aaeb154426b45998b3a1662ab9c4170de155c61ad8097033955be172920500a6041aab6d1ff23253e1e2fc82ab2a6d216e7c3885aaad731141b18be296ab2d5460a8361173929f65cb8c6706c2303252fca5f16a60db45da4a5f86ce0d8c59e4a5d96aa0d9c1b18b3e94a3133c2628670949f293c5288a5f06da29f2527ca4f14ba0d845375569a3fe46aa4c6c93f131a259a49fc93f129d50169ea9404aacf46345cb55659256268c0778a429f2b3e547a34d8d9b1a556a08ec1370239558e35c86730cb2156c8d1556180ae0f6aaafc04d0219174622a955b0ba21e0c665843eaabb0154086555b88aa12223b3c675002a1d9aa16c00907cd24fea16893e8d1f15b4347453f8a7e1c4c0575559817a515aa01c3672805555e5c08bed06c2313a5facbf517060d846284c978d0a325a3bbc77702c555562908cb8aaa703fc4084dbb810602046dd4f8f8546245242ac07d00fe065441c88551f1d55468c691f1230d3c762fd8f1c9c0301f40408e00aa9f403c84bc2872011234e469851911793b9e84b8ee68033006403e80250022008c89547cb80fa02043e547138d6202ac389554d80fa020435d86bd05053fc613182611fe1552e2fa88c6a023020c0409010a62f01f40409316aa9337cc2f5536ba17e04dc831507d826a40627efc2bf26d53da67b48fd29f1b3e3483e81771fbd551e15384beaa8b054c0834ea7849e2342433c0ab01060204433491182e6069a44dc3531d4d215642a8911049e226aaa1c1fd27b915fe2fc857eaa83273428f8be0aa7f059c289553d97be146c4e649cf8a3a14844e7553b8102020c6e25539850602d4927553786ae07f413e539386c64e4ca06548186c65204a0655358a6a156aa99c6750cae194c33985cd045616baa98c4730c3d54be05c92d2aa5b48f42ca81df0422091aa95c6750ce654a610d85ccaa4f16bc2e65525904a12fa788c16f26410f763d083dd1e2114ee284853a8ed7193c16847638ed6524236fc0b708ce12721e6c3b10dbe00343b184ab0a320f32a91c52112e1548614b82891d35547e1e98ea2a643524422c9320aa3b0874123551b817e0a12a8cc459206d4df60dd937caa2f19d41e95515864a0c4a49cc93903ce264a4c8c0e90d8219dc4088860931f4d9c68249839306263c4c855138d2e0c6aa88c2bf049e0d32a87c5f52a1b15b42f4550b867a3a9aa84c361230e0e0486dc24921b5519614d9464aa0f13246975505878614142295503a79a00b2a80c10f0a2538de0af8e36a9ff1a7427b54fd817207029fad3f5005953ee2569412835315240d454f98d860662a7bc6b10d8953d628c89fca467032491954f386da0b041a354f18c061752a74c28726e1421623c861c9f0f53a48428f86a9df035c06d850ea9db0c7c70d46138c263a0aa75c6c1032d53a60be8f86a9cf19dc17386b70ce14f6e942899e976f19849ed4b5598de2edc1b68b54a9cb) (ReplayFast.packedGroup 6 0x385a517c2530aea50d24f4d6070b5d279e2ba81dc8e970d843a5966c93bf500c5e545a9875a1dc20afc15f0b520d6c67b49c7959a0e0a4dac9b5143526de4c08a1b01de2c6a086c029002e04324d9c12501cd25d64ef851b0a4230ca0afc4dd02bd24ce02b8d44923f07cc0ff802c8e7f4784aae46338c665994499463381de2b5a0afc5a906b60d5c26d8633123e057c4d98a19124654f433d86a30f9e1cf412596672cb613f4ae5415f923e18cc26d83570b520d6c0af893503421cfc58c415f82be06840778fdf2a79057e4db89cf2cca599c0af8974936f25fc8168954923f16a448f89b58a36340a4d6c51b1a0126ae0d08ec2923f0d6c2d48751a44a2832319c4db06a6313c1a9835706b61d444ef45a986b60d5c1a9966b0b5218cc4d589e913ce271c4d6891f057e583497749ab989e1d464b18ae9175a5134626463389ba18ca2d4c63309ba3e4c0ae835b06ae1d442d489ab136a24d44c096672cc926d607789b4935726acb329667143516a63a8863309ba13641ab835b1f2639e42d48a2f135726dc4d58bd3a4060d8c3ec87490ebe0a346df4a2f86ae0d6c3198f9302ba13743a88e7909b216a450d9667139916a67c9815d0b5224d44c0966712a916a62d489b59636068439fd64715ad16a60d08533095a148466092032c8e1cfc97787d9166e0aec3af8699233a0e0c7b3835f0b511d461ad966b0c6613741ab84d91f2639e42998e6b06a612b436086b71a5a1d4434c919d1ece26d4338856d2159273e4bf8a1901de2c624dac63306b639d47c9475182120dd41a093d512fe406473c90632cc604d40b3957d1e8918ce517966f0c660d4c1ad89dc8c6718cc1ad8357136118ce1ad87510a3e18ca3a8c4ad0ea2143c291965b06b6273c5e946338a3a18cc4e5475186b659ac513835b06ae0d4c0ae8a2f2a8227743a89667136959beb35835b144d28be1ad8a2e945714742908a2aacdb0d841a4566b89b60d6c87c5669a2b644ec312915ea3db39d48f68166accf1f44b2b45a98d821adc2d4831aaccb27340778954acc7406485f813320c5075611581d504f5598614a829121f5597e154853ea89b19eca26565d82e25032b2dc3630fc159660b38f9294fb133473c91fe94bf297c53e565786c651f2b2ac6630cb619a4337958aaca7037c097564f89fa1f828fec36d23f92e0e340867b170558863419620abeb068cb2351518d0a4542a85c3532a15529e2f894a6a813009ca044f7986aa3de2af2c41b2c9d561622a95848ccb195c332524b8d5e57d25c4d24b1711550e19a9542a9931abca64484d855e2132a60c03100d1521e0a294c0a8f711cca434f139e2651eaa47c171291d23be34e88eea82f17e4a0b533188665792309c5f10c251b2699886c8a7f70b2c9fd565186a6512a9f9c5f127e5502600994088fc7004c3f1540b8cee502a7bec6b11ef923be33d88eea82f0d4ca0b564f88d2585ab26c5e708ee02bab25c0b31d2943ce05990f2a403014c90056498bca3aca5d0c66117413a36746916a8ccb197c33686652bdd591ea068acd959a480ab22c2a10c0e18a2b21c47d0c5959061b0963aac7f0d5415881b3075158f61ad857eac770b0434652c9a5921a829bbc0e926ed58b6202962ca5634ac414256398c0a1a0c44256378c0a2212b1ac1b10ab54c6e33a931aac6717e47ba5631a8ce58be1479186ac5b157c2c9562b8bf60d4c15390a2ab7f0d4c36c95beac53079c98a5145a2663ee41309144ac4f589c6bd860b1b01589e30186051aed58966bf8d870c0236129b5d36b1e89588e865906d026e3d4218cc319024d58862b1860b0b29587ea158447015d5876278849309e5586e2af8ff929463c3ab0cc61f0bcd43f636d90fc910b2214313485d8c0a2172b0bc5570f61585605f81c6ac2701548f0810aac2342c482781371e4d583e1918e1aabb7045c831434f8c0a0d3a9acc2c326b1567e3029290837306e4367552d8be6567aa40c35f2bb54c6616087c6a54b157c3f287e70f421e74a964e778fc2151c7de476b83ce1e8439e876b0af91f062ae864910ca17a23a8c36324061f843ec85470ea118ce1b186330fc11d463af940c8c67148c2a391ff02ba5202318d0d921ca0bc482442ad885a0f4a005c2ad0d72002cb08837706aa0dec19286ce855b0ab41bd454199220f2c65e42ad80165844b07837706aa067406b92a500fe11e407282ad0a821b6c31986c50d2e18c433882ff0d9f0ac41d4434f8f821b3a156d60f06ee0d540ce92a5055a1b6431742adac1e0ddc1aa819d01ae4654299850901ca002cb0892a502ba01fc1af84790bfe148c6e590851cee167c2cc940b05760b24b0980fd09c613840a9802d078e58541248255055a031423e9617263219745f68751069d4c663a8834f17d51d4698c8750ac2f34a432e8d2aac2b37141e95613a986379415880c49bcb10c424c400b86ee0d7c0058de50bfe343c3a48d0c9bcb0ddc1aa819d0db6584c6e586330c7237940aa83a8ac270ddc005835f0bfe16fc83d400b86aa19cc00585bd0c6541ee003907b0e9222e2319c4791b9657b431046318ae239dc02386310c660312b08d1c100fe583e9938376965b04dc596549582725252b06c0ef13bd41be15f906ea92f02fca4b53958daa0d449ca560b80aa41841ec5609810a098446856079c5e0fe2b02c015004e)) (q (ReplayFast.packedGroup 6 0x212404481df117659d446f85f504fa223412494f311d10f962e288a884af1a0435187cf0e7a20a415e82d11046077c003805f00b6200c19d824684671b6c1aa9280842b205c4098819205220320e5c24f0ef104ee0ae966c822b18049a640078ffe22a4a3b84d9111608cc47680070d1e04540e587cf0e7a085409d813310c60c7c109887a846704ec10a8133022a1a3c08b823321922232119c877063e217a10ac8a3022a001c45988a928ee136446741cb8d46463c33e88ec81d7033c0e54007822a1a7443680071146029c030805f00b603ac46a81c7034642d478a8215217208cc8598037075a51a43b84233885622a210ac431115103ae4548431027622a426c806100be016c10a81371e5a0f9402d805f0276085409b886d0d1e006c0998ef3001e042c8f78f311b16067c075854504ae02b4053801f1e66153c36282331e5e113422585f50a1237ba119c05f00c2016c79680070466121c3c2876f2922045c18f88768467029c02f805b003e003c22a84591e564a8c7764215827603ac2a28115111621b434780071146095c02f801b04661bb43eb8135042a42e47f090bb1c3e47bc3d7854f0d8a42a401a80690de61bf49238789091a22b441390b6915b02b4053805f003e3c4c22690bd2bce18948574827a9ae19f41508607259108562a2816f015a017c00f8551225240140c1818d212a3e840678031298240dc3798459045a085489347d780be016c78a85511e651bb609d88a909b20f9625d88ce846705bc056806100be016c00f91231e5a42d409a8551200244940c1818d21263e7c06794c1000a1bcc890822d042b112c0e5c4f902c504ee02f805d00b6072c782868f000e228c09d886d003622a40d181391f861ebc823803500d21bf43c48115042a19f435187d50dd610c41f290548277045445182150cfa1a8c3eb86ed0faa1bac02f805d00b6072c782886d000e029c81e813b038e499c0198545104e415210ac88b11b9072e456811510da1a3c00380a700c2017445888b5038e410c144903f046640ec0e588b7231e463410a48b7a366228a45ac8ad1162222c45181151152136447688b38cfe0a2482848b191460454454888b0346235426c829505124e8c47648ad822a228c33e86a30fb21d7c14a82890701209e03486fd0f120f96b22848c822b22b445440eb915203ac26c88d50a3e22a407584d9104e2352075c82910da200c45480a710da06fc00d800f020e51d446a84e51146222c347800700c2017c02e805b0342237447288cf022a40f478090431f820f940758e55047640ea08ac88b11ba19f4436801b001e041c05381bf0d1e001c030805f00b6045c08a8877063e217c7c18fa71de23f847f583e51ca922be2998f669117001c44588b0915b51d446a84e511c9222e00388b7115a163c2dd88b500c2017c457888b0bfe180c84f856d0b7e22ca445c5bf111522de2df88b691171a7400388a3115e41ec1b1888a916f12e434e886d09e522d645a85bf121922c62de85bf116d22be2df88b8915b16fc45646d188ae1b42450c36126fe461a448c35b04f921ce33e860125911a3e34787ff90da200a3f6c7ff0a421fb2436c86d28ed2086410852110e521b627388a88d1f21b409888a91146017c02e805b0036003c347810b17de4ca40cf84d9119e463c3ec875f07060d7c1888877022e0a54827486d9146017c02e805b10da5844847868f11d2224443b8379115d224602f805d062251841af88b111b91a3e34788e490db1a3c43688e491131b5cb3f486d90da03a40cf88a31112228434086a30fae1bb409d811721122242450c0a70262071c44ec4d9115122260cf88a300be017483f887690db029c09881bf038e067c454868f1146495426c8373113a2284436964711112286451868f06e6227402d88a119b6045c1b38bf4914301748fc906306ce228244ec05d11e22274443891906c6576a83fc31121160d7c33c8ec4916316443a448af86ce4daa438c4e528ed1a3e9e185c70b8621c42e588a300b641fc3438007116a22bc34790390fd21bac314829b0b7a4a94458468f80c2017c2ff86050c0622c434788b2a0ff172c83f48718b9621c2b3fc5f928a54d0e2af9342acfb19fc340887a83730cec0dc567b844a549ab3cd4d90bd959de28e8bc0aceb1804a26d44d0c4d3dfe22c93009ed33dfc7b45673abae1c027c6c07f015d3dfe7c6817d02e23dfab38c6b90d820ea2b37c14b02593e5e12f8f96a82714142389412acd7180c6744b838cfe2e0a9fad2f927e959963588671096b12d4b3256678362575ab32c4b3005949b61e1926cac4f148465e562586620e7ab06c625091930060678c00a45b48b40b655cb8cfa18047558287259155763d087b31ee6116c1e84cf78ace33daa18d48f28620192a41c5f50aea094c2f4507d8a9a126266dd07d1e891fd61ab87f49457355c6ad4a059456281428f8cda9d2311cca414e5fab1e3a4472f554181024702a81c289201d326614a90188a4f149c2928c98a89b11542e94eaba4223aac995543580b6011ca8153d58ae611242f7519d888e4672977c66b0bba144a912c52119813fc67f886aaa33b14d428845878b0e0f5a7efc5cb09e10196019813900c93b0eb1396249b874ccc6e194909a8b0c7c92a4d01865e50ea3e2c7c51e7533de10095b09867077c32a4acd8abe) (q (ReplayFast.packedGroup 6 0x43d414041fb83f615a44235047a23a2842821d555142540fe009925aa07b57dc92d9326a07752342f5431d85860c7418a50059fc20c5a800c05103393f861618303025203541734fc3876a4a227e0d069026e3d327dbc491015d3ed602d819c8a8f151c3f04fb18d3a13ca491d52312453e9e28e8c3c9f4311a4b034f9f8d3a13b2685cd0b0a3a32f27c6c535015d3e0e0de832505620e7a7bbc2cb28793d9e32a92491b7d3d8629a850d2456110c22390d29e670d8c3a44f2b858656ac7958f3181aa0c5a797d3fb28213cb610183209e5720a4a4c4f17a072481c9cf4a2d913a28b278ac67b04663b7414d835f0d3e1f843ea85230dd6590c9154f13895e2232367c1bd0d9d3c1619d84f69e030cec4404ef3826648ca768c1df23ed399e1638e669d4334046494d8b8e9a05d41a44d01901232247508d8b16c232545e194b906da0b042a2816f1e2e480c98885230f9e48ac3a6961d097234044b48c7b15f2044c768947c9de310dc7354eed8892179a733c1b1033a0bcc93f87011cce3dea768c5190f293afe12485f906b6437a750cbc316c23254612918d0f9e1f643a6875f29e6396e1438dbe8c1f183c9cd4de7a6a2097cafe46f78db606dc37b4dcf865e1fd26c5cd8b1925220636d88809b172f0c64a8b61192218247c44c81851e4cf2613c36d058219ec8c687cf0f9a1d343a294f3051e0bda376c6030dd92f163f291fa968f185c05749df93be2f145a34bd7806a412a5e2c9df2bf62ea24efc9df06c2500c5b24807900e3a0a4f5d2f504b11eb671787ac8b5316a44f54afd849e4dc24f7c82104f527ae4f7851913d527c62ae88ba93d327a4290851f190127a64f8851d13d5256e15480ae923f02a40df4919857e4dba486c2f10bdd240e48189099212116422a8fb09213458c2318fb492073edc8b8845d22c9066e8ca819a9203039491548f1a32a4c9a476d677178923a6611851d184d239657e851d15ed238e11e8ed491bf453c57f48dd8cd619bc4f448d9ac0a0baa46ac2b1015d233e05a80a0800f001caa048cb800e3e3245dc0072cc912d600384b49173001c9fa48b7800e480245ac007123d22ce003965e9163001cb2648ad800e587a15ac007056922a600395dc9147001cae4489d800e414a2b8c0070ae1223600393849117001cb014887800e379a441c00724c121fe00395a890f7001c9574877800e4f9a438c0071da114fe003853e90db001c92f4339800e0ce2434c0072711218e00394b490bf001ca074857800e50aa429c00728392126003912a841b001c1064847800e4d62420c00727dd20ee00393ea9053001c9c143cf800e0f3a413c007254d208e0038bd69043001c7504819800e3afa40bc00723810d0e0038342856f001c15b41fb800e07ea409c007234102be00380ae891f001c247402d800e00b2406c7b30f5520264f6852118f5201e69785ae9007077c7ee47ff849e17523fbce5b0a211fce003922b255e08ca3f8c56d288d1fb612485e88ddb1baca3286288c630d4c1d445a98a42146c63f45078f7a4d321f2c007096a527c01643db8ce20bc6003895a84af001c9d04215800e07d49c185732cc902b66e7935b2699021e12495ae80c317d4362405f830606fa02ec4bb1cbd016e003810327e1007e96b869e803b0354094401ba7f204a2003c00710e222a2007c5631ec1001e00f800f000e0f941ed400784ae090412b801b0ffe08dc003825700be017402d904921b23c8c09b90ab07260a54872401b8036001c043835503be0bb400e8257054e095443680ad013a0e4c0cf821509e212e402f805b115210c43ff80e92932100c03088770c62532c2d482f11e4e443c28391088c63095c00382a700ba415cae98f7704c6215a2d4cf4522aa456c283c0370b5102b602f805b0ffe017405682972c2102b6454805b0b7e02b402e9622815b001c12b82b3015a187a10ac1df0036001ca4c8087014f0dec76e401b9152095c00382a710da171400d87f110121fcc0f380a6803722a421885c50b7e095c11b800f10da006c0858087000e017402d92f72b8a06dc46a821510be095c00382a7056623640f388530906211a10ac05d00be001c12b800f10da006c08592f707260c4431886ed110d029e43688170fe6381410a87f6810f021ca3f889d11a9021e12b8007054e21b402f805d0036003c4018105101a1fb428392f707260c44b3e808710262102043c00704ae003c00d886d1006041405382a701363e0c35588bb010e20a2283c7ed101a21b44018807042b51bc003805f00ba3db41af8257056621b403082150d2e16bc2ff8506900f201c33f88210fed1fb643688190fd920863f982bd1f06482a40cc80d000e0c94b3e88031042204e4148b6910bd2036007801b10da200c08280a704ae001c153809b102e215c41d886901de2034355480384ae001c1a8832f100608dc176480d810e232a401c86d0036003c08347d786f60cc41a887af8db606ec1d1420b84160a1212bc8a900b6095c472800700be0cbc2e285bf048e236446e81df229d095e42f88e51152095c003805f00ba016c43b83251eda091c2e4835f0b8a16fc0ef900d1206242481489008ddb21fc8a788828d1f1b6c0db837b0ded095e45488e507ca1a0435187cf04ae172400383550faa1bac3d9874d0e7a1e842df88d911c6237488d923d0abe) (ReplayFast.packedGroup 6 0x4d568c687d50f4a1a0483553458d3a4d142795349988e312c0078c24a68b3ec42e48c472b96312a83fc67720fd0f4630083d108ae189a835c5630c1a41aa17dc2fb0f994ca613e828518e252f2989c52116914b5e2b18eab0c0221cc1248595053609ec10894bca55f1804b1695b2812b0d5c04a4e679d9a399a680c69d1a010f1633583c4a5531b54a8552818052502292fc30b2ca548eeaf585e8a46311dcace51f7858655ba6cbc4791b2d1dc6204877096d31a045b445ad853658221e2c3c50b5943f691894d8a15b17d49de400f8d12003a106c20d22c53e7e9dc8b0285f70af417d4ee5846e08ca691c0551bed2376a5d812b058e3b92454c66111b90d362dd834d1152550c691920121f1348e1a695d11152550c6914f15879632ea454c34d0d3a22a40fe832f1b9e0a9c5a085bf06ae37dc11984f69683013402381d5048d28b634a866d16822102454cfb1069a16d42df83d311524884ae882c70cda198c33785bf0b761a746918c73225a0fd41e384f71e56477a454c34d0b6a16ecae885bf03fa08bc7d88d2306ea1a541ab86770d4a1f3c3d988a905d6040c07d888d23ea48544698f15111628b433391df02d928b634a8a2d14a207748cb824914be0d9cafe8b7a9153348c1e986950d3a19bc33682c705ae31cc45484f71e5739ac856924c91531a541ab91df0336026445483f526a53c568fb8b7c9bcf20640cb46eda4061bb43ea4d5f879625c21a6c5b50699348e92f8a1698e7510c46948f98f8651421a6c5bb06991f8e1e58bcc869b23e43f18ecd069a285a3f1c69d11f21a5c161821b063e0c5c639835129321f8c2df956f09ee1fec87e4c73938223e25c7c29d1b7d2d5e146939e91f30d349db869f0f9e1d3447c4a598b7e13da2b8c57106ce34aa47ccd2316f91cce5548d5b171e357c9da8c028ae357644be434d869a1a5c161821b063e0c4c1af85711d9a44ac7a092068ae30d341618697063e086c189831706be19dc52c89c106a25264a4d8fe10fc63acc3a48f410fc217fc4468571010623e427d87328ae3526c18f821b0d2e3cac2b88b4187ea16ba52cc2c30d2e0c7c10d8313062e19dc4e083512932526c7f087e323ea2236358930f095a22324e0c2c30d2e0c7c414c21b27c90d362df834d138220a450ac7d71f3d20a650a8829255e2dea50acb8318e61a7c3e787a10fae48ec87c8d271007200caf149c1869a3ec2260c6c7098120a690187cf0f663d04301935129d2297a1a6c82914b20d44197834d24063c543e787a10f6628544e08a5516ee379c7ee4a15a4061f3c3a68f150db62d049408be7142a487428d815d1f2633f25a0d45f0c06344a1a6cb810d021a7c3e7874d0f6634646938bed153a0b0412785d7069a10dc2808e6b1a05296663992030fb21d7c95492a516822d5c52c52a998e6480c3e792a9255d31ce5c086810d3e1f3c3ec92a90ebe2af496b8c72a54b4a9452a52a98e9a4aa2414c6950b7e1a7433b932921f20d649aa80ff2bc619a433682c71022080c41483f5262606bc0ce925b289259ea989c69d26254cf676690f8a65316fca7f4b7396e6146c4df4fb18b7e3ec2989c6dd26c52d5e5ab92f7854636fa96bc2a307024e7ca0052af9a4e309c5f352a9a4aa4eec89452a786c63d02952cb4b25522e02951c6b126c52a3e5478a29049e2fda940c6810d3e1f3c3d9927f8ac24d4414394f0a4cf180c3de87e5295618a2930c55d0cda4e042be525fa24e481c87193bb2255218e19a884110c53b560db942f01ae4c9a66bcccd19ad1a361aa833b035e3b5217dc745022e1a3414a82fa9a134d1468452559a4e2fb462790f11539218e431802704ad348e6918d2b15324ed45f4524d8a66463a87ec359065e06dc119912d054e0ac401480170bfa496c87e92170331492613a924ca25344a462747518ea21484919c51b1965481e50a8521197548061a982a71e0147e63018d66a3ef183c69151f188da187202ed15b22ae418c8aa8faf00ba45728acd15b22b2457484d80051f5d47be84d91591e8a457485f9019209b140ca18420986b602648264095841202541424b55802a07cca31428186a617e4140884c94bb29745aa51c196ee344c54990f11889314673a810f05cd24fe2fb8675127d2c3e9a48b0e977f2d746288bbf2c76259a8d9cc3d06c22f6a8d0d38716e944b68b1820303ea44b28c7c4ad278233428b1c3591c520bb40818840a25b0d6402d884105cd44ae9128a1aa25329cc5d693b51891236616288d8a24f2d9c29089bea24b182c9cd4b97850209f25c5c74d0ebe22825a9d38d0ab52cf610295e2965f1a8c8f894f294932c545248adf276a2cba4a3cb5317162e5c4a395f51679448e33d86ca942f589c50b5121a7ba13da88ec051285d437e39d874523c5434e1b38f3e9ccf0cd433b935506b203fcaf186691ccd43261279550a17b4744a0c50bb82a205541d150b986b64c6a85bc70103392a7e05482b8951f2a3c54f50b5813e53e2859d3cd020d42be0278053033942ae989815a90bf19d47be856b10bd42a63a491f4a12b1b6c8cf5093896a1432847c35f1db9422e10294ec840f0a9c11941f7840e07dc01650898a465342105c5fb041541fe1ac912ca0f738742ad50578a361484667505595ee414e29089aea097125c2488644a093016c6a248478cea1abc2b393e08503)))) (q (q (ReplayFast.packedGroup 6 0x1ba2307c36d1e7512a634081698d421f643af87cf0e9a057e1b09187050e0e0209dc15f02d204ea1e6c3cb184905a626e800c82bf43e40af84ab001a05a459e83cc82d300340b784ab026205a42e08d0b2776343a0afd0f9001a550c587813b02be12a42e08e0503be17ec3724169961e05a44c7413b8c1e04ec373834d20864494895460f82760d64307800d036203fc0cb9269033a26c4380833502b51c661ac90f88c1f43e438c860f02751c6609d86e7001a284c87c83cd879a1c62509d0f913630034aa1813b9362003409d86e70b821a0435084e70faa1bac2da9345255d26c634e89b109d91b962da8d0b1a0e1b9486d8eaa9363171409d46e59a0e21cc68543659416284c1f189ec82ff14745e6413b8dce003409d91530262411c34086a10f9e1cf48f9816902fe0d947de413b82762c4409d86e5001a139c34086a10f9e1e84078413b801a1b9434086a10f9e1cf48f980e9026205bc0b4800d0d021b9c35087cf0e9a26c4b33813b17c526c634086a10f9e1d348e08be28dcb12a44d884a9001a04c44f290f702d112a64c7816f001a04c458781698d024b448e380430d421f3c3d985610e7a47cc0f290830dca129c25481688e332f8c86487189113180c47048038a1249ca373c4ab001a1b9c61f868109ce170434f87d50f4a16d49a446e7801a12ac34084e7233228d4622460f967a0032255d42318850f36340869f0f9e1e8440141158d622222006c115001a2dea17dd3131375003608a912705f600341a6811527521f348c883cd16fa2de459b93c517010f365ac82d116b90bee2e08115001a12ac17d834d14aa2de45bb8b370d4a093c3e787b326e2182c5c042fb8dae19dc17982ab0bf21ac41ba9406801b045400682fb254a2df217dc5c105f5003634e8341022a00340af86a50faa1e941e682fb040217ec2da85c526520a6c5be933725ae4d445ce42fb8956003408a8b770d4a1f3c3d084d905f63402255c11523410f3635287cf0f42057c34e85c10956077c7ee8b7685a34d441458f40822b0b4408a920685a31a0408a869f0f9e0f34168800d0f9a46443a68d09259a3e4c795815d0d2a59b460d8c1721a2303a2b8c3ad0ee10b462e081150ae20b441e68d13069a1a0434f87d90ebe1f3c3a687a1152e346c5f388a124790b462b88681022a1a7c3ec875f0f9e1d3439e8b15057a0b446248a9711422f9a2b8c3cd001a057c2fc8681022a1a7c3ec875f0f9e1d342b881fd2a122f9a2b8c00d02be1a0408a869f0f9e1cf434e8b15222e077c255c5bb19dd0f3662481158d02183c878834d1f621a7c3ea86eb079a32dc08a8570879b3ec4878834d0c1e0f342fd8cb70ae24eec6908eab095621ca2b8c5710dcd38267788e08a4ab57344be460f879a1a047d8869f0faa1bac65b90f1069a183c08a83cd1f6232dc878834d0c1e495460f90c91581183e10283590d021a7c3ec875f0faa1bac3e7874d0bf61714a84860f268b4eec9a2460f8c1e307a9a2cd21192a18044708cc0a1e332dc7d883cd21e216d4340869f0faa1bac9578115a7762a7408a8d20a55f34ac92ad1251a3943c634e8341196e1a047d8869f0fb21d7c3ea87a5079a003410085fb0b6a057c2e2932905361a049cf8d2125ae34aa65bccb7069a43c2894ca731896311cac18baca1e31a0434f87d50f4a1a048358c469f7f1214ad94cb7996e1a741a086811f621a7c3ea87a5079a08042da85c518964b5c6234fb18b820f32677c3410ecb172467743cd879a0d343b28cb7231a1f3c3a68fb1224a49527d8ca9521e22f9265bc6810d3e1f3c3a69128947b136487c4a35984a4ee46174765879a0d3451a8765147a32dc68891251a3132de8c687d90ebe1f5437587a50f9e1d343d081fd06ae1a048e393b919724abc65e85f92a121f8a51ecc8d224a32523b2c3cd069a28d4006876512ee3ec47df836117c51d96201918d0faa1bac1a68681001a4b448e380430b9213648c98d071a1613e470487652b6528d63408c45188e158434f87cf0faa1e843d986eb1ee630bc9dc8c250b9259d462546e7947a449451a43cd8d021a7c3e7873d001a0f343738b1123e63e1465b851d19f234147958e6b0d2a10dc68c8f211a211b9e25c86810d3e1f3c3d08fdd1ee61ecc39e80f10dcb010c2b091f303ca420c1d880cd0dca1b9c27f93ab0526175a1e6c3cd26ce3ec626c8d04879b100c340869f0f9e1cf43d084b90ac23dcc7ee83cd09b22c3a1e6c04323e6079484180cd079933be15585f9265125ee2e284f2801b00345bd800d0d4a1f343a28c4912f633bcb208be69f3f1a74675c5c909e512ae14d82492a6d0bee9dc8b66801b1a7400684f281e33e7c57c400d801a2dc433f800d0b922df407885c516ed03c635287cf0f66471c5b3845b275603b63018b80801b0bec4b99345231a1f3c3d087b30faa1bac17d800d069a17246788ced0ac604547558873151a092414d9537196217ecb3a8f7319d5003617d918d0f9e1cf4585911723e603c4076800d0b8a33aa006c6810ac2471c0f2908307620034658851909550bee9a2918d0faa1bac3e787b30f420bec1a68fb10b9225e44be8563022a3aac439892b04920a6ca9b89710bf659d47b989769f634d1417d834d231a1f343a2964126aa2f9217dcfb1231a1f543d2868105f641ac4bc42fba31a1a049aa82fb1625) (q (ReplayFast.packedGroup 6 0xd4427b80ff141e4f72621cd530fc23552601c1af09ed2a3e33b85cd1e2644b20e5c1cb06660cbc54781af15530dec1cf4a8f83960cbc1a884f70daa386a515c0170cda198c337935309ae0f8447a47d78fae13da0e5c237039528a666d9062941f49240ce41cb8566072a462c3cb1509072e1978333001e12fc8b182b103960ef442b91928b370f2c65a41cb865e0ccc714866306a2003c25f93dd22c60bb427b82b10b7a0b1412a866d0cde373c57780af09ae14e423884790bde0f1c1e481cb19ae2a3c66f8a290c061de20e5d3391aa228ac6018aa90396356a199c351065e0ccc33482e503fa166a43acaef2ae9166e1a8832f21f21b6c199866905ca0b9c4628a1906660d441978669046e0b92199c3332932003c34c832f058643e42cd939906a22204621459b866643e4197800f09ba1a64161949906a2305c10f831686670cbc87c833306a21b6c70d4333846e43e4197800f0b360a9c199459b9002235c331866f06a20bb436d83a919862bbc2cd957486670ccc197835105da235c162825521f21b3c400866d0cc619bc36d800f07462bbcaba80af07ee47241f99033043a17bc9038a0f10e93c2e35886af277d3bf646388f28b3719dc77d805305ba07d42cd8ef09df716941234d238626087c1cf4cef92b2135a31fcaef289e049a15bc63f056e48aa228d1df0052114215bc537056d29462cd8a509163159c2f988b08f471e8c6778407081645ea3d1d1791ea610248bb434d869a1e8a479c6af0ada3bc21a6c34d11e604cc6914ef19f3a3c4c016463da39240cc76f434d826a0d3431e4d239df63bf231ecfe9080e3faa1a6c139026e3f2c2038fcc866318f46ca400f86a20cc4197800f069a32dc1218cc4996f54bc65b400f865e0cc400784ed046608d49ee84f2866752641bd4331801e348c199833104663bc411b94989de3003c69183310666029a198c00f1a461b5419884ee9a47003c27686db066213ca5c4c67701f6040c16b8b89245e0772198c1af01fe0cc2677cf55080a3d5a60dc5a1048d176e1e385db0b5d2f066978d2295bb110c05744a989521a7a50eccef1e4d1e8e7858a1d0f452a5e10d8c1a942717f41ca48c595ba4b0a3d1c7a31e191bee4628a12801f0d4433b800f0d5e0cbc37d8a9711ae0bb4331866d008e054c8594a97847a1bee5e086fb065e0d4427986d5152e386e1bd83a098ff17d47ae4bc1865e1bec007835105660a9c11b949911b2288c46b82ed2a5a19b412a8df7002e2f0463f85cd09de386c746c8dd1011386e2ab8dce98ff16f42794bc19a5e4a242f74b5f96be320c5e093c718fb320c63f852b18f91f5e2de951c8df71bec70d94990fae13b2717d52d10a6371270dc6fb234e0544a4c8dcf86f64e526abc6d9239d243624e846d110602ac4864d23a5be17ba37dc32f06a208dc44090f883db1bec0f64cefa21610248874cdd9ede17a266ac0a92c31333e2f485eb01060bc2662c35106661b541d44cb7829e0bb2007ccb7001e2de62e384f286630cc41a88b790745330e46b82c52a3932de00783510b8e4df42764a0f851e0a5c14a9138869b0cc4507400fa40e003c34e834d09e532b60148017020d32966fb82ec89531f543d284a8942b168cb03434d801e0cc41a8834d1c3628521a6c205069a003a62cc5fd1b290d3634e834d0b99310e1618c1698370d44161869706260b0c34b9004971338bc8e5960691fb23f47ee4b7985ce497c0ad4a0b806600c435548c5918a282a50ec40b080e41e250ccb890741283e1a8823d02a60bb2502ca250a291b3e36d86ce940349d41e348dd9d1a306c62c8f4c901b19b41e3400f940a13cc2de800f14320ccc50088dd0c322314836896916c21ffe08b8c84801f28641998a1d0b7a280446e880d141e003c5b88cf517ba0db416087fe801f045c0074a0f8c32283c7b1906c901b26044a1895506da0b0462147ff866616f450e8ced0ffe2a32007cb79166e2954007880d2b05310e19985bd143a25e449587ff8ac618043ff4a19940233c4695897d066623745be81170b7a283e30c8fab20d9282e6528cac940b281427490ea935b26b450c4a05944e1b541988351140a526462195aa940b32dc5028a0f13d2121450d86030c4e1eec8c89151141532de2de86d506620d4430c851f1aae0dec85d83a105da409456e8c511f7205dc8524c4382a2487a60dd323080a3d1a60bc2e505ce014c8db4b5d9a364a146934b4180aa33740148106952f1a4c16194990daa0ccc1a88899044a4012512d259078d288e69182ec943b0d441538dcf03fa2d046fb4a139e8632aa504d06d20d2189482e4a0186660d44a4c95ab05861a4c8fb80d5273127f6358931a8eab1d5435044a98b5212a450e8a0113fa284c8a6851b141127f6661851b13f9287628c8521144a28748a68a229403415c5004a359f7e003c6624a1399aa31fc8a68cce936348cc4fd49a3a2da268a254c67f2baa146ca7a413ba20642248be40edacae5974125400d801a04ec5bd400d8952003426e813b224e284c2e0800d027612a45098b4b13622dc45be8a550cfe0a8c07692c89363486c358867505e62e0c5c086a10faa1bac5b38b7d111226c2509ca1302762dda509c00d09521374254813b001a2d9c5b8867f238e0f2c4d8c4e716c11b9e0ef900c8953468409dc13b189212a45f346e5850e) (ReplayFast.packedGroup 6 0x95e02d837521f219dc12b922103fa1fd433786690cc637dc5118017009a0a0c48f85570aa2156473182770d8a143c15495e708a6003487584db0b7a0ff43d68375141e1e8a141c7f503fa37dc00b8a23244219bc02d837521f20a0c26d85bd29760ff440488dd0a9a31442878a2485071fd40fe8a23244219a402d90f90cee0a0c36285f514550a0e6fb804d06ea1aec2aa82830492133c2ee936b21d6438c4a1955112a91776871955706ce449a267cea109e6134446e425780b643e412b8551099e0b9c33782c702ce143c31f8375141e28a447544cf84ae133c2e18b4100b643e42ac85bd123e136c33b855706ea3c2c36285510b8e016c2e1891f07fe2374b02821d06ea374c7858677236217f412382030d4e041c85994ef0bba1eb64818b5e899f016c12b891f21f213cc267820510260b946fb8663002e16d41fd8874899f43e412b8e6309e63e4c33b85590aae016c48f8dd307a6133c8e78a06899f0f4c02d8ea109e6247c1ba8f0b0cee46c45078a030f460b74262c4c5099e1eb212bc05b21f2095c17682e7040a0b1c44a84db0b8e04ac2de8bef0e4622aa44ac25705ce0b1c17681f5040600b487c84f3024e0b9c331866f17de23ac2998e6b077a135a12bca270b862d0451385c7144e43e436984db2976170c02d83750cee202412b85fd29ee289212bca2721f21b4c2de84db2976016c1ba8a252c0a43e444a854d29de0f9462880170a1e19bc12b43618abe15ec56687e316ce0d846174b078c32003456ed405152f3b0c8af4a2b801a43aa513c95909e643e402d8a27021e3e4a513c375144b283c50cd36b11d5283e5b9955706da54f2503c00d24f623d2501cea1048e17342d288dc889f28042ad844f14492806a728a00912b237492c855a8fdf21f403e807f17de1c8c44a87ee93cb08c451648b986ea277c9b58968913b19dc15b9035017609da400d033239240ea346c4cb0d350fbe42993f286a30ae4a8e407984aa2f0202dc05b00f2139c007432f9ae6180c6b5407980f24cf402d407980b6003c03c90f901fe138434641fb84aa337202dc00f0b920d44197805b0cee07ec5dc87f505ce19a41f786db26c50fbe19781fb06a2016c17682032b560b9c053880110820b1c3378751089254fa0fdc32f00b60fbc77283ef040a016c00781fb05ba077c1a8832f0db6136460b8a97113a22e247ac9030a37281c28d8cd291730e8410f831083f70cbc02d80a703f522ae0ef8732913b0d7c399d047142e410c942912a83f70fbc101805b020e036c06b8351065e07ec36d8551097f0dec1d143ef86a253b41bd832f06a253b402d91dd0cde029c36d83a31cc615440fdc50f0ea1016e00785c900b63f7c007405b86a20cbc02d82e7058e07ec0fe95ab097e080c420820503ea003c1f78733024e10ac5154899a32a23d2399c6630cda19bc1bd85cb03be1ccc2df8a27266e2262399c3ef0b7e095466e86bb2b8e2c1c15891d70e2a191426b405b801e172400785cb00b613c2359c8671171016e00781fb03ea080c02d90f901f61acc2df869905ba08141978733273219dc26684d3113a435c73d9192913b0bc438991928e671abc30c823724e11ace19781fb00b61a6416e8d231cc60c54266956c89bf15cc66791cb0c3d016e00785c900b607ec0fe84bf03ea1acc101832f232612d446b8e631551120e2b985ee80b7016c00784df1a19016e87c919303f62794359869d040607f425f81f5113a03ec02d82dd040a077c19786771406120c986850d1cc6148c265839f115622ea241d3a90faa1bac3e7874d266e1ac47ed84cb23fe398c1cf835f0e66283c2418d090c0247e2241c6270e9233842418d54941f4b445ae47338e66345428e92d119c5280e10181f50cee085426583e493cb16fc00748d7a676143a455c35f040a4ea43f087cf0f42498491a8c42914f35f491e8d70913327949688a028faf2b7442b46b3846e07ee0078435001e0cbc46b9499058a07ec257c2470b7e08720fdc00f0b9613c41979499001e235c40090f922c60ac4331866d0cde0fbc21583c703f602bc199c44308a107ee22280ae8397108426b400f83f6072c0078351065e1b3c26e82b7a5a601ec02382ec83f70cbc0fd427784f60a142fa958a83f7072c0fd823d293107ee87c81cb06a207ec0d780ff2a8642da0fdc801225a005c0e58351196e01ec1588aa88397003c1a88677065e0ccc0e59499293612bc0db86db046607ec35a92491ba107ee11987fb2b5603ec161949906a219dc84a81fb056e09dc89686cf25f202bc2b9853718b248aa257c1cb06660cbc76695ab293212bc27b82370d660d4450c818d198912be19981cb095e3b3426ac5c709ed12be0e595d1039652840e5800f0d320cbc161949b293219dc6e684af004a029405584a109aa237445544d58d32089426a8316895f072c161800f0d320ccc197867729323b3489692f90ae613dc36a8899046e284c66243f3993e328c65492851955072e199832f0396003c26e87fb06a244b436787d7005212bc0579219024e14dc1f990ce8faf0ccc19781cb001e13743fd8351225a1b3c01484af015e049c29b83f32456135c441865f07a64d4a106c08300fa240c45341cb9002072c199954303960ccc197912d03fa0a9c01587d68397072c2e1833318060cbc55484bf06660cbc0e5820d002e))) (q (ReplayFast.packedGroup 6 0x334216ec2dd03fa0b1c44c456f9e8a42fc83194db1f5d0bb61768073066616f42df848309e50ce630e8338890703fc9ee81b111c50bb603982ed05ce03ec714820303ea16d491086950666136c02d85bf047a120c040802500fa0294055884907b215bc2cf9011001a0ce22b7c4db1d4208f443a866b2cf6187448688dc89070dd433b88f3151e0034a028b3a85db01cc19986950cde0bb4228d4431cd614cc89683bd09ba463a176c33309ba114402d833309b601cc176912d20220034a1942ed88a20ccc26d85b50b7e19b43378695004a005c1fa89e52cf60bb426d8ea107a623742a68cee88a316fc2da8695066601cc2cf85a10906114426e924c88a3137433b845089070b14337912d002201f443e9575109111461e984db1d4219b4334866f0d2a0094309847324f6176c40c8d950d8a153c26b941f033240d446e43e1989631348148c46866701cc02d833307c10ce604083751226216444f891b122e5014921433380e60ccc228805b0672120c2e38a048907005c014802b0be2095466744518b761d921f8c55f0b2648e42be43c1a2be0d864318fab1f590cce199842106c10efe6888d190c0a34521b0c07306720ccc19f83f100b60f0422885c3077e0f7c1b08d0f1a16341c68485631e1e528c79d436194be277c52e83610f3e46443cc856f1a1d0f061e0802b09050fc61f883f50f6316f4276456f9a1204ec8c943c38cc2197c1e3433380b62364006833906ea0ccc2e585bf15b90cce19c8073078611442e183d30666184c910856e8c2719bc406456f80e60ce446c83c308a21aa42e186770bfa23d2228c5cd167a13da1e1c5bd0ade184a199c7b10b9601cc1e188d900b6257c91081fd0fea550c3348663113a13bc24c83c3076e1144199918f12b222cc12381d5031a237445c495f8f62170c46c85fd0cee1aa447ad4f723251ec646c87b08ee312e43b848d980560ce42b9895f0907179c24185f504a9184e2da86132cf64482309c69509d90ce6039805b06720f86896955325f50ce60398339067e00ac1e083e10c26171c3d8c05b1409184e30993f30ecb07f4aa187648c5f0814a9643e1867211dc2cf861e867f020c1de912c867318bc2e3862f0b860f84039833f11b23be407f866f0cda13ac1e983c710220ce219fc62f0b960cfa2f1c3d30c690cfe31785c307a618bc2de805b06ea0f840b6833f00e51766054861e867f186433b84ef0c6a38a417381f5040603ec26f8867067e44b226fc6190bc6176426f46358cde19b447a462f80b601cc3178ef90cda550c1f082c50c6a1ec24cdc70102ae06723d8c0730c5e3be4336866f07c21ec42df842b0c3223d61e3886722591ec6039862f27ba2cf41e988f48d2315cc9f9462f80b601cc97d912d0cee016c1ba83e102da18bc3484635a7e62812317c6350c5d1a461f08a590c3215cc27b84f108564d4a1f0c3e100e6171c041912d0b7a266a1f0c073010644b41f084ed0b7e17244cd43e180b601cc3488ef90cc603fcaa18083225a0edc1e1801708e60dd42708ea1124e0f843d1809f0f6206721f0c70102ae052c0ca83e109ad281e11e87a291eb1264750823d11b91a460398083225a11cc7d2867711ea280c34886a709e125564aa8bf48d2319dc7d28073010644b447a805b0d22257c502c00d1a19280e00b802b01063f6445d92928d230f0c1db833f0d221abc35884509337257c30c48f591ea01cc041912d140617242df899a940701cc041912d09ee13542de899b8c32112493248f591ea3f7c277495f8892464a4aacb4d06da2ce45d748f58cc601cc041912d078600a466848639a563d8c693482ba086453c875433f8d224e7212bc449078d01ce03988d900b6095c91081fd0fea19bc33688f50b8216d42fd882b067e257c43183b70492266cb0c89550152225c142829b21c6449c48a953c933723640fe85fb12be4884162825a92ab255476f499789d243e24c9cf531f76429c21749859a52180c696495faa7209f2141c2831a2d2556b0c847918a2145212bc07300b6236433b88f50b86081417682e501f219bc33486630cda0b1412b8a2a91eb23d48234929942e177489590292085249eaab93d706c60d9c59b48f5a1f2016c1ba807309ce13a475083d321d617748959127184e1f8c8aa48d984064ba244ac66d0cde34bc50283fc899f112425983c6895f00a422484b52a7d0a0e1e58cbe84af54b42f988532cf101ce12b90f909ca01cc87589432256309c4aa407384ae43e4272828303fa288c3fa8ca5009a01cc65692210cde016c1ba84af280a1364a5d936b123e155c2a88e630a1e112c47a44af84ae43e427282830fea48840fe8ca500e6016c00685f509b252ec3348375095e1564a29428380b628ac87c82830cee57b2141c05b04ae133c10282830e46077c2df8732902724a44988c27124d15564ce899727b6264a141c4cf00b60dd42aa85dd21d6016c5c186a30fb21d7c11e8283033e0e0c87147ef8c322a5a3d6c7ad1335133e26788eb00b61c8c172866f18a2143c31fc5230c7d1eb64af899d125e490c4cf463fa2561f848754555947a095a267c05b04ae2364652807308a60bb41ba90f909b252ec257c5dd26d5114e8d884ae85074dac60b82dd130909de6dd8887199d095e12b82b700de08f4652425780b60dd412b8011004202940df81070fdd) (q (ReplayFast.packedGroup 6 0x4e3216cc35105b2090cb348a1686a3011c2ec84e900f5083626d85dd06ea08341a8903b0eca11b42ba961886a30dd426d85dd041a0d4423384430cd615342ab84e9021e378c2878a18888717a4698849d0186091a1a8c5e106a10ce60ee805b06ea0ce4583805d06ae1b0c1e9856708860ba4162807288870f4c2b381dd056e01741ab86bd0d86016c2218edf1b8a58642ec82b91a6211b423c8247029e156a221c05523790d46a3d8f6e8673016c02e83591456077431785cc83bb016c0ee85bd00ba0d6451542ed801a02ac19c42d988ce02f424e41dd856e16f402d805d06ae0d643618677118e16d40ee82e303ea080c16c833311e63a842ee8d2f06ea0f4c5038467093a0e9c05e84f302b639e409794d30a9a00a4a7141dd80ba1b0c1ab81dd05d20b142da805b056e16f41ba835907a60d442ee844505da0d6475085dd08860a0a222c56d1a6216842f444438d8615b433184dd100e2e0c2ff84431a2a007c3a48ce088870f2c3f18b67184e33021a8c3d3067f3a841ba82db0bba4552176d11504aa086216dc92705d9077602d805d06b216d42ee837507a60cfc0ee915484330a3c89a41dd86b2016c1ab85bd0b6a3a8408080f905b615b436188c706a208640ee8249208e0f2c2a087e3118a2d9c7c78c2e86a300b42579047079626c219fc5b507a601741ab805b06b216f475085dd05b615b41ba86b70d8619dcb028cad05da13cc34a833f0ce234c42f685e90c2e53ea19fc56d118e016c33b86951de219c4a1a804d095a091caf88255236225643cf936b13250bb614190471abe0f2c3f182ed185e57844fd43338ada4b642f642ed937a2db44a095d916910b9e173836d06ce2eaa173cb3506c62d22172cc0b049e2aba15bc71900b908363d183ff07fa02a4015835081ff0bc426f8081199d01ce2da81fa80bb01742e4833300e601747338b790666136402d833309b603fc1028ea10cee0174af6800d280a0dd41e9812b8506455207fc0730666017473385c719d601cc199805d05ca198c2e3805b0cee57b4006866f08a24e2a03cd25729ca156a02ec2ed0666016c1ba8079001a186402e84e515b90176039833300ba44b40089081260602ac052807900b600341ba82ed07f60adc07f85c320be0f6449385fd2b6e1e8c10640ffa80a0dd43f7405d80b601e4006833300ba1394a02837505da1fba02ec079066619dc22285c30da604aca7b805d0fea17f202ec05b05da01e422285c30666136c095807301fe249c259833f005204bc358837505ce097491081fd0cc60f4c44e805d08850cfe19f92570a19110e25980250c2610dc221895b048e07540c386df0a1e148c46e896d12d645fc4b7405da6d606340c185510aae225402e42e780f211142e183330cee1b4c951812b888a0ccc2748333088a170c03c812b0fea0b9c33493b082570ccc22286d309b6170c03c805b06ea178c0959221124e2cec9d8412b8666111436980730cd2417c336866f09b600a409585c300f2016c17683d3089e249c2fe8a01031a060c2a8825d07a6016c1ba816f00ba0cfc831909b019e4562222c2ed00f20b7630c805b001a0dd456e407980b60dd4176833300e61abc16e8e291df20b9c0ef81f5040a080c07d844520be136c272812b07a6249c03c912d23960fec03f8083014a219c24182b725de164a03cc07305ba0ccc22284e51c5208141e984db03ea4884176857300f2133c02d837500e60b741738333088a139471482050d5e417c26d82ed03ea48842b980791df2249c101867701f604ac2b745e3856e32dcaac8b528adf13941e984db047a15bc2c989690f46176e8ca85da8b274dac0c685510aae45743d1890318f915be35786a71fb1111603982dd05ce38a477c805b05da11142c9912d10ce19aca21856e8b2703ec77c869b1c52016c1018677004a08542b7c4f3046e10c4493856f0bfe0dd4b348fa28adf1e649c5444580e60b7417380fb1c52080c0fa82ed0666111489691cb00fe01f443381990cd6197c43a84d907f5120e40a881b101e4a1440544458666136403982dd1c52080c17380fb004a1abc1028a8e870b14cc1f242dd866601cc2c984830b2601cc176866d10ce44b400b82c506660e140fe820505ba112422284e500f2178a222c07305da19b4433912d002e0e1416e8449088a0bb40398421085618d2222c2ed070a08142e643858b2601cc176866d10ce44b400b82c7058a1abc199805b0ade53242e1905f0da6139403c83d30c6a11242228927070a0dbc15b8cb716a50e1636984e507a6532400b8375232a150c2ed87a30ab629fc0cf8fa3242a47d4646860507091e7e89a90ed04c63eea2edc557216915be2c9897b00e60bb43368867225a005c16382c50666176c2fa856f07ca112429a96188adf0bb42e684350cda01cc1768867225a176c19982c70b26016c9c585f50256005c43383750a8a05bc49387990bfe179c667844518e2091c40c826b0add1e6649390a88bb70bb42e680730cda219c89682c500b6176c21a876504aa4f523b2c5d906a1176e039833305da0aec02d854502de4e2c2e68927086a4cdc1ba93a90f9a486c90a874525820be48728bd71e89164e03982ed0cda219c89680170cc619bc199845105ba4f7403983330cde198c26d82ed0cda219c89682c70d5e19dc26c85cd2a5a17cc1da86c50a9e) (ReplayFast.packedGroup 6 0x204c79d95d91349007e00f805b189d007e02d805d00e216d499b82050d421f348c885c50c5e159c2f981d704820cd408082b706b20bac3378663058a0b1c0f6820b23863b7cb0c85ff08f21d2409384d70a1a277c00f895483db159c2f981fa83bb470c66a8e948203016c02e80710b6a18bc2e2833500aa516407d93412a76159c2f98853005a3b7cb0c83b908f2143490a407180b6017419b820d05ba0034761940500e236046bd8d6f18ea2e8c6c38c1d0ac648a434192e51e7e1f943a693192cda129427f95b51a9901c6106805b05ba003402e83371d860dd4a02861900e204040fe90ef04ba100c167822f048a44647ac803503da01a2080c00d280a3b0c08081dd067e0b841a68ab51aee093c5cd8d770d0e434a1e0c2870c510e161e0894d070a296a1e0c36721a21f143f481a10dd64d3449743a7953625fc1c2c1a101590d366098a6d0c0a3cec251934c867f31b46328b5b14f62ef43028f3b250a0b043f287e90e9a1bac8f28346867325740d089d485d30e041c182a3126206844d442dd841a016c02e833705ba07f41748d1f1a5a50142fa83571a523cec3f287eb0e9a1d7c6268beb2a122dfa174c2dd0bea0d5c0fe820d00b64cdc17486a10f9e1f643a6875f189e2fb4a848b8085d3083402d82e90672181449387488673016c10682e914ba0bb6304874885d3016c1748c4b05da0cbe1b1836716850bb6308874885d330446138b9885bb017419b820d00b60b7469694051a3e34a4170cf3b0c0a1fa43758629189a0a8c54d42dd80ba0cdc106805b266e0b7435087cf0fb21e843a6875f05c20bb4aab82e885db229c5608c1f18ee22845d242e98e9a0ba48a78bed153a2e044508c4e85d3319c98e8ab085c331bc55b8d7d14ba4c7216ec927266e1a843e691910e920b7479d83bf229e1f643af87cf0e9a2fa46258b7d11422a6216ecd1d0d421f643af83e107020a8c52b8c2714d10b6e3a490430c0a285a16cc05d066e4e2a16bc3850d350ade99b86a10f9a46448218a1721c64344893427788f214349c541dd801a2b0c6108d8718f22e9c9fb8f8e8203003408081dd1ade2abc5ca8d7318ca426481c4219aa7e1d42106c5bf00e3017419b80710b99075e8e48d890bcd04be2fa9536825719945e0409588d21ff2038c05d048a01c2049d66b19c9007e1739295003e04bc1b68bfc80e30f4c02d805d066e01c40fe80931d420dd404a835905d62044120822f03ae003409541d783fa0174120822f06b20cd419b85f5050a54dc04c84f3108228b41fa947b0c25024e04a805b00ba01c4049800d066e090411783751d4204aea02812a8127552c2fa810305ae0cd419b8677048254dc12988f309e501c604a835900e2083402d809300ba0cd419b867704760bac3348c590cee0d64175866f0cd2198c4f5800d280a3a841ba87a30b3e1eb4a028ea106ea17f414186c50ab2075a106c09500ba016c049800d066e01c41ac8677045e08341ba940516763162106c2d705c2003433b83751d420bb4a028b3b11161e8c2d18a511711024e106856d012a0d64038805d066a0cdc02d823b045e0bac33180930432185c23485ae84330d6410c809f074e067210cc7d300b1024e279837506b22044750856d0126427c3d186170e4620646f3941f0699024e1ac82eb102215b42cf83f507ee28b402c8093058a22b412a92be841b083404a80fb0206017416b833706b201c419a867709e61abc44685db1b29083602e82d700b60cdc19a86771d4213cc1ba820d124e1e8a106c6af14a107766328b9506ce35ca097d2bd169d025602d805d066e3a841ba822f048201c419a85dd012a04ba0ebd0271ea604e4866412f87a604ae14191150512451a080c32f1add025627986951d4217741ba81010cde0b1c04a83d30f461534668409589e61774080800d0b3e0fdc1fa901110820034808866f06ea3a842ee8b3b09e61a5433b83d3025617d404a80ae825717741ba82db222a536410c4101801a15b41ba8b3b0d2a19dc5289197225501c602e8337066a13da02ec05d041a0b7202ec1dd0b8201741ac805b05ba0adc27485dd1d420dd41e9812b020208f416e807500e201741ab81dd056e13a416c833f0d361adc361867702a60ba4337866d058e536413b410180b601741ac82dd056e13a4515805d06b2016c1ba835703ba0b7415b84e90bba1b0c75082d907a60cfc19c87a30aae153424886370c860404171815b1cf204bca6980290a1e57e48f74101848e31c42f485eb0cda15cc0eb808305d2112c07c810107c90cfe16e84dd056d0ce68e4880100561a4216ec1dd0b920b740ee85c107a50b760ee85c903ba17042e382dc8257003409542dd80b601741ac833e85b316ec0ee420d89ce0ada0eec05d03ba08341ac84e521f1083616c82dd00b601741ac81dd0b8a0b6410681df0bba1cca106c2d9041a077421a805d056e07741ab83590d7a016c273960508a610c42ee863f0ab50b662df81dc841b01741ab86c305b103fe2ba80fe83bb077402e83591011077602d805d041a07741ac85dd040a22aa106c339041a0d462e183d2841b077402d805d06b208342ee83750c320f02106c1dd00ba0d5c361820d05b30ba433682c503f5083615b833909b6077402d805d06ea0d5c1ac86bd0d86177410682d92662053c023855b09d2041c03d80db2a02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1602d81df05b20b1434f92d10f9e1f643d0875f247a35e46ba8c0f15664bdc63442d983ea077c6a2810301f60b0c33b82d90cf223bc987821485b3351408180fb0586016c33b869f0f9e1f343d0878f0afa160491e855d0c9a0f244338f7d20920f9425a84490a460f1c1ef84bd1a6a30fcb2d8bf2858f0adc162c6490b550ade34f92d10f9e1e8491e8d1a84ef33ec8a78cf8847f1a7c3e787a125a215f491e890b13e1057e00f82c30202016c0af82138d2e20a2106c55f0b29082623c961883fb18149a6415f80b6057a0d1cd2b06c23ccc5f4417ba25231220bac361269a298c54a93c51539057e352812f8f9a46443ea86eb2256438c50b90430c0a4f149a68a62822b016c1bb8ee2822719aca214101863e007a038c9cd0a422f3200fc01f0b82016c080801f00e2017419b9405001a17c4357907f0bb904060af810100ba057c089833716fd044e00f805d00b60dd4038812f02f61ad419b815f0cee0d640b78175022a15140d182c10226067c16c81fd0a4614cc843811719e507f61988f7a82270b0434383830e963b9c3ad84fd0e8e58ec17c81130f29068e02e815f066e2faa0bdc95720fd04be02e815f025d05d602e8335066e25fc0afc01f00e21b5c02d800d0d5e59fc00f807100b600342f886af20fe045402e83350b76057c0ba894f173a27144d5921082eb05ec0ba81a32bbe26a451b9211229e1f3c5c587d88347577c5194175924a05d44cc417b92c2577c4ec415f803e01c402d800d0be21abc83f912700b6017419b8335003e01c408a800d0be21abc83f85bb184e057a0bad2110f9e362c960415f82be24f44dc81a1138d057e00685f10dae057c0ba92c10342274c90887cf0f9a1f643d091910ebe3c5c24989cb159a3a820bad5df13a1057e48e852112a5045608a805b00ba0cdc626411580b6313c02d801f00e2057c08a921482bf007c038805b001a1abc2f8907f05f6016c02e801f00e20cd400686af0be241fc5d689630fa256b41a4815d02be27847c9964f13c5057e02d805d003e01c400686af0be22eb483f87d106920dd433b817502f205ecaf682df1fce57fc355407180b6017419b8a0500b6249c00f80711f0e092402e833700b6057c0d18d61180a2e4462d8687230e1d3c3a987470fd6519c0eec2972071068e0af801f00e23e1c124805b0346077460395511725077602d801f00e23e1c124815f03461d2490187d90ebe0a341c041a398ba2ecc5a8867b165d057e02e83371a1a01c400f8f8704a609241ab805d00b60cd4155931702be39dc69e92c12aa2068c4b0415f9f4e1f8429189dd18a608249e083e480e3016c493805d066e343487c816f00ba016c19a8071266e1a8c3e787cd0fb21d343a2875f03fa077410682131ab2301c555815f1725084e02e833500b605bc99b86a30f9e1f343a281dd0fb21d7c1c0828d0e91083699b86a30fb21d7c1c187cf0e9a068c2a3893112c2253c0af899883bb1d340ee8c3518ba2ecc4b28b510a321f84ad682c106924c44105c0cf0f2907763a681dd1f4e314c28e84ad16923b845d541fda66e1a8c3ec875f128e31141c1838103fa0a7455341fd93fe4dca0eecbbf0d9a1474618415f9142453a097c33721d501c62dd801f80b60dd402e8337003e0034a0280711d861864120822f22960a2488c410180ba0cdc69640718b6a01c200fc071040a016c02e8337066a16d431785c504820dd400f81011af6267463a8ba31b0e501460e86830582057c0d08a3b06b2077455f820b025e470c1248edf27b217fc3a987eb25c907760ee82491e0e470c6e241dd853a24520afd40d27261d642ff874d202e5212080c01f00b601c42da93370d421f3c3ec874d0ebe040460f8c7702be2e92080c05b00ba01c42da93370d421f3c3a6801f06ea171431785670be6075c120953b066a040419787490bfe521476f8249076e07741ac91c3138e067c9a08fb483bb0cbc4e38339230e252caec89c282031a843e6874518d62d645dd8f8906da0b0417b8591051a452200fc05b06ea01c42e285b50c5e0174117824107920cdc19a801f280a04046578c211afe267c63c8ba705821a2c0fe8ac3025e09241a3874f0e9a1d1c3b9875905f20e0c09b8411090233a2080c05b00ba0cdc00f80710b8a16d43178245045e090419a8101280a0dd42b385f303ba0d64106820b238602641ea8edf2c320ee413b420d83fa2ad452d8213047d07f6151838122021d74375829726990776080940506ea159c2f981d703ba0d5c10591c31dbe586423c87f7135907760ee82a32312440479c9149081227dc14b83a683bb2ad44d3860507090406a028c2b18da181479d87e90dd6238461d401f80b601c42e285b50c5e159c2f9805d0482007c08081dd06b207f410591c301320f5476f9619077211e428691f483fb4cdc35087d90ebe2a74151955707010776080801f00b6017403885b5266e1a843ec875f0f9e1d34120833503ba04bc12493d283bb17741744101803e016c02e80710b6a4cdc35087d90ebe1f348c887d50dd61f3c3a682410b8a18bc19a810106b207740fe820b23863b7c2ff874913be238417341fd949e07f4043874883fb293c79d8a69230e295a0eec2a3269a36fc9cf8605167d04062b385f302020d5c0ee820a82034cdc35087d90ebe1f348c88101054617741c04101949e) (ReplayFast.packedGroup 6 0xd7c37b829b016a2ffc23e8f8d24550cc6110800d036e1b6c1aa87d50dd61f3c3d985b517ce38445ed83d118290cbe3a68a490e9a1cf48f980e9032e05745f4921d1d7a360c1278ac085d70bac58a4321a68207ea18fcae315b6434456843158bf615ac43880992ca10bee7bc88ac85d72c5c7088b1a85d332cc5e6907513f50b9666094f317990b1e0de8886844343e416382210bf619d41a982e382021d42163c5c1058d0b7622b848685b300648a942c7942e01cc8959127240e0dc47a042b784be2a1a039c5c10be6159c2e2952d268201ca13bd3071c1508862e085b51251085668e8cf107c63242109c253215907d62cf91ab1dbd068e04b8099168e0b7a0bdc14d0a1505d6218922a827719d47be856910bd045635287cd23221f5437587cf0f6605ec0ba81a282071b5ca7b41018db653da07dc255290903e635783da80bb21c445d405b8ada201a00fc51d1509006602d80191382007a00cc677020204ec1ac805d2ba2422c00c81150b8e17f407c86a929ed03e6080805d058604ec766835929da351400c80fb04ee136c8c9401981f2343409d867701f20454080805d05860d648458ecd29da07d410985c90276040402e8d4501f20d64a7681df022a422c33b95d103ea3acc08186191d864e2c2fe94f70ab2153c00c84b50a1a10dc89982c711fa3492109c4f327160adc6864205814a01ea08ac13b06b2040402d86770d5e0814109805d022a0b0c6a294ed020603ec0fa86b325f60bc2109c20502760d6408080f909b6017408a8d4529da1a6408180fb04424e2a102c13b06b2040407c805b0cee0174161908b1d9a3514a76810301f607d416e912d05e209dc9c583e5042a1124102842b0842084a13bc693044a5042102c3d324ae0f0a0a8d501268e043c287413b840a040402e82c300b60ba433b82050d62040402e813b0d260b0c0a882770b86016c16c821705c6050ca1442e3995a15dc33883770036570213bc05d0d260b0c02d8f4b044a09dc18b94e71cf252ca13bc377176d0816102813b09b643e2102c1510202017409d8205132e1a4c2e182c30cee581465684b70aee19c435b82fb2c1d0816080805d00b63d2c0ef82050276171c13b42838506324a0a8c1510b9604ea0a8c2e50202017417582e302760bec11286930586054217dc6930586305c9cc42eb8202017417282c300b60bac19084f30d260074a1442eb82020174a7686c305ca0b0cae8805b0276171c34982d905c203fc06a942885cb040402e8f4b00b603e416190eb0d2608949f242e1842e07ea163c2e51ad50ad6109802c847f3f3c8ec42198bd217ac2b9844a827743ac07cc0f92ba2007a07cc13b040a007c18f82b521161b0c07c858d0cbe0b0c714805b0ea252cc1bb8e79062903e609d8205003e0c7c7a5908b0d6e0b0c7148677047e03e42e280551c424d043308853043108fe09d8205003e0c7c7a582c3047d0ad609d801f040a0c7c7a5862f00aa171415a80f92682095471742b58586081418f8f4b0c5e08fe2e28e2928b1080e01a873082bf3fc47f7413b82be16ec09d413f86ee05b209dc677003e0b0c09f82b503be07d4101813b0d3208fc15b82c719f10ade7be90d71cd508fe8c9898f1a1e19ec11f413b856a080c0fa81df027e23bc15b8cf911de1a7c3e787cd0f66464415b8d111a32236c09d8d12856b007c0808f4b058638a409f805b0cee0ad434c82d9042e0b84a9e8975136a0d8c4da92071f0233ea170cf7d21ae57ca15ac15f0b9204fc00f8101058638a434e82e1056a13ca170c8ef0952481a15ac01f02023d2c07c82c31c5204fc02d814304ae10dca9f83772b81095e90390431e4244aa0a8c143062d04fe080801f027e0544161805b0d324f920a8c15f1f3e007c08a8150842712d412b4151803e3b340af810102a204fc2e485ff0c6e1a74276912b0cba1d24291835f1ef60524188413f844a04fa0a8c01f020204fc101815f0be208940a88ccf0bd2197c7bb4151827e07d412a413f803e0ad434c815129da0b0c0808e291e96057c02d9605195a095416c82e9042618dc30a8cad06ee461409f85c91cb232b47ea82e0842717c42f595f904250ba61bb8a7d23090b8646e85a8856b05447cf815e84271af4115864682a3007c08a81010cee016c0af801f05863d2c7148f2d01f2084c2f882b5005615d40a895f90c6e179a0a8c5f105c2179c0a886150a850b86a588150856b04040af801f05863d2c7148f2d01f217c412a82b5199d05460a890f8856b17fc31b90f902a2148c15a415182a23dea15ac65d2255084e08982f104261984a808449088e00b410b8377062204fc15a82468227044c6dd42df999e02041788eed00590b761bb8867025250da16cc2c30626016c1bb42c5a50a52940f84277aa7a25d44da83630e65084e45d821727c9057e00f82c30202016c109801f058604040af8e2903be09dc02d801f02be351416181011c5207d408182c505b20b7490192111acd0b763e787d50f9a1ecc375919105ba0b7c6318bb514ee317cac18c6085bf0b7c6b18c09254e359216fc2df120a35a409dc4b502750b7e9e28605269a299a16ecd671ae2303455895831ad90b660af801f0586040471481f51a8a040c07d8ecd00b60884330944307ca148c68c902b1a321a741df86c884430b0c02d8677042a0ddc98781290441)) (q (ReplayFast.packedGroup 6 0x41c404c802d024a0b341bb827d04560c6a09fc5fb0442506c8f084dd284e4654aeb8559027e42e2110c35b0bf64a049878e6b13fa13742ac822105d356c42b588710132512a110d61323860672109c12f04260cbc35785592171084e00c805d025e54b4110869d0b8225ec2b385f3108e509c10984d90641084ea9d8213079e0d5a110c151025e54b42e0805d00320d34215816f026217cc2b381b109ba42b4124834f04261a943e691910f9e1d3447783c903ae4784195822105d20d241ab80e901fa514442983b91dbe58642ff84790a1a2c0c8fa920d252a2f421abd1e106b6159c2f9819d032e02648e183d51dbe58641dc847927d90d261a48cc885d330c46118bab15ce30dc1f1920d1d7a103c47b90c284431a943e691910faa1dd43e7874d0e7a14641ab82e906ba088458993c516350d765e1840d17c90ba61748bdc86af30fc623840d18490d3e5f48fa309f21a943e7874d0e7a088458b434d8ace54b42f985c506410d2666393c5179d04be0a8812f11de170435087cd232244ac8718a1720864f1403842e999ea40bc585412f8b820d3487c805d108e596409785fb2a5a159c91d82490032054435287cf0fb21cf43a6875f21c6454ca9e912b05d214640768a0c825f05441a78349025d0d3e1978349069b43e49038a17208638243a84349a1f217dc33a801902a21d441ae8102866b05242ad432f8b8a0c9e2b3952d0be61704190412f91de04bc34f42eb86aa0c9c171c1af0751095e0578305091e48ac29a80f682a3171403940f7a32a40fc197407381ee0a9c2da81510b8201cc07b829b00ba0ac412b87fb015e0c1417185372456119c23488571f164652171c3251dba0d7c2e088ef0d3e1f5437582e305d50c160db835520790bae8fa8535245611f43168d2a85c70d843a442579a1634249a88d0e82a316d407b82a721f2017403980f7066a054434e82eb0c320b8c1c980bf0aa2155c27982ff11a60c1432284d108f610dc12b430584560c42171c6db0032017407b8305066a054408488cf0d3a0d2427982ff11d6234c121867500b22fbc263812510e256e46e44151a1f203dc115807300321d4407b833500ba090c171810d02862e840a842e380e603dc182833505d6017436d81bb06920e2c1af922f119e0a6c33a815b00b239e4185931f05c61ad42c18dc90ea212d404188550a22148c895834f20850b8e33a82e286930e8c361858d066308ac4c64305a1f20c1407b839706610c1602e869d060a03dc19a80190e7e0174198838b215639e407b83310716017419a80730ea20d241158bb68693144c979850e866319d42c482e285d70acc07bc5b501ed04ee261855a81ef01cc198835501ee17ec166827c81ef0bac03985c101ee1a943e787d50f661e943758d0b1a12322468383d1146903de34e82eb00ba01cc19883350b8213dc34c83550cea52740d781230c3249c41d486bb067e056c12380fd01ee0c2409d8e21232a1634993807d10e10cfe0a9899a866f4f2499a4335864a0172198d0f905d70174175832504650cbe0db8ed511e10bae02e869d05d61b0c18a83058ea213cc17fc6992cb2049445742eb8ea2017419282eb0d3a01cc2c6866d0cbe15a433594b302a239e418b8231065e22bc27942eb80ba006433a91e105d60d5411981b70dee0c549b082ff060a509c90b911d1c410c56193888085d71d4417580190e7e017434e8315009613cc197c1bb060d0c568f0934107aa214c1dc953e860f0c94123830702b50bae8f096590ea10b5e0dd95a080e70b5c17591932a7654b42e291e1268217cc2da85c10ace01cc63f809923860b7c10483e485d743e416bc5f30d5e19d484a86db2a5a017403982a7064a0d4c142964b075108863fc86551d7a00fc065877680bb01748d0805d04420b5c00683550db606dc2e08b7d170238445bd42d780ba468402e921b0d5e088433a952d2a76006434e80732172084c2e285b523c20b5ca138334859b096c2e282b7a6824cba02ec2eb2326171415b8221065e4a04006835b13fa553418a95b10cea17ec00c93412ca221fc166809900ba12d4286869d0b6a1a32197c331056e0bac197869d04420d6c2e086dd13f90cbe34e8221056e54b4a9d86af0bf6006433a82fb0b8a31fc2da934123c20cba15bc33100320bac03982210b6a0034358893f0d021a843e787d50e7a1ecc3758b0f222e342c6848d0710e63aac15b825f003d0ade4398eab07a20ada198c2eb23250c7e2b383212a590b5e16686af03620cc407e82d711f10bae33a82eb0bf60cdc18f800d28363f247ba4339854e49c218fc33705d617ec33a822106b61704357952d0ace48ec84a90b90492171418f8f3501d21564aeb91e123290cde17582210b820d6c2fd8675020200348568249063e54b44fe954d04261a0434f87cf0e7a006434e91f301d216d419ac55906631ac41ad95712bae06744568165065f026434d94cd00590c7e2fd86810d3e1f643af87cd23221f3c3a68019065e16d418f950915ea52bc576432f95e2554456f42eb844201cc00681b70db60d542e086810d3e1f3c3a6873d00320bac7d1832f23e60cc407491f528f2065a198c35523ea38445f3432f86aa2c545928e1116110bae00c85c10d021a7c0398221001a0d5436d81b70f9e0cbc17587fb0e9a1cf48f980e9285e065c0ae833128fa) (q (ReplayFast.packedGroup 6 0x614326c8b504f5177634c85dc89071b54241463f8bf60d4c153962b1e3a1b3c5aa8e9519ee096a31ac4710ab518ce33383952b810b7e16582de8b1b08f42c6456b89b613742b5462f89b61b6cb1f84dd0a3a03da166c2cd09e5160635785f321290b361668580849b093499546178ace337230ad203258e1852170c2e11741185630290290c520d7c14d949c8c27488c00e819683f3222c0fc88ba8bef1a0c3428cec8bd71aac7f88265200d178e2638dc8868b01f40088081004601fca708859041e3da47f78fd31fe20d141c98ff48ba350dc18885d10bd9160633985808b07269c077892e864317c415986db1f060e7c44383208b0316042c142cd8db606dc91b86af0599177616594408bb7006c8f481288ba308acae345738c3e40ec225802b0ae607ea2d5c5f1015e221c86a903a8b531aec36183a88a8f0b242a345a38ada0ac446a859b968e4dea2c9d3cf2669160e36d82332c7e0a9c07b45818d6208cc76e8355054e31642bec6db072654d446a456fa98a235a2b4c4db0d26171c2de80190af20b34821912b142e454c4d181e70e6607c41af8211066d0b3626d86db046658fc11580f70ad20b322b5d0eb27161476119851d11a9085e2e386af0cd60b842b441d38d5e0b2410b81d325ea279a2b4c6930ce6158e335866f1e5d128e90086db2c7e128c07b455d8796166c660908d1961153e0928cc08573176415c41e583ca32e22a3c1f3145d14d61618e2d1e9514767b08535095a48ac24784f28a17086c88f44b380a6083a251c3550d9e02bc26e81af1db61ac47b085350cb2198433584b324560d5c251846718b217bc6989526896326dc92a92852c01094e12984a885bf12c44d940618d5e01820b2c5f52bae2d1c0b282de89ff0f2c61744df858a341a267c0270592085ca0844bda5c601b225ac73d0e9a084a104c2090bcd12be6fc94c081cb006407244a9a7820d32251c3f91b4e11d49154385a036403c8049021203e4094312838489070a9c17142e581aa4d8216fd48305bd0b8e1aa833b05c5084e125937728f903960728d0f0426039490187cd0e8a1f3c3a68483234214741728bcd06da3202241d2030f9a1d143e7874d16ea2f841b68c8129e5084e0728b0e803f007c54840e5888a03940bac2a70d1d05060a0839b032d03960728445090605d2072c4450d3a128c291821305620c1407282cd01ed084e22286f71f32084a251c7fb24560dec76e86f706760ac427980f71106215a249cedd04821bda241c2b101ee0c143fd82cd091e24020bac4450dee0d7c10987e10a4605d2229d3a514c5084e1098b1a888b00642224451904a3c941638ef4889f1b9c1a444458692110e0ef900d22a510463e787d90e7a1d343af80ec881f092420643f58b7e016a1a4c019069201c48a990e32256480c3ec875f0f9e1d3439e89fb01da2f321a4c01922a60d2429083f4881b17fca8743f5a25627341f2c67b205e0d8c372434980e2438a16dc24927b101c603890f883cb0f2c64641019abe25a2038c05d208e01c40f29201293204020f2c1e500ba411a0f2c34903ca01c419294990db6040444d835f0b7e0b6c895434983ca01c4a4c805d0d3a04041928353054e1b3c1a483b1aa52091a1a4c2a7108601ec63f827b002a096a080c10122a5079602e904700e20d2408081e486930acc19285f9104a21341a986cf16aa209c12d888709223c920f2c0712932454a038c05d00e2480416c904702034e944d140cd904e27ba038c05d020201c4823801922a640340f281eb224e481c34082bd0ac21a845cf8751238e1f3c3ea84f90f661f1c37580cd07621b8c3be94bf0c0644aa038c05d208e040416c93a500320d2489386810d422e7c3e787d52aca1d3437583531182092403894f3225504060808a1686930d24900801902024cdc34f87cf0e7a0fd41f2805d208e285c044912b251611844b843f580ba411c0808019142e44ac8a99043224e4a2c0448b6908c227ea1f2d601126e47cc4a4434986920404273805d0d3a17321f0c2b12a8e02ba080c1010ea10f6e58891f316ed04062dd81008693006402e912b208e19ec197834887a300943eb43cfaa7622c21e3c68b20d50f1623983c4878749048f643bf8db641ea1d3c6af2cf10e5e00c8d9086970d2ca6c4385875e1742140c2af05010d767f0812c86af1fec3f9434d9eca0f920eac22503a90c9e0b7863282030c9c4268c710566505c4218247067617e41a98019020204241a689b7069f376c1448dd6869b0c9c4268249266e1a7c3e7874d224e53cc0384349aaca29545cf9152865f33648a943278b9201746808019208e454c82193a5118a0222190c5570c8d0ba63b587ce859b1fec7b080ae84fb1a045c042218c065132109d3a51539054630288e0825f20b499641258796325208ac59b1a0903de07b830480bb16d402e40fd90a6424a02ec5c50d3a01740a8812f0b8203f436e811506b627f48c940fd8d3a04bc2e086af02a2017436e90b9064d01762e2812f0d3a084c2e0805d024a03f47d18cfb23ea181409f40fd86b64a044fe954d044203f4279422186b617ec17440fd83620d6c4fe954d25024d0407e8853096a153c286413f8e920a2c948412582a21704109811481fb03f4800405d80ba1a642e08213025e054400c81150bf60d6c09f95b10cda15ac2b484dd2896) (ReplayFast.packedGroup 6 0x7ec15892010afa03dc3a8404f83761b6c192804f0d8616a4367833111a9013e0dd81fb0db60c9416b9671021a0c2c187830d0242048c0fb855b029611c42a18505048e02bc07c804f018907de086812303f60c3c16b84e70db606ec19296710d5e0c2c28e8fd902420c3417584e906be412c2339455048e56ec0fb967b0bfe44ac3a490ea821b0b5c27381bb064a1b6c175920100320c4c233888300ea125c0ad907d021e0434225850f0cd6125417043138ab611c40578075018a1f6c0ad42d785622354441844708e248ac3a8421f85de42748608c0120c907ee36d83251f06226c0fd821f0f5e06ec16b86c306262354190903b0663220c31a432190f611e42ad43138102020c19885ec843f0c9400c86af00b202040108083025217420fdcf83064a1a6426e83a706260efc0fd95c12aea11bc05741fb864a13741d383210d32136c0fd85f32b8e136411585a30b9907ee19286db113613741d3832106263b7434c81fb0742235423784730fe2087c1a485ee843f087c134898d19b917be192856a83f70c9436d8f83113613741d3831306421b0434c84db0c8a136423784730fe2131c0e995bb03f50efe19286db09ba0e9c1898f830d5e0e8c1cf86c30d82220c0578471077d0e9e00c8023064a1b6c44d953b0022083c01084db1dba21840828ff306925382189c699064a136c36d889b1f060c84189866f0cb619b416483a70be609542f784d9168e1732189c3250db6226c190869909b60c4c10d8d311b8a1bee26c85cc8dcf0d7c95446e58d6e3812371c24f17aa092a366c20100b9174e89e94811099141e3b5850688af18ac22b85d28d934ed41b68d5c8d6f077c02e46b3958a079c529420580220812076c75f0e861d4c07646ab8d42480c33e8ca68d4750e4572469b9416019a29ac535284d1a460ce819901ae530a346c0e5001919e600c8b0e8ccf073c00c820e85b7193c16d87c08ccb067ca06466186be571a319c5af271e1dea309c463235e352a2edc40922ad16be22a930a8ad3101424445638ec21dea2aac70f248e12eca168d3a8a3b581c7d08664896332840928c8288f73fb478f8135208910ee1ff83fd0152564a1f9cfd1201d0cbe4b7899907c6262a184d5cf020a20ec79842cd850a559212bc46d0c3d07562f9861680b301642e280590b8613ca02cc32500b2172c17486db03aa0424103851d2c7e03da0eac1d5086a01620eac32504ae0ba402c85cb065e0d7c2478309054e0acc1c9838b07e6147491586130a462fbc2df82cd11de1f8434f81d512610fce02c82e904ae0cbc1848393054e0c942e583f3046e01c21f9c9cf1bbe3ff410b83f312a225fa1f9cddf061e53641479008861301641748257065e123c1af83250a8a16fc119824703be17241848ef720423ff42e484030856406c01b8297204a40dca988455203d0cbe19286db0b963b7444d83f3139e3e144db832f2ac90fce64c8ffc84af0ba436d8059064a0fcc08482072c7e095a1f9c23107e6123c192821b0b9611ec1158545046617241af843b136e19a43a4443b9dee403c21d902088f74bc41af847b054e0acc1c98bef059911ee24785450466273c81085c9139e403c77b843b880608942158ff3203600d481b8455203e0a34a98902487e70fcc1928edd080308941a443f3864a3b742e589cf04560c9436d889b201e34c484b42cd859a1552174cfdf00b10b3649c892e842f19842b141f1887616ba0eac99505d224ea095c0270026083a02cc4f3064a1a4c36a85bd0b8e133c27782cd00b204ac12d81f106a60a9c91b86cf0aa2155c05781d5298e08f413d41d587a61a4c33985db06be171c30c810903aa091c0ef821708020c241c2cfb307090c262588f84842f186446e847b0df60fcc645843711f9075630c82ef06120754af7924f11ba004c01786fb02ce41b47a890250f7242920f8c0590d2616f419284cf04b6171c30c84ef059a04240f894c7048608c410b83c3a01e0a247fe4217aaca19a48a241f180b21a4c33985bd0256176c2e3832509de0b3408481f117de085c4bb41f18b8e19cc509412b864a04ac118859282570c943498059255213bc2e385bd059a19cc2c98325099e096430c810905de0844115839f2b8e155c2ed86330786553c7c292552aca26dcb00866903e228247a890a503d21ee202cc5c7064a13bc16681090d26133c2de924b04aa04ac02c94c7048608c42b485a919ba51b4a62885b042e3e1450f8a3113e640722b4c32524960f4c0848557042e3e14810901b203a10146454217864a15a202cc4ef064a492c2e382cd0d26133c12a80590b7a04ac10b866711aa0ac41e9880911ba19e443d846728da17ba33cc8dd02123774447866905264022334d255136e1814b004667864a1a4c26785c70b7a091c2d4820f19ba004c094946c842f0c941e985571d1901662de8667064a1a4c267924b04aa04ac18492f1044a08ac19285c7059a042402c821717de248a10bc1bd0aa202bc22387f680b30c942e382cd07a604242de86930ce648fc40488dd171a155c02c85a9042e039c07c4667864a171c16683d30b2608c495483250212171c2de822b1a620e7cae3812b0aa2155c66e821711ba50dc33394c50a1e553c4db8c870a563212333d143050e44c2332c4750ab5197e2b786128a730d6c95843d1895a0f4429c958b0a1e)))) (q (q (ReplayFast.packedGroup 6 0xafc42581df054e120c0f6963f05d20f44066404f803234340f981f90f9e1d3439e811521f20d5458782bf0caa077c19285d31a1a07cc0fc87cf0e7a0454587865503be0c94153805d131e092c07491930e26343c3e691910d6243e41aa8d0b03fe34242fa82fb18fe3de402c8099009e06bc0b241ff8cf647ec33086ec83e703940f940ff81fe007c0fc87cf0956343487c835b022a343c1b19647033e12d433c41258b7e04920fcc6a51a1907ce366898e81ff03fc00f417f8fca067c25a40ffa3260b5c07f40538d26343c38990f906b6583c161832300a6077c26f411582fe2f82029c69306b619ccb0792050586014c0fc40ff9a16045468485bd1a0e03fc8d08d0f03e61e941e341f38d0e1fa48fd836d06ce2eb208ac0ff0b8616f487c8115041a094c0ff81f30951094e2fa835b050a09fc04c8252841b1c4c00c829b041a12944c78d0b23422c3c6878d070d0e0af4302855f0ca10836286844712b50456291898f1a1646846878d07260a3fe43f287eb0f421d7c7758461196a30bc2a588e681ff0064349832d0b8603fc0ef85bd131e342c5878d0f1a0e0b1415d931481ff16f487c835b022a343c68585c3131e1c4c2a3832d1a0e18142af868305c20bac787820d07be084407f829b055218a445687bd0f761e848c88eeb1e7615741af8c89176e0c4427596150cbd03fe2a385f5065a1a4c1ad8285048e0264a638f7701fe0ad2175c6050bea0d6c3d2879d0fd21efc7fc86290a460a6c9e0834d01320a12170c42b07a5045668581150b86263a08acd0906ee343c30182e10b7a343c2bc832d0c32172c1e98c89093245a49f1848502290b8619685bd0b9632242bc83d31a1e341c30c93052c3610148b442df8ac23cfc32585d485af007c87c963d0d62464a15bc96913da03bc57c40e7923e232c32280e6843f1aec1ad80972a3655c2104d1fb0fd21bac1e08f3e83f719d42c041f78d0e1b220f6c325246d074e2c583d282bf0ebc22e92b72696022a09dc46b015d044e0a99426821b17e444840f980322be2051c67d26864842039c5eb02bd01c6153807106aa0cfa038c2b1035e074c09d811306760acc15880f9080601c411b88dd014604341e985c30b6a01cc76f8ec283a70acc158833b01f201c40e9847508f207b414c810c83db07b40e9847506760acc15880f900e2176c8ad41ed83a60cec23c8f51052e0a641158f2883a70ac419d8edd0a7d04368ba8f51081245ba07cc2b1056603e4038c3430ff601c207cc10d01f206bc19d82431e31043607c833b021a090c7a4811390de044a091c8310015043608680f9067604c40b782b105660df409181d304863d442c8822b1e4d074ea6b876d0e560692091c1af024604ee40b807d0015048e6e581af06aa0e8c84286bb0243231c5a3411388ea2352086c0f901460cec6cd40f9826205bc1be806d0df21cac0d2833b035e028c8628131067606bc03686f5250e05bc07c92b9021a044c23c88d500fa3e42089c1af0676432a086c1af06760a5c11590b081f30cec0d790c6818b183421f40a3810611c446a40718156127a027c0110692342c68386151a1d008e0118cf70ace17cc2e285b503ae3c7402885c10a8e170ca9d8011009e21fc01682090772468a027c02319ee17148f040238b8a008c2f982b6804717042da81ec80230064357804f0022016426d802305660ac446a80c50df6004400c86af009e016401182b111aa031419282a70c5e0acc2f9856b0c2e09a40384023864a08cc05180230ace17cc2e285b50c7e337496c831e8047028c00c804f064a1abc008805909b6008c1a986cf015e1bec062c69901f1008e00c86af009e004402c8699004602bc06280f98ada086c2cd40c5809e004400c86af00b2028c26d86fa8047028c00c804f064a08cc357801100b21a6426d86db0d9e06f436080f9027613640e980c502120f4c01140f981521a6426d8019091e02f41d886c10d861abc13780f91b2653ec1cb40f98026005c0b38f930ae657e419940a380220c9407c85c1014503e61a984510d9e3eda051c019009e0c9411986af0022016408485c90b760bfc91f82df0d32136c36d854506fa16ac3678497037a1b042ad813b2576074c05180c5847a39bc06240a380320424051806f06920f4c1418bef043d028e08482f107de008e1a48283139e406a008c04f03f61b6c00c8023002200843fd953b020a028c086820f01f2171c1a4883d113e21841a2410d86a61f2a07cc6db03f61feca9d80110032013c01081050146008c192820f069203e4808810d09ca53844158906821b020c040801100420414a9d80ab014a009410283d7093a21841c240f981560c9430f85bf040a306a051c07d00fe0c9400c82b3054e0e2c922885b106620e440f881d107e079c66c88c3107a16f441a404f83f60d7c36d8325003213a490081bb009e008c00887fb2a76083c05182b3071603e480883491236538448b89071186243a07cd53b01560294041807d004a004430f85bf07ae12741a489031199028ea9d80230022083c3fd80ab010602042d4903b1be6044c1a4889f29c220f447d8e3710d5013e0dd92010db60c9402780f905d616a481d810d0ab6205c03a80c501461f6c183410da07611b40578075092e17641998c1a81f3013c274832501f221ec1a1848f1dbe128c3fb875081f3) (q (ReplayFast.packedGroup 6 0x10f20e7c10f221e11640fc825d04ca098486c90fb1d66173c21f833f0ef9031688881db2216080c7cd81cf216202e406283332219031605c8f2700620314087910f03f240dc19cc0bf21fe043c88783450619073e062810f221e07e416b8f27017643fc14390fb06721e143c1876f19964a1c0e7910d07661164a4892b7087a12ec84884f92446413a0e7c10f221e0d1478190d9039e3fda1a2c4631d220edc884433983f2043c88780a91c9e121c24684590c460ce488642d7821e443c0fc82b50f0a119424342b580c6067c0fc810f221e02947278e510ede4a7ca6a81312c2204e408a8ffd01aa007425c8699098e563c1f391090756015445b8534818b043c88781f922260a3487f80bf017642c479382d7221a0ecc22c84870f0a1e0c15a8ccb01890b5e889828d21fe02ec79380bf216207e4087910f068a4b143c28781253e0ad43c994d50c2214c40989611027212e416b4345851a43fc05f90b101763c9c087910f03f202a430386090c26442415a87970a5e13e47fd42b583f21dbc94f83eb2b12535425c904f026204e416b420383b6442c05a90ff056a0c1c88680b11e4e043c88781f9068a080c8844345806e4eba101c0b521fe0c34028910d01623c9c087910f068a080c1c2c2710b16199a101cf27040643621a2c10f221e07e437986fd248e1e2497e848d0b1e188c2ec43399f4a3a4447f859d14050ad605a90ff01520a34143911321f61794226802b1fed076e88882b5221a0ef419c8f9b016a076a19cd111056a44341de83391e4e02ec0edd0ff051a0a1c0ed9112867307e41a290ff017e42c419c8ffd027205f41a6cdb929a90d160fc83450f0a0cfe94f94c086730ad4886810f221e07e405483390de61bf43c98789090e118c8d5833f22110d1e0b990908673018c0fc834729a90ad6087910f03f20ce43c28783253e332c94382b521fe02d405f80bb1f3642c47938459117e53547fe834782625844268801c856b07e4087910f1c9e39441468287222643ec1a38f9b08b23c0c86c81cf070a442402b94c11e4e02e41a682b521610e163bd8dab09f2140c0b7923f21210d3605480a5076a106401683fb23aa169c9e6434781623c9c889810f221e55ccad39108867307e4087910f090e116422a8f9b221202d487f828d06710d160fc810f221e1234b0686232226167c2ec433f89f214b425c8e9c867355cc88943339e4e00c4087910f03f25462191cffd04ee44320fcc3230806043c88780a9066655cc2cf910903f2472405d80b1221a242487f8f9b05d61bfc3b095850b9e1882199c323021e443c0548e4f1ca2444c19c9111067e442470c83b51d3a294425c84d1209e0ccc18390ff016a02fc7cd90b12c2215241a38ffd00aa0d141a1434782fa383ca2e4345814a20ec1bd43438532441a19fc3392222043c887840b1e4e02ec05880b921fe3e6c858862508c60bac2a48b868673043c88783231c4644242058f27066702ec0ff43238806043c8878a1d221602ec20290ff22120c3e0b38307851a444a0b3c0bb21fe043c88780b11f360c1c37f87070f121d84187816722220c8c88683b3266610fc27c85cf24ca42142a283318c46122a191c0bb21fe393c728831306190c7e0a5904e82cf02ec87f80b11f36043c88780b921620c1c18787070f121524245862302cd0c4e2f296552a0a1664805430f821e443c22c820d22190c3614390fa860f012c17582ff88b20bee8de910c85d73c0c11e90d882cf059c88680bb21fe08361db828703b73a4487d416781623e6c05d90ff021e443c0548459076608f486c8f030dfe1d8421f85cf0c39043e05b80bd1f363c9c0ed8e0b03b6083488980bd018242c405b8f9b018643fc05486f30dea1d84943810f08060bec7fe81671b42442431b859f0de2472430d83ab221a173c22e843e82cf100c43c81d321b20c040b7817323c2059c848427782de05cc84880d70711043e13b810f221909de05b8f9b018242c4106911303b60bec7fe82eb08365632087c0c1216202dc7cd81db05f63ff437c872b04ee06940b78173021e424213bc0c321fe076c05e8f27016e3e6c14e845f04ed0bee37c872b0dea4a1c0be8db3117d0bae88581db041a444c06190ff0de6491c14390fb05d612e4ac091110aaa413c178c14300390bae1f3949107563a4488641db817a3c9c05b8f9b0062030485880c321fe02947278e510262584409c81151ffa007406a84b909a2442c17580690de6491c14582871bda0f9c88390fb22120eac2f181db00aa00b2175c0bd1e4e03048589611026204e47fe801d09a2035443c8019284d0ba609896110272133416bc01d1ff90ad645f8ffc841b030c0ffc28d21fd07e6793910f143a102c70c9108822b42c47939611027225647fe40cd8d160d9c30292dc803f007c066869d00322c3c0fc8115274a1f3c4c7873d03e730cc02e41af849e0592066c679019a170c68640cd819a263a0b2c603068e17543a986490fd647ea07fd041105e1cda066cd0d003e079c06687410f3648f42de8d06819b0454402801e80a706bc03d404f8b7a171c95486190671007e07f801f1a1e43e48c986b1009e58f4685924b1a12180c02991a10d0e0d5436a931b131e4aa41af820880a7464c35890f906aa013c36a931b131e58f4685924b250234243398693065204543898053161e) (ReplayFast.packedGroup 6 0x1d403bc0df24be0c2c25c81270a5a04c43c6872d034d006e087910f0016444405990b10a9202c4b0881a70e524a7c13b400b800207e4087910f02ce076c858800b2212006c79382e9256a00dc37986f50df208b4943872b01c6424403b8dab2542069c7cd8545016a4c9487f84f906fe058c88380cf05d501de0b3938d00ee3e6c0ed90b101c642440b88ffd009a000406c800b2212006c174831303f2043c79392b50de61d84083910f014a13e43bd910d077a2104aaf40e3801644240fc810f00360ba479392b50de61d840838001221e038c0b58389036501de005910903f2043c0ed801b05d23c9c95a86f30ec2041c8588001221e05cc1019091221a038c0b584f90ef5006e08381db216200040588f9b0646002c884810f221e02c47cd81070002059c6d586ff045a006c92f8e75271a413c07590908037043c88780b11f36002c8848dab0e0a1cac05d90ff020e00040b381db216219b433181f91c9e3944883839f07160dfc03b89e1034a006c19b904f022e26ea083c00b2212076c0fc810f221e05bc0838123212205bc00591090002059c0ed90b103f2043c8878f2705d24ad401b8e150de61be49508f9b045a1cac05a81a721fe15141bf9325220e13e492f8163019e413a091c16f0016442400086630cde043c8878e4f02463c9c1748e151f3602d404b90ff06960c32091c16f001644240ed81f9021e443c083c0bb016243fc7cd84631b561c1c3c487392226048c03ac28b220d002e0ed81811e4e02ec05890ff00ea0a2c883828d0016444a03ac1db2162060479380b11f360ce421680bb02ce00040fc838b24be413c083807512410e2e87f90b1220e0e7c97f4339800205bc191c1731cea4242187c3b722190bae92f904e840705f410141818002018c0ed90b11c46442c0c080b521fe0a1c87d81d902ce19bc14691132caa365c0718fc51ee10ba60ed8167000219b43318e4f1ca204c400d961083b7059c0ed910905d204c42a8842b09dd0ba60ed9109014a02a441190ff10423e6c05c8f27000207e4087910f05d2116488683b72af242441758e3f02ee3ff406c8055005a076418642eb85d60002174c1f929aa1bd4943800126123c0c12e82e883b702a44108f9b01723c9c052882321fe00040ed82eb84ba0994174c26121b243ec0e8825483b7043c887846303b506ce27c81b2856b0004331866f1c9e097413082b483671dec886416785d2059c264910a82cf06cc88480b11f3600f4087910f08c612e4ac7876919964a1c0b342e9897206cc884810f221e3c9c264910b006e15c215ac34b21f509de79381f900d906ce25c8001021e443c15a84c9099a442c827810705d23c9c13b905b2162474408d90911cea06cc1bb42e9a21602ec216830f21fd041e000810701720bac85841078262000479382e9026a3ff406c8055020e042c0d982c306e50ad688380a501520ad4858882305fd0ad688382b51e4e02ec17fc28b21fd0bae0998ffd0227006406c8112856b043c887827789920e2c885420d821e1194887420384ee3ff20b3c0b11f3602e485888bf1ffa022c191816f02e613e4062d5f1212100060628203221608347cd82b502ce4424087910f08c602ec87f81f90002444c39c8783250e0baa000c10f221e118c0fc800124ca4e342a284b9090e46b4ac74001821e443c23181f909f20bfc8488509221a370c25c800085ff043c8878463017242c405d90ff255a0a2c06380cb220e3ff409180472a89059e15a820d1f36043c887804b085a0bfc15a842d017643fc1068f9b021e443c101910b03f20ce486c8f030e0e1e2439c816722250ce615a820d1f36080c88580c51c9e394419c8001817242c4087910f03f24d749c6854509f2121c3c1871d19964a1c1919333117e00048868ffd0a1209dc0b19090867310b402584cb09861f0c2c38670856b08347cd8f27056a043c88781f9067253021cbc4b92b1d0ce601886f50dfa4a1c3c4808b0a3e121a15ac0c5041a3e6c087910f08b24434231910925e6504c05280a90406442c0c090b1104643fc9768e4f1ca2132c33885e1060d06067cd8f27021e443c0fc819f056a0ba439487850302442419c8487122211648488e2b22190ce6087854b221d0c8e45f808b26660c8a0c0c1811c29083606281f9016202cc79382e900da043c88780c50406442c05880b305d20c4c88481f90de61bf43c48339041a12321c5c4b9099a224c827420d8a8a491c05a90ff060e07e4106910d26ba12e4a484339a48e031410180b101660ba41899109016a43fc793810f221e442c3118625222610ac6e5858f25fa470c8864313816a43fc0588f27021e443c88581f9006e39fc033858f0dfa1e2418986230c4a0cce6e591128627043c88780b521fe07e47278e512ab64434146828722260c4c87d42e9a1620ba47934203818a02a47278e510992108450a9256818b02a47278e51018a073c8858421040656941ff88a92399080e21084c4839f02a4087910f2222152485888211f3602fc87f81cf221a080c19c83068407073c88680a9021e443c2a490b110423e6c05f90ff04060974132826121b243ecb248306840702a4087910f0a9242c44108f9b01723c9c0edc1f9095e4c020e7c10f221e152485880bf21fe02a44108f9b01723c9c0fc83b308b2073c7bf87030dfe1dbc3b094910a4a))) (q (ReplayFast.packedGroup 6 0x4c4096835d00b10126abf84cd01c215bc29e40279c9e394401383951c3a0bfc883402780a200047269251004d00a618690fe8007001401d90b1032200047278e510ab21b14001910900a2494492d8027a1fe09cc1864003800a00ec8588185212206347fe801b1e4e1514019800708fa2874065910b075a01a481b927d0dfa115400187891042443424684730c0e444a00dc0050262002e21a9034800f00140988007084640d2003c005007642c4003809d1ff9001e7938007221204c409a904f09a21084a6290911c9e04b47288217081634bc6ec8c85221a11d488885150a0632742948632800f001401d90b10262393c728809d1ffa04d482784d1017610540968217239a4eb2002c0492212015c00d8027209e3e6c01d90b1026200047278e5103163c9c09a8ffd25aa441c00381bf2c2a017c0b7818f0aa2156484886c52222033c0024007800204c401d90b10092442402b801b004e413c0c58f27026a3ff496a80071dba01d2003c057007642c41ce801b209e393c000813100924424013818b1e4e04d47fe92d5220e3e6c72881c102de060c8cf9091019e001c8888005800a0a4488690fb0bbe09b4917400780020a4487d80070015009e188803b248a42c200dc049221204c47278e510036009c27981290052004c09686a727f616141ec4027809210ac884401b89a23e6c098808d12b23ff401c941f212205dc02b8127002612e423e80012216006c8869321080601ec50e401b807642c40988127004e4b548838291003643ea046cf9b0092442402b808d01b205bc7fe8039097211f409880011c9e39440c584d1098e10ac8858a1d2642443407581072cc2441a083cdc90b0a0f4a075c699007642c47278e5125ea491400d910681b3177401d90b1026200047278e51037e0e4c883831905920a4487d825b04aa17d4a4b40c59e4e00c402a84b908fa39441dc83bb076e0ed4a05910d2216287478891da811b01248848131003201de06a942680af0124884803b2162326c0249109048e162c02b8f2700ee3e6c01d90b102620004215808d08b20c3c1eb408d806201a437a9287011640dc0b78545038101de23e81310002062c50e8933048d012609880010092100c202840b22163c9c03d8243002e43fc378830680933e6c0248f2708c600f4ad390370dea4a1c28f8daa80933e6c03b80170092023486c40b5ab36413a046c463026210d412190ff1e061c0c383876f0f121ce488986f12216563c24384b90a8a13ba03bc131011900ee03b904f026204cc7fe803b1e4e011c046c0011c6501de01d8f27026201dc046910f016300040c59109298a12e47748435047a090c885903521b243fc7cd82651cbd023603b807f00763c9c000824321fe3774183407780763c9c098800100ee0234052c0131c65023e000808d002601ec219910f0806062c88490911ffa05c40cf91110a92038c7cd96731085023621a92bb22223ff4000818b2212010484881711c9e394481a8f9b02be443412190ff0516441c09381290bc60f14183407780763c9c09880d50032530a01dc19f0262018c09c96111ffa0354ad1803a80eb0064084403b80c6067c88581391ffa584406a8131025212e400c9427221221e401b8e871bd9006e7fb800b8532444a000c0a50002198c03b90b100763e6c0588f27003605bc0058131027204547fe82c3009a0c22005c03b1f3602c479380b521fe002c88880772162043c887854903f201b437c86fd0e561e240d582a12589006e01d8f9b016a43fc0588f2703f201d4394929f050e43ec00d92b529be019c88490d9005e0e1200dc00100763e6c0588f27016a43fc03b90b1050e43ec0ec801b01be04c409c81151ffa0b0c0268255012e041203ac03b1f36006c05a90ff0162002c88880772162043c8878549000206a40d3837f0262441c18581148077002c88880772162043c887854903f2083424387830f0e4a1c39580750352022c01d803121b23c9c11a90ff053a023a03ac08d1ffa01dc858807502de05cc062408d821e443c005911100ee42c42a481f9007205f40719109011a4de4045408d80ea043c88780a908b23fec8864077800201dc0e880a910423e6c05c8f27017e43fc087910f03f2530437a828d050e4a1c88990fb2caa09542f2825d1efe443203bc0a910423e6c05c8f27006202fc87f810f221e07e486c94c104ca1bd41468287250e444c87d8f7f011a0d1488640758016000433784f90a1e01d40b78e75000101d6005800103f203647cd8077216202e47938075039e442c05d904f020e53740759090820f0cfc38f40eb817e43fc05c8f27000207e473a82b5030638fc09a8ffc8177037c268959a80eb043c88781f90016444406c8f9b00ee42c405c8f27017e43fc05d80e32212000429684b901d6413c92f807481770cfc3cb407781b23e6c087910f0016444400081f9033e152405d910700ee413c071910901d614b43cb878d24ba1cb4a2e81a71ffa044cb0840eb8016444405484b909763a7488540e388c64de46d540bb80164444087910f0a92067c06c8f9b0002038c0d381a902620dfc87f80bb1e4e584406f812909a20b5c88540e380164444087910f0a9207e4392872d0f261e2429792c5090e1b1c31184592226512488685e52cc10366087910f0016444400080b5016643fc85885490036) (q (ReplayFast.packedGroup 6 0x384a0c9d5e501e905ce00d80091ffa064c848817701ea05cc003c157000d064e43681928353090c87f41938332413c29d911100363ff406480092212000c000910f0326442c0d2c46f1195064e20281619a7612ec38b92831bd9002600d8ffd0006064c7cd800902c2442c08a80f502fa05dc858909119363c9c50e869b0de6066482785550a7644420ccc0dd2b35064e21591c2831305bc74a41818ec6019a09ec6430c6e00f2083c58b084e0f4a07ad10f00363ff401c8003027a3c9c07a910d25564ae207ac13d1e4e03d4887801b1ffa00e4001800902c22874083413d81ea443c00d8ffd0006012c2168c9b21620bec22c854b09e903d6887801b1ffa00e400191091c2a36ac79387030ede1c2c07a801b1ffa0324065904f2122052c77494c5072e442a083c4651c2503ee2db84ec80bf006c7fe800309721344a0c904e801310ac1db84b900363ff4001800903021344827941923a21be4a6a805f1e4d00260048115221d002600481931e4d00260c4910b00363ff401c83b70972000c82d80670e421bcc92383e70012066482784cd222204f48588107212205dc7f18e3f09f2097483b934107a657a407d413d80363ff40be85490279041e25c83b722160624001801b1ffa00e403386f3248e0f9c0048199209e131c04180010292507c0838473015d041e88983431c9e394408341998006416c8e8811b1a764244abc911083270edc02f4189876e11f4201805f1439060620195070806060423781838002232a0c0d5691a5d05ce00d8ffd212205dc793800322123854887816788ce10c4b0b41638972413c209910b291651c20afc01b1ffa5174388928708be22fa0a9c0030a8a069a091c01b00ca3ff208ac0011105038e25c84bb00ea531482740d9800211b441340cfa09e032469d40c58a06058a03ac4bb063d017e02583d4809301241da805f009610641ea405fa21e01241da84151a5e443402b8f2700363ff401985450006017c24587dd0f09017e0248933221e0ed420a8d2f221a015c9449113275a00041e983cf00ba16cc049405788b20f540288f9a809344242a2910f0092015c793842302ae13cc2de843a80af000c014910d00ab10846974049a21e42c400d8ffd221201042a2800300923c9c2118d2f221a115427a8f9b206a052c8278ef302de210a024c54500363ff4001800128b600a437c910d0e5634bc0d384e509ce05bc0be897f1f3643d41a44029a8b64b8c2d7401b80aa015c00d8da12211006e00f801b00523c9c02f8f9b0062000c024910f0aae1534858911100ea44341d7845d018a424406c80cf0ef9036606b910d003610f427c816a819f4a7c70540c582e6057a03ac01f00aa015c00d8d2f09ba01d2024c01b00520124793405f8002006c44b4055803600a4793805700aa443c50e80492212006c00f85450006000474a94511f360edca6a910d0dfa1164ac8405580ae442c00f801b0aae1534858911100be442402a8e991f3603140a184dd09d2413c25d945123c24d0401280fd03a60d240b583471441031600d945880bf007c2a69111003600a4793910b0006101c01b80670de6491c2aa8ded209e12e41784057803e006c27380748093006c00f854500060364a2d92e3261500a60a980748037007c2a28003000205bc00d8f9b031a42c401491090092443c0d38729253e516c7938435019d0126014910900363e6c0c690b10326007c0b78545000600047278e5126623c9c01b81a70e524a7c033840310f2190496d402980363e6c0c690b102de007c000805700be151400181a70e524a7c02493b32aee09c4014405780363e6c0c690b102de007c2a28003034e1ca494f805701c63c9c50e806c80af000402b805f80be3c9a02bc01b1f360634858801f0a8a000c0b781a70e5624cc02b401b803e05bc2a2801b2212045479380c52162048c09e84031b42287209ec0030699048e09190910312006c884801f1c9e39442128d950b120f4a091c0c521620454793801b2212021400f85450006057448881990e521af41ac929f24ba53542018123003e000c2a6961328a244440a183b5209e351c88541238ab6388c50e40c5822a006c884805502de007c0c181b72122048c8278aef027a155c88780c524a5048e2ab811f0245058620b8d2e8247443c79380030dfe1bcc95c94d5221a100c50e83b724a634ba08fc0030e1e08b46f4816106d60bbc1b99106822b006c88480e38002017a01ec1ff2225006e0b7801f0a8a000400d9331019e443c20180e2803700f41e4816f0a8a000c7938e15221e155c85881a70e4e1ca494f94d510f23bfc00d90fe8227000c25e410f80020a3440b911281d73c9c00187de81b3000423188971f35033e0a994568177000422e88832219023615e90df23e5017e0a9818a80af1be40018049a596436201dc0030a7a260c888401b84ba098413290fb25b24362002c01900b204b2001c03b2162000c887813108620012003c433000b155c26a84988007000c002803b216257fc7288e4f000204c401d90b1000a000c08f827304f200a2001c0072216001423e803b216204c40008e5102de06340c28ffd2122032c00d8f27143a04d48278003038e009c88483ad0092444402b910700be0f9c25c812d0b2613c202fc7690e3a0a640b191130a062084239910c80af00cc0c8877100fa) (ReplayFast.packedGroup 6 0x154012910f032615247cd804522123a540b781a70e52497401e910b0082033a01ec025221e01148848063007a00248868065876a015a031c045221200f4031904f00ca010403f9113051a01d487f4041807a00940c98f9b2216010450e814b20690106004910d07664a7c3b7801b1ffa000c1f38041011f4ffc793407f876a13449444065804a064c7cd80452212014403e8055221e1524291800900363ff400180010e521e140d381ab091605bc0b882a10136424487f826b04ea037480a80fd20b21432031c02500aa443c2a4801b1ffa000c03190ff00ea444c032925d0e5211fa032c01b1ffa03240229109007a0154001806480eb00940c98f9b008a442402881ce80c7006c7fe80c9008a442401e8055004a443c2a48003051a444c031848b0f0a4974032d45d1a7612e47e1910a80c7006c7fe80c9008a442402a8025221e152400182a1035655cc394910b24ba34ea022c03d004a064c7cd8055221e1524004910d000611540148f27206a0114202910b048608f487f828d2226569402f84e30e2e1e241989230808b121c3c3872b034900f602a8025221e1524004910d00060114885803d221200a42118f26808b100c022803d22110116004910d07660154012910f0a92000c22a8029090e3c9c3c280410ede0f9a01ec403004a064c7cd8055221e15240018001085a03ac3948189034d009601e8f27008a10cc00084b9004a010602a85230036038c25d8075011d00f62188063007a0004020887908d204f44284041807a011425c910900aa00040208025a21611a46d38025015d0106001801b1ffa010403386f31cfe15542c7904f00ca43fc03f863b04ad01fe8898607027a3242022c01b1ffa00f48848041001244340018045209e01fc79380d9021e442c43c8180821f000423484d11b4e009432240d980363ff401e91090082000c20180670de6491c6f6841b221501fe022904f035201960008287051a43ec88980811bb90116004910d007a44241d7801b1ffa010400180c928ba36740328f2702be3e6c022807f21fd0116022823521b207340d9407f850e0a3487d80d9222501968e886f9024500f6032904f00363ff402a807f28ba4974394810f0006069c2a2811308060024886800102be3e6c9d9849909360aac236803c80ff12e425d811480cb044cabd8f2702c6424403f801b1ffa100c087800100ca1be439580af02a611b48898499051a190c87f41639e4e006c7fe8009221a413402a41158826442a089c10f022a424403f811302c655ec79341638012443402a801b1ffa000c000803300ce1bcc37c92470ec21cac0d380af08da11a4889910b07665244a6b85250c1a1102089c05500363ff4001904f02c63c9c01980670de61c3c2aa811282c71094000804b02c6321438682ad0b82126208ac0550012443400d8ffd0006032c2819495291e3c9c38f842924ba052c8278d3b0227517488584b90825043e00d8ffd02de05f474c8f9a80ab444402a810f0226064c0b38a1c8227060c888410fa222044c0009489222204540c98f9b00a201f4000810f015e43fc23c9113039f0a4c0d9d2e721f5059e7cd816708f2444c14681a882cf01f40b3419380363ff40be80f4830700040899488822b000408a846b022606cc24d41158012443402a910b0766044c08a91090366060c3c1819307d2443caad86230b1e181c19941b3a2120024886801b1ffa000c2a2854d221e115401484871e4e1e0c3c392870e5622fc7cd81a5908605bc0d34193822a044c004910d0ed21dbc3c281830a8a15348878455090d060e004910d000205cc9f4910e82e7332c3bd84f90a79045602a910b0012443400d81731ff9044e02a910b0012443400d8ffd080610ac08a811302e712e426694910306413a08ac42b2212002488680030a8a15348878029086a3c9a089c43122120024886805522160ecc001910f08aa10d4793945b1cfe1bcc37e87610f121dec21f8569010b13e4300935722250156210800100aa132402492590b7a1324276405588ea153420d84a10b764962004c0091f360154858801b1ffa05f408a80f48013015485880092212006c7fe800300020454887817308de11c4239910b2222021488984050a92069c0b781711086493c8488f270026516c73f811302d61bcc96284f90f2618142974183a3a651720b9c08302cf000405740858012442400187290e4a4a7c0c1945b1e4e021488584231a5d02163928183010a000c00491090e524a7ca2d8f270ede444402a90b10036563c07180750aaa023e047904e810b00248848403080a34bc885405582ce443c0c9808500aa442a042c193010a3e6c0b9904f2b36004c0418001015e11cc8898293051a43ec97390fe82e7064c05a8003001244240b98f2728b61bcc38780011a76228c88840b580363ff406380c90169064e00491090006060c379945b1e4e05ce0ab8172830712e40049109248e1c3cac7805f221505ce042800b1f3502ee2669110810b00248848173097202140ab80bb2216060c88780f508c6563c202816f0ede1e147b594fc8307055c23385570866135480940bb88de006c7fe819302ee060c848408582e6021400d8ffd000202ec0bb9091034a3c9c25c80092212006c001910b10f21a6c37992471bd902ee793801b1ffa00248848041000603d40c988790176))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec2e08083002a004c00b804b008e01bc2bb80eb01e618dc239806f040a039c358885700b1039e81a804b1206039c07ad43b09ed03ce15980f3227a0e7cae3913709221dfa079d035040a0acc36c927100b203cc76d85a92b8656f486a8349261a26b2079c205056649c402c8001071a03cc18584d305123a02079c699206a08145d080f301ea47244818e7d0336039a07ad57509ed03ce8d2813b09ad03ae2e485bb010601bc10280ae81cf0d2428d4083840a0dbc03d80a90172188443440818102020c055954881c708fc23d40df89b2007a06ecddf1bc21b1206cc12f223500f64a1803d137d033e2b6859f2356179a064d41f12b2049c81f819480570ff4015821c80b71a5c02d40bb80322c5a05acfdd162902c600c8b1280c30d6c03040a580320d0204dc04f0f69024e7c28403079604044fd80ef1605013e357804e812317d40d1408f82f613da043c36305b501fe6458b610b86324c047807f00460174100808680ff1704366807e811f324c02e81df01173f5c5e140878b6a170464886ab0f9e1cf40f98bcb17522984151959f0b6a2f1a042c6b71fad01fe6488bcb150632ac2da824f1d56329a03ec68b0c0a0d9c9cb40778d421f3c3ea87350dd601d68c18087269901ae356902080cf46441b88f3a80cb273c2228f8480c7077c1a4405fa90612a202bc4db003d01560078b1480a70adcb0083e312e5014602e938a8093050c03b40458ada1fb2020c603041100f60778ac6807712ec4964039a06a1a42014c0111629009e02680d7030e0412012c24f05bd0086272801e803712d43e7400b8cfa1d542ca40098056005c1074007a8d63d42001c417275900060008421000d00060058f27000e0094858800100424424001840b221e11a42ab813d0941000e004801b1ffa002c7938033000e000c035805e801300248878007004e0ffc01290b10002155c07d84a08013002488680212212002c79380030816516c01486f30dea15143b081730ef6149c8884027804244240058f27000e0024886800308d211d488791110816516c0148c850de614942b1402180363ff40058f270066001c00180210f92017a010c021000e1ec49d640218a8a00848878007004e188c01d80390916561c02f403b8042443c004910d00ca001a013c0270042001cab9911300920ed426d83f712660f4c31e805d1d8500e60248006804f008488780072ae6444c1da8009221a0fe470c8e6b09b6015c49983d300ba07d42d8809319cd0086003800108d204f424e400b8016001c01290b10012000c2118157193640d448189708017001c01290b1083e155c0ab84d51a85001e7288e4f004a42c40058007029200042ab91370aae19046f2400b8042442c004910d00363ff4001803b29224a0c37e808f004e05bc07a8f9b004a42c401d80390362002a01dc027004a42c40b780f51f3606440c28403143a49dc937403980124434010910b29224a0c37e8027004a42c40b780f51f3601f4887800700363ff400180011ca24ffc7938145290e001401c84550316442201cc0252162001c004910d0042442ca48802702de03d47cd876919960614848943f0175009e0108007221600948588009221a006c7fe80030072009c8df8f27143a00cc0c040278072443c01290b1000e006c7fe8545004e05144218f9b01ea05dc0589090804f00e48878f27143a009a01cc0252162155c01290b1000e00040a481c0804f00948588009221a006c7fe8003006600a403391090dfa1e2424384592c963e6a010c02709720094858800700360004728959b0292008407080df000a039a013c4b9004a42c40038009221a006c7fe800302de009c79380332b36052405a819901c2424401c85510aae444450e8503292500e646b803a804f12e401290b1000e00040a280a50251001e885802521620004827803d004e12ec88881570e2a05bc005802521623e6c00380f4804f00f4013801b1ffa413c004910d221600948588041292201143888ccb250e4ccc27c80512222140c848805302de06147cd80390115014e01290b1080655f40b54051a2160024886904f004e0104022871119964ccca48803d047a4364028850121210146004910d00363ff406483b3007e1b8401290b119964ccc27c8403000201440e2801b1ffa00fc3849287004a42c4001816f030a03cc7cd81e1012101468ca923f0026014a022d04f00363ff400194188083006c7fe800300a100f6827910b0012443400d8ffd000600f402080512921010601e801b1ffa009c82780c90012443488583b3004a42c40018403143a1c6c8898041222234ec388871719964a0c21f860d07d9010601290b10002010201ecf27004e413c8858025216212e425d91110aa200f4a128a1c807b0094858855100363ff40198009221a442c1d98003007a443c03386f30dfa491c3b0878929ae4ccc21f8085091100f601290b1000210c4020402780363ff482780c90012443488580252162000c013910f007a442422e8f9b008a21e40b091110aa6015425c942480ab37b4028d0bd0ed9011601291c5216100f68278027007a443a020c55327d100f601290b1084a155c09e8498804f002488680252162116422a8f9b22120144b2590f302de424423e801b1ffa0094858800319363c9c50e803300ce009c08f86f2804b006c7fe80030002) (q (ReplayFast.packedGroup 6 0x2f1c48c8afe8297008c078c5c71921022e011808b01db170c645408b801e06945808cab1796246454140239926008c00c808b19161a943e787a101da03c458a40ed9926008c0458c8b01da113c80693a514fe19ec0ef8c8b0d4a1f5437587cf0f661e846478f7318f652a422d8c911d7e175a076cc8b0d4a1f3c3d08cab09623dca045cc930046022c2bc86e500fd022e2e08c9100322c541688b008047007c6498d010022324c04586a50fb21d7c648801901da008c5808ae50d461d243f0931d138e0e042ff85231482067c14d948300e62bea011cc951926008c64593a501da052c0b3835b0d4a1f3c3a6873d1786055eb23819f034503b66498023011600646488c8b01da055c4fc89af13b627240b8902f1e66103c4fa41578032148457b844f191503b664980230d4a1f64645801902ae06a429081ab14822a0c0768a7083574e9457b41a993424e944d7408b9d42022c40441a58022007a0a5c01919262904541815707ca29c2045cc930046007c0a586a50f9a46443e780190be2322c0458969036229fc1ad82ab062a32546458bc30e9a1cf43d081a50346059a0d2c13b15ca1a8c16d857a83470d8c109414b8d4a1f3c00c8c8b0ed62be2011cc930032068c0d280230b823242011c6a50faa1bac3e78735029601740ef8075004506960d182ef0af201fc64980190d9a2902011c02315c9068e2e08c931922068c5b08681034a01740ef8076834b324c00c8b6100ba077c1008e051481068e649801916c2068c3e7873d034a01740ef911711c906965b0805d03be445c5728af703f6414a0d1cc93231a2d820cdc68706da12d45e2419983ce43a20c9d30320e106460ef825281eb234407a8f971f51060611d8180831717cc2c641898be64b820c3c0e519f1060e76e801e80c7018c32a407180e20b8a0c0c237073d05fe1b382bd0ebe1bbc1c0828923c505f619e804682d705ac62385b502cf438c00f8c45185e05ec62686a50faa1bac3e787b302ce05ac6238c4b02fa30fc33f801902fe31248e394a9024905fe6278ae901420d6c0b38c4b02f6313435287d50dd61f3c3a6873d02d6311c452920918822eb47eb824b03be03a446082491d7a05748ce8de682fb00640b38c4b185e05ec62686a50faa1bac3e7874d15d248547c984d9175a05746128ebd052623820bdc16b0b7a311a050c16b188e16f40bd8c4514e631349d280a082f705ac2da8c4682ef0924851416b82d605dc626416b82d6170c622417782d6311435b86a50f9e1cf400c8ae90caa2eb20b5cc4f02ce312c0b88c4d02d6008461241738d0618142af87a5051216520b8c6050abe002c144959e82d7157c0b38c4b0c0a05ca033c067184a05ac6238b4b0d161a843e787a1185e2b340b88c4482d7019c61285bd189a05dc62284ff02d629cc3d380a082d7059c6258177188a019c61285bd189a2d2c3408c2f090251cc14d84ff259e077c2228c4f0d421f348c8800d02d6148c129921482ef02842de8c4d0dca2d2a0b9d4ad185d05c602e81df00323814574416b924e483a033c021189a313c03385bf188d019e0b38c4b16961a0435080670f99059e2e48c250b8e31342e08c450b76311c27f808882c70d7c109414b829601720b0c15f17c5055e0ab8a6082bf114c56b415780322f246458bcb19b22b4a0a5c1df02961cdc0ab8249053e099a0abc1df02961efca4285ff053e18a20a5d1eb23150516580836d15a504365f7815b12fd022e04581450dae052c35785bb0d561f3c39e874d01f2079c1a48a7f05560bcc1ad8e01021a195c12494a71786092c75e80e902ba379a0a5c5bb0af21aac3e787d50f421e946478f7309621e847b981e50c16588414a87488117006457c808b192905160ef85bb029605143e786aa829716ec0ef80190296055c53f93a511bd055e35782f3055608ec1128e8102a70a24000414b8b7604c400c82b703be006435587cf235241520a2c7a11fba323a0a1d0350b7258f427b413daa1a347a09dcaf9025f0f2c58141238a9a007a08fc6ad11b904562e08cf882270064582410f96462a949d28d40820b00648c040fd89d2007a07dc0fb04c6099473640fb9c6a098471c40f591a216b413190e081e71ae436083a51a9d03ae2cf85cc81cf1a1c78d40b982fe4e4a016c6970cee4f34936802c81430064574409380322c0a041c5ff0a46067c14d948300e70d6c12990af095101be65684b68097042403280dc808f0acc023806f003e004403985c70922125c0258827050101cea9285f10db2191c1638aa88097007c2e485c1026201bc1598497009608f403d80150692515c050825500ca01cc54d404b8566011c2f885bb003e172431b8491009601bc12396170a9a3b6c13785e9043219ac2878e7912a1012e0088c710bd215d410e40478262171c2e480f50262171c2e485bb008e012c04182b30126403c09884f70b7258cc143922f2011024e2dd85c90b82171c09889cf2c020adc53c8f850cfa1a7c3e787a101263dca041c6c11bbe13dc89e943b06be273cb008a791f0226da037c1310b8e172407a404b8b9203d408440478b8e0acc0988047155208f42e48131206a505c05c807b002a09640c5814f0b8e17040238ea1056603d41a4804b00de292c5458aaf0b060f2c80d406f91a201cc0778b2a809728e44d38ea713ad011e2e48231047a) (ReplayFast.packedGroup 6 0x2e42e78cdd0182189475a947b1d5256142158ea2818319cc69440b98ce6039a032c0c3009616942df822f00b30154011404b8862012c05c80c100b200740329671048e54ac1b94065803a08bc03295211c95023e1448e1e80cb0a241468e68809703cc05c8059003a11b430f8c1b08da187c29180c1003a19d432986c10ce619dc32c804b0b42023c07c80f1029a25640a08065069d03c600e86c101e23c041ba40f986560c0c07840f3817203cc02c801d0ce654ac123832b09ee15340838e9681e7030400e80f301f23a5c11781078512399207cc6730a9a3c141bc40f3803a59c41b940c18ce6155c060814909ed02e605c801d1b3e03b606180dd85123662061c22f1b4502e621880dd0186016400e80ed0172030424c854501e6056c77d80f081e7007436086b9074a194c32d822f0636353c09880f325961be439582891c3e565c72940f3803a3a1414a8e4a818319cc0608d330aae12842768469119102e633980b90aae46ea05cc0e9003a194c32d80f90b4a3bec18d80b901e503e600e802301e2055460d80f9080e3a9207cc01d01f23a1414c8e9a81f3545c1458eb881e319cc27b84f30a9a2322076c67301da13cc2688023003a03c42038e8b05163aea078c01d2a2e3ae41458e8881db008c0618059003a053477d8c1b2a2e3a942038e8901d70a3476740dd8186016433a8e410862008c06e8e45080e0f4c72140dd8b4a0a5471840d3930a3492061c6750ce610c42e640bf88060f4a05cc01d02aa0d3a02cc23b00b2041c751405980b2089400082971d6901660258da31d4a101c2188022809719d4339841d01d50076078801d0cea0f4c1208ea3003a008c0258eff0482102c756404b84823a94120801d00461024756801d0096190c43d953280971964639401d8136007402c80b90732012a05cc0bf037d016600e80bf00b2090c05c8241045608dc6d180011c7a071c01a8403084210ac2a880d31d4a3a8c75884bb075a37d472a80c72b3502e602c86730185007607680590ce609042df822b048608dc0008da31c7a00d405c801d12fd02e66d18e2702de016414d86c10d721afc477814501ba02e407c41459c4e05bc02c829b0d8203a40cb94c501f337d459682950dd103c612082431b4503b633b81090d821ae435f80ed04820372076c6750ce619dc03240b98d8219dca6282e4803b389c36086b90d7e368c05c8139003a0372061c1b709e102be6108c1d0c06306204dc4e7003d016605786530cb601640769515015e0e4c02c80f101da026c32b84d1099a427c31c80f90186558a07cc5bf013503c60768059015e026c329865b062e0e3ca8940ed80b2086c04d40b9817237d202cc22b0486026c2df802301da02ac1fb80f104820162076c3e1015d012e33a86c10d7219cc35f8677009502be07680af06f103b607680af00fa353a076c0af124e3a7a057c0af0b76026a057c09b0cb61b0433b80ed017e086c2df92130046030c0df9071015e0fdc120824300b103b604d821b0b7e030c00f86b901da156a061c0c301e202ac24e40f18cae194c43d81f081db026c32d84cd0482142a073c6191d863ad2069c43108561084069409b813619d433980df0b99034e7528ead0ae23a8a05ccda3026e389a04dc243048219d46d186430b923ab4011840b2a3d01f626e801e80b3368c02acead08123a92027c68506da2a22011c1c100463232020c01900b1008e64a804f00aa010401180191482171c0d58c911916026c57286a300f9013e0a5805514fe1814311858f0082008c33980b910120d6c03086c50c323b1c75b832d0046013c4ef40b980461b4c4f480230daa1b4c35e88ed11d201fe3028683017101f630292e526da05cc3f4405580aa06cc648807d004601fcb1481e705760afc5998693065a0b1202ac01903663244302807d0d06008c5628ad301162b9419480551e760d7c00f8edd20a9015657287e50f66560c0d2805481170a8ca22407d80fa06ac645855f00321a0c011808b192218149b2814515a6015c97292852c720b040738c850fca07a40f187c701a6129c3d08eeb08c2479a045c01905de097401180fd12d205f40bd8ae480fb008c03e80f080ab0154614404181f2008c076802301e2022c0d48a83008230b4151876b0a0e1d6414c838081730d8c05c93c48353008c0d480f082f7008c53f801f02f62d840f384db0ffe1eda0d4c1a90116008c2de8a7f191a0716302850683530104612408b803e32542fa8c8f0d86008c35a857f1922180c63d808b0bea15e4020832d0b7a18641e99169079a0794aae87bd2c89022e36180230d6a15fc64881a909b613a46428969192a01040118b61022e05ec9a793d122090106020808b035317d4647408b8352008c2de8c8d0356322c361808b03663244011833d001e1aec0e28b650d66230a0e2c1ab19160af4b148a7e838316f401140418082052a0d9c5c7004501060208c948357170c0114041804603b404581ab001e008c2de8b6315fe1a1c15e936f00821b9c54041ab8af2188c2e7802303560d7c95485fc83571a0c02041a9801e2be2045c08b00460ca44048207003d022e011800f0d6a015c045884501fa0162045c08b004616f41948057192e170c64581a50296213c00786c30d7606a446181e7162a2b4c93387b315f906a601185c3191616f400781a51946))) (q (ReplayFast.packedGroup 6 0x4e2c3668fd714c901563668019148a1a943e787d50e6a1bac35b80748067006c57586551761006e019805519ae0164153803300aa2fe400c8b1f2716340c0168355036e1bdc1af801b24050166019805517f2006458f938b1a0600b41aa8aa100ca34dc0db805900aa00cc0348011170901a601681b7006601545fc8019163e4e2c681867b06aa0db425a8ed880cb00cc02a8ccc8063480c3e7874d1f1200c4a79405980b234fa02ad38b005a0d540728325003e081c36780f6806700b4019804f83f6007a019c055271600b436685790032340c1aa804f0b8206dc5918aa51a9200cc02cd2030f9e1d3481693772a21015600f938b1a0600b400c83550db606dc7088b15010a2fea027d38b1a0601740ef81131fae2fda025c68706da47f4027921d04160be2022c5ff0c0a04f201bc481004500d63ec875f0f9e1d346df828727b100ce5fc85c117f900c62ff8044805b32cc2908a0c803b002c35795ab29365264161856d0d2e3bf4016831d0ce222ec2f691b900de09a4b12400b803a0914005401d803a3a04005823102a5002e01885c9001500c601980311b5a008ca8b8da9080a00d46d84033806600c60188673006e13242a684ec806f00c4005801d0d721afcaca86468067008c01880330816101c0918ed28067008c33a83d3001600740258032806300c401b800b0c6e0154144828d045e39a202ac637003a54841178e4a80973a2431b80ea806f00c4005801d1d0218dc1468eb4806b00746cf800b0c6e0a346db4031806e00d40188d8f09a236b46d8800b009636a42028026809719d41704037806a00c4005801d0d721afc3238675006e015402c80270806102c1e9804a80b3134476980271d5a19d435c86730806101c27b8ecb0ab6533c0a3929d1cc20a547604055803a002c35c86bf0c8e00c401a803709c213440a680588097134401940378ca619646ff81cb1192008cab9840b1bf500d600585c90062002c00e86b90d7e191c33995a5006a363c279833509d900d601186b90ce613cc276855b029237fc2048dfc8063002c00e86b90d7e191c33985c9004600c4ad2803700aa13cc35c8673006900de018800b0b921ae43398da309e600d627681590ab500ce7648ecb081236a2018c00b0b76172408888c9239200c4019800b0c4600747498d9f1b1a3a3a019c00b0b9200c401180ed081601940604031803a002c35c86bf0c8e044446495731d120a2472b822f1d45009e2e48022801702e4011809b0066012c061806d001600c401380c1011e189409c867312fe0a2c3a48980804f031c11d8031018602e4036800b0cee0a2470f80371c62375c03481090de61bd40b7822d250e0c046e0935f004e03547038deb29ba145c5eb403180da012c00580c10172008c2df806d0066189406380c30172002c11d8031006a0a24734403580d21bd494386f3045a19dc1448e31006a02746eb830102de042201ace31132200d40b783011b8202cc0c28e070196028c1438e46814723fc40b8e5d018a399201ac6750ce619dc7c289cf01465802019c06d0016054c01a804b018602e4036800b0512398470f80bf01a200cc01b81551bad034603486f30e1e0a2c729928f0ce619dc58b8d4f05de0c0c6f58137044e04744bf81190cfe034490540bf9c3e008c19d803700d21bf43c4828d258a39a473285bf1b9500de33a8677005e00cc01b8dd71cae0724085409d8cee370405f8dd6806b012c06180b900da002c06e803100d20a2437e8e610f120a92018c033006200d46ea809d1b79037611d80c780da002c0a940b98172030e036800b01b902e6036800b009602e4060c2891cc102fe0c681088173100c0058675081602e41e98e5681730a24036c00b009600747498d9f1c9601b420584091d123a2cab9952080db012c00e8e931b3e01b437a92870de6002c7258023017202fc0b78e8102aa030471c8035003a19dc21584211d123a2c6d583ad1b8e4bac063935e8183007411d8e80817f02e433b8109003a055474040b9809600747498d9f0016392c05c86750d8219cc35f86771bb602fc06180c11f0a273c49a93a51d0208ec16640c3803a371c03686f5250e19d40b7842f1c2a4ae412e8e891d1e0edc3b3956104aa03ea05fc01d00963a4c6cf800b1c96008c05f80c18136008a05fc01d1bb602e4339867712fe02fc92a89b72b3e16fcb0040bf803a376c03686f90e561bcc116870f017e37c414a8e850182046ca2e8e0d030a3892060c01d02de19cc4bf8e81097219fc2788545034e38948288185072215444b38e0d1d2e14aca6e40bf803a3a04060801d1d0202fca7540b980da1bd4943801d1d0202e46ed8139026a38946f880bfa44e02fa060c01d073602fe14a8e84817304c400e86750cee4184084816f0172371c6d58fd51d1102e60988677021200749af818d01aa389409b8df080db007433a86772b4e3a2405c806900da00cc0988ddb20c23f5205cc01d2b4e3a2433a80be8017012c0058065845e3ab2005c22f044a030c03286750ce617342018211003a3a0471e8e490dfa1e2405c800b04be39c400f85452c1a3ad4a3d82dd1d51002e72486fd0f121bd439786f3248e0a9401a801d1d02195c35f86251d6a3dbc30f947b08ee3aa475292fd0016028c2b281ee817319d433985cd080638f472486f30ec2007474086570d7e) (q (ReplayFast.packedGroup 6 0x77c01a81712b6618b4693829b0bea0a1412980971f1900d658b8be901a234aa013c0190d4a1f3c3d0803503be3f74013800f0e9a1cf400f86d702d601b41ad800b27be02d40ab8be680db110c01ac0270d4a1f3c01a801b02d60064007834906b61d3439e8519160633040ab8bcc806b003c1a4835b0bf2029c00f4027806a009a031cb030caa2f3201ac00f06a6100c03181df0166006435287cf0f4200d405a4063855e0d4c2fc8349050a0c94a5c80c7028500d63d08fdd1e2a0f72014c19f053601b41c3816a801f003c01a80e5017600a400f8019064a1a943e7873d002250ec58a806314d500a600c80bb006a039435287cf003e1dac01440bb803e003c01a82b301ca0c9435287cf0f423f740ef82330691003e05d8a99017603b454e80dd006a039435287cf0176039c192874d0af203cc075800e81e719ec35287cf0f661f342b086031ebe1e2c9d5852309f6129421b80f18a1a006a076c0e701761a943e787b314de49fc53540eb8436000414782951b5d039e01a81a501c9037601a80e5003202ec5268a3f01ba069458a40dd8d4a1f3c3d982512bf902ee01a80e50d4a1f3c00f876b01ba02ec00c832500222c5430186011652086c14b800081771a943e7876b0175037635287cf0ed602ec01a801901ca1a943ea86eb0c521f3c3b5801f0f660044a748b1481a3396c817403581ba298c35280dd003205ac01a80d081bb400c3b580dc806b0afc01a8a9c81bb0064068cb1b02d63b5c5218b8f02bd033e17782e72365032e27e801a80ab0154340816917d9031e0db86db03da05d2062c1b10db612fa061c6af245e39ca060c60307024b743ac875d0c921ecc3758456817f139401180171b6a047a05ccf85007a58049b2956480c31ecc3d0856104423dca005c00b00c102ce0058d56814f002c08140a580164252051c00b05e5027600588768137002c87e408f80164f32042c00b1b2901d60058f7480db002c70e406980161b12032c00b0ce1014619389cc809f30845988d73158624646c2400f95662ae4556817115790036006806500a20064007802300da077c03481df274e077c35287d50dd601d44448d391c0a00f40278b7a80eb38145c0406d80a2006458b86a50faa1bac007802316362c0c0a885b516250036032800f040201940ef8051003201b40b586a50faa1bac3e78735001a01940ef800f00ea2a7435287cf0e6a1f54375800d00ca077c00780750f9a464400c8a551c0a43442da8a4680db2c5c034ce0516f9019602e800e80bf480c13e86a080a31704007c0190046014403492030f9a46443e7874d0f42003c032800d00be01b45b385f51c2e021c59b405f8d3a008c028805f00d2480c3e687450f9e1cf41e9800f014a019400f8545088a05bc1b3806f025e0dd48aa406f86ce19ec88b91f303d644147798ec480d301440078065088a003435287cf0fb21d343af8b8116364e948068a9d03be17d41ad950917d9017e00780510046019402f80e900d219ec90187cf0f9a1e8439e874d0e8a01bc8f9963115ad01be5638b6705a6193c70b406997021a0435087cf0e7a47cc58d405f8016007c22281b1001a01a403095d721ba057404c806f0d021a843e7874d2cda11140068bed0d021a843e691910fb23cf481c80850a4617fc02f408582fe4602037c44506b62b1c5c092030f9e1cf43a681a3166d01a6034806d958e2e0466c8a5480d31a0435087cf0f9a1e843a6874500d2385c327892702c258bc17b40698d021a843e78b030ed62a12032c00f02d501460078019188a01445658b2700ab0d9c8c687490fb21d7c5ab405180ca1f645bb817f1a31012e00c8b10801f003c028805501ca34640728977030e039403287cf0e7a01a40b787cd0e8a46443a684f9003e15145bb82bd00962f8a034cf8507b50196901956680b30cec3d7405580aa007c19d80a680ab0144072834903be38145bb4051801e0394588403391ba008a016c6031629006e00d80330b7a340c01680510036171c67f405199f6008c2af8605295a32ca019c5cb003500b600d85c319f1006e681938b003600b466c8104805b0454019401b803200b400d835b17be2c349c586a50f9e1d3439e80510059006e532801b14ea2f4c9c540518036055c90a4033a71600cc3668fa300a233f467c938b1a064d4435287cf0f660a1cafe4033a716006c028805500ca00cc02c8a751546340c3018f3314c901669c5801b274a315402c8d3e806701a4681805100aa4e2c35287cf0e7a019432a8bfb26a24e2c35287cf0e7a019432a82cf00aa2994151803280d31adc9c5406580aa4e2c00d805100322bac58a8a4500b30a8c9a88d0280ab015400c8b2280ab4e2c167810f0d6e4e2c35287cf0e7a19545fe405180320144591801b18ae4e2c3528bfd057e00d4681405180a2006c0b3938b00b201549d28d0300ca0f945324065a716340c02a92030f9e1d3439e802d06b6055c5ef4055a716340c90187d90ebe1f3c3a680550032006c0168aeb00ca0d6c2fa80691592542456c406980b2340c03285f50032006c575938b02e22b6459083630ada086c34b80cf232d019600d801915d64e2c90187d90ebe29141518dbf15b101666818051003631549c58bf906c60bb202ac1df00a200649c58b0d201a33e2028c01b242a33fc02881df27160154681867b00ee) (ReplayFast.packedGroup 6 0xc9406e8103098e03c2061c15d0d5e08e4935816d2532030c8f88438805f03a4a1786db036e00dc2ad80b7018e1fec0b7837d0a8a1c0492d802f01c60c94008804104660d5c09884e90062432c0d68f5081c70dec2494037823203a40db8355032e057401b80bf8db601c406387fb064a08cc46a84710a6e010411c922d24c6030a01bc6db00e2046407481b706aa065c063942f283e02fc06987010a9a038c07f84d9010e00dc01a40ff81d21b6c03880bf018e018c27980190b8a16fc07280d100de0174b1440bf8db601c4063942f067a139426d963f0a9a40d492d8e4d017d02be036801d005a03fc0574119836e0d5436d82b307524a5c37b4115836e02ca089c6191d6d043e8b985032141009600e802480471014011410d880e008a085c4090045041e2058022820b0f8c011410389f2465200dc511003503ee289801a81f3112400d40f78a66006a079c4ad003503b6358801a8197031c182408b803205f2041c567031101de2348e0280eb159c0c540478032011a039c5c700e9012e0558320804b032c0368b1700ee012c0fb8073004a022c0688083267e1ea43f492e506be0c940c180b2804b01dc036804b003e2c5c04580830b6a0c94072802501d7423c059408b81160d8c32581ae80b7086c2df805a810b0f2c011405d857e0af402e4075803e17242e085f901760f4c04295bf00ea09145f84085803e0abc36c8085037a4a5c3184085855e1b642fc80850c8e17fc2e085c90176007c06380e506a620945cb82490ef2221c0364085803e031c1a982af0bf2125c5cb808516aa096a042c3530bf2007c357808481cf16d4068400d801a46d2072c00d1a2d013e006804e808b003402240af801a02ba06ec00d0219034e006897e81a3003468f40cb801a505205dc00d050502d60068cf28167003487540a7801a273a050c00d1d85025e0069404812700349fe4091801a3132043c00d197d020e0068af280ef00345704073801a2b3a037c00d163101b60068d2480cf00345bf4063801a2a6a030c00d1a59017e0068a6c80bb00345a24055801a2faa025c00d166100d60068d288063003415980d2805b003455f8abb0c062b0a014c00d01a500760068b31005a2c5a007c50f0035003600786cd0019003e0078d1900620034014800f02d600741ad8be32ad61a943e787d9096a1d7c332401d8062006400e86a48063007c006800f018e411a006c00d003d009e3a6873d06aa06dc0b18edc801b00c400c800d0d4a1f3c39e86b727bd00360148031001a00d40b5801100ba077c9468026801b00c42da803502d600c42e083610e920d7c025805d0b8a06040dd800c809700c42e083610cba148c3a4835f0c3200d40b583251dba10047b68bb71cf2429428780ca806b00c42e08035006216d41b083690e9100d601885c1006201740ef80290cf63f5c531807717d100c635287d90ebe003c0188c450052346400c80d102c100c60078d19152600a45f182bf003e00c43528011064a40b43e78d130e9a5444a10817906be3b745084031803e003c5f18d190cf600a45bb836d241a480c3e7874d243a05e45088355036e12d2014c2d900322c6c00f801900621b345218029162e00d458a860326a21d2414d82a306be1bdc0b54035803200a458b80310d9a290c0fd80a10546567c2da80b0806300640078b108053003c2e0804a804f445c32a8b36803b003c68c8167162228442088be2801f00a400e8445001e1a3400f86af0146039401393b716d630e435087cf0f9a1d343a2963117b1009e014801d01ca009c5a48c3d001e1a342fa8bab295e00c461b4027805200740138b6f0d021a843e787cd0e9a1d14b188bda804f480c3ec875f0f9a1d148c887cf0e9a00a400e8445001e1a3407282e722461f842ff85232906009c59a940d1b7e067c14d80732435009e014867b02fe58c40134029805200740728927003a0394033805f0f9e1f343ec874d23221d7c28c838100360a6c01a8055170100d6222800f0d1a17d433d80871eb6466c291819080530074222801f02de15140728067166e2fb434086a10f9e1f3439e874500de006456b402780322b5200ec0270d4a1f3c3d98029197a330400e927f1975007600e85ff006900760148027197a33040b88cb9001e2f3435287cf0e9a520ca878249003a36bc049401d801e17d40148027197a2f346608171197222f435287cf0e7a0d7c1b1816b01120d2400e81df00c500d60148027197a04fc6604029801e11141ad80270d4a1f643af87cf0f66006403686970a32006c00f86b1018e064c0b58061201a077c01a802917da49fc5f3856d0a8e025c0419599011e024204bc00f0bea086c34b86a50faa1bac14d82a90c5222b42ff83f480531a943e7873d0e9a1f643af8027088a0064007801f018e05ac030900d006a077c1ad81930a32006c358806d0faa1bac125815701d2025c2fa88c1010600a4135819c812f1a943e787a11a4e04947b940838016094c10f8f8c80c3003c22286a50f9e009c00f80c702d6146400d80190fb21d7c3e691910faa1bac58b8b1b15ae01846df8f331eb650340418b1480db1114007806d0113031c00f406d801e11141ad86a50f9e1d3439e816b00da2f946908157016101b62228019001e0d6c35287cf004e007c0c9851900361f643af87d50dd61e84044923d08c2)))) (q (q (ReplayFast.packedGroup 6 0xc6018806f16dd00c601880ce80e300c415c406f80620b9a036c03106ed01a6018872280cf00c452740658062249a002d4c90009018e274800480c31b4c002405f8d26001202ec031187d0166018816a80af00c41ba40498d5a0012022c031153d00860b78044801b0014010800c806f03f4002400d800a03f40028351001a0012007c00f000900b61a88004801b4594006800f8b8600e2006c01902623abc02c8037001e571402b800d1a5e00b400dd4272c1600143538585011d003602490c7001e0164ae2805d0aa2398c006801a80bb015c01b813109dd015e0188005003201248638037001e0164ae28eaf0262136c02e90612796063c354806900ae1624b05405785fa00ca007c00500ae04c4a628129025a038400286931d5e0b2c0328049218e00dc02c813109de1544007800d1a5e00b42c294ce809300dc00c80591e9a04e47e09021009200cc26882f080bb00c400c80591e9a04c40e18109218e04e4810405b81aa530a02cc23104860004144914080ab4894022c00509d20112027c4e500090116027804500aa248c018804f02d62c748934055806200640b58ac7126a0d9c08b81a111ce1d6c3ab87472322077417a404f85b200c40028019003e13a40848521008a12e40b585bd065a171c2e58cbd003e248c01881a101de3f9448f85570c3e0ffc81083f3048600ba022c521003e32c4020c4db0009000e00180772036041c810403fa1d2439c0868f22806f172c00240358b860012018c01f000a13a401b402f9dee042c80e4029893200ca011d16922ea008c8b7402787fa00ca012d3ad29ca4554083915a803b16f400240118b8e001604580b3004a02240128355006a188c008801f0db607ec0db80051e02016403881b92c6a0a6c018835f08fa47c476380a51bde057401a862b0f7a1d34a3e80548023007400f80e5004a0d540178041000a0b54062874100221e6c7ee806c803b03940128355059e00d431181e700be007c02080051e020314013829b00221ef400e8628804b02cc0308019004a018c02a8073007e01b400586dd0bea0204037835b010e024401a802906c6146403f80d100b6013c3f284dd0089013e1b1806f00b61d643f2804e80b717d41ad874d096a36bc0da82490242543a027c56d06c617d43578dbf281a0a6c0cf80450a7203dc079809901e203e404e4045816a016c3428864807f00fc07280350c06013c043403f8122009401a806f00aa021c0318093057e0d6c2fd80c1053605dc0b24025812200d4151808b00aa4bdc7b3875d03ce1bac01280e4806b01cc01a4029811605bc039805d00aa025c01a806102d6019c343801f0a8a020c1ad809501420a6c01f8249008a01b4014819b033e4e4a01fd3d920621d3c3a6803f0e8e1d648828ef3281901162fa827f008a3b42050d12f122a033493c806d04921034068408380c60a8c6d28082812b1a1c125873b0e8a4a6cb18408381ca033407340738106018c03980b28107006403785c101ca020c0f3906f00a9020e2e485c1017501ce043801f0a3203b4051404f8ac2013c3138fff0f7a116c839404f88c21b42023c0472035012e07d9347001d010619d8004805b45947a6810d22d500962da81fd01a100360879170800b00dc002800d064a1a3c059400d800a00dc11980b2800b00dc002824105660ac405980cb1dba057405f837a800b00dc08a8073000a1a5401b82b30db60094016811109b20034079855b012a135a012c2a70566006401780110b6a018c0368031004a03942b08082805b006401b806f005a090401b8067005e1a1c15e91f30e761d1407582f8805b00dc0304005800a00dc08a4005848201cc15882a70566006401b80d30db600b42ad849d08ce02ac02582430b720104002837b097e4dacb118f4f0d861b1c74185b5009d00b62df8072803b007401681e7015d020e371805480e701cc01b80d10566006401780a103f600442f9856701060754084824118e200042e2824303ae3bdc80e810b0b22408412b902481430acc01b80a101a2029c3de82b3053600dc05c40a7806e01b405b80a6817318a401a40b7806e00bc39e824b054e0acc05c80b7006902e601b805e816f1ecc12640a7806e022e00c806e80e700dc153801901a200bc03780e500c6157c41b4039820225da01bc5c309b6139419e8019006e06dc1aa87fb00723b742dc804106f501ae0868eef2185011e77b810d203900de26d84e50b7a0cf400c802f021200dc80d804700d6539480e810d1dee090c11883c2808f008c083901d08763bda01bc4e507a500be0178019016e022c0dd80a7067a031c01e80b90b82011c0398f85126a559401b80d8817300bc00c808b0376029c063803d136e02e4028c36d00a102e60178019011606ec05385bd2c0202dc92a89b70cd21a0c36587e50fce1e843ce88850b863e142af8eeb00463c3a045c019005e030c2de84db09d258044db80c7007a014405c836d126a022cae6860f0fce1d1cb1d8b0a817300bc06184e90db60cf491b85bd018e00642e180b8818f00bc00c84e910c2136c2de833d0b8e004402086690225030e01780b2816f006401784e509ce029a01bc13b0202021407789fa805f03a4a1780c70db606dc01b855b016e04641aa8197018600bc26c84db09ba1c0492d86df0026038c06480dd04821a3a071c355032e) (q (ReplayFast.packedGroup 5 0x90c11e843b001a085468a819915310036074802100b200740208063009e00540cf8133001a0a8c82e913f298a06541b2400d81d20104031804f0032559454a8a8d032a0414a62800c8013007c00e8041009e002400a819f000e2a54546800f020a3d22003c01f0012016401a801d0082013c1518f37046e08ac02280711e460ffc00381e71a21002601a801d0082013c00c82151a2a2a647a481e707fa00247914017808200742fb8059006a013c09c8135002a085468e8d15153233c40f3876b0eb21e441f884c10705005602c8035003a00543028d11152a1dac9ba4015808217dc02c80ad2726298a009c00b00be2e8404d400b802200d4005801500fa134406f80410026049ca678028802b00dc096800a802701bcb37800a801b419c86181332039002e00f801d001a0104031804f001610ec1bd80251e89002e03180190016004c0068041009e00540118053002d008e00c8063001604241bd8a28802b018c00c800b002600f44db800d0082013c0118001002e00541bd9062804740d400c8c71044608a407a827b2ac9005e1bd9156802b580402981050b2204cc9c8805c80270064031800b021200341bd9018801b0064005806302120104027801500263bdc001801900c6002c00a8109009e01047e38013203a00bc006854d0aae408c5f784bb126a0cbc02e8945052a0232009c231002500564db80510079002e027802d003a010400a800b001f013c03080788017004401a8015003a013c0078063002e11f42a6800b17de00e4011400b803a003c00a80350022005c2a6847d0082013c0b7806300c2151400c93690046009c7a7802b001612cc01f804300d63d2478484bb00ba33b467a85f7042a2dc41b39636805718641b09622804f018c027803880470104031804f1f2a41948b0916709760cbc676898710ba262200ac00f003a0104031804f0032155c00a9061004d005600a804f001e018c01a837b145200e48aa4017809e00ca00ac557001e0074020804f006600ac009c2950001003e007804f0059003e121805700c6013c81a80410032003c2a68557266202f4348807b25a60d6c00b8da700ca010403190632566598c8ae803b22ad003e02b8063009e40d402080610032003c00e94572986053c9b4906107fa02a406b80db0ab61a4471d835b0096095403a80110256176407a802300ce0a3489d400f80c6013c81a800f006254bc009400f80ae018c0278069001e4552009c063009e40d4102803124de0054009801700e61934002825a80e7003402b8063009e40d403291551f5e4acc2318a848063015c02080610ab60654b318803120600c2037c041003d) (ReplayFast.packedGroup 3 0x600f8059006a0074031800112f225f44bb81c51255000600f8059006a0074020804f0012000454a8a9315322a342af810500073c3c3ce87bf2c89000600f8035003a0104027800d000e0004005800307a6011a005c5b9003a0104031804f0032042400d818d009a003c04f80328003007c0068007002a002c01a801d0082013c009822b008a01c400083ff002e0bc40368310802f3fcc812901d03ce164468840158016018c020805f099e00d400e804f003212cca5b8003008d004e00682471a6203d2006c01900c6013c81a8243047a08c407a80010026016ca814009803e00d400e804100c6013c00b8009206a))) (q (ReplayFast.packedGroup 2 0xd4027835b000a18641b083d322d2002468a8d1100fe2f8a004c059010a07942a0807f1799001e00f8035003a01040278cf51a3234840828007000a18641b0916f275a153c8b4400780aa286a000c01f00b200d400e8041009e000467a8d2b1a322a7469081050d120a8c2af876b0eb21eac1c082950b2d) (q (ReplayFast.packedGroup 1 0x2c6c0588b0b0abe041478787ab0f4204ec7754001803e016401a801d0082013c0008007004200148239043142e0d942af8002800b007c00e800700b2) (ReplayFast.packedGroup 0 0x248011003e00d400e8041009e00640008b11162e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37610 : (runProg 6 (evenMask 217) (s37610,get4 s37610 0) p37610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h23 h28 h30 h42 h46 h64 h79 h84 h93 h102 h106 h108 h116 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s37610 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4008 u102 102),Z7100,(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R Z5007 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1817,(R Z5568 u93 93),Z1817,Z1817⟩,⟨Z2826,Z6216,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4348,Z7295,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,Z5253,Z1126,Z1126⟩,⟨Z2042,(R Z5656 u102 102),Z2042,Z2042⟩,⟨(R u57 Z3022 57),(R Z6494 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z480,Z4674,Z7579,Z480⟩,⟨Z1372,(R Z5362 u127 127),Z1372,Z1372⟩,⟨(R u46 Z2304 46),(R (R Z5766 u42 42) u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3373,Z6749,Z3373,Z3373⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4867 u42 42) u106 106) u127 127),Z7824,(R u46 Z667 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5472 u42 42) u106 106) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5869,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3689,Z6919,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4062,(R Z7132 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z998 84),Z5027,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5586 u93 93) u127 127),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6300,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4418 u93 93) u127 127),(R Z7357 u28 28),(R Z297 u102 102)⟩,⟨(R u23 Z1191 23),Z5286,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z2081,(R Z5697 u127 127),Z2081,Z2081⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6536 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z522,Z4739,Z7612,Z522⟩,⟨Z1423,Z5392,Z1423,Z1423⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3446,Z6795,Z3446,Z3446⟩⟩,⟨⟨Z770,Z4925,Z770,Z770⟩,⟨Z1654,(R Z5505 u127 127),Z1654,Z1654⟩,⟨(R u116 Z2646 116),Z5988,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3776,Z6968,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R Z7192 u28 28),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5196,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z5609 u42 42) u106 106),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u116 Z2921 116),Z6366,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4520 u102 102),(R Z7445 u28 28),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R Z5311 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2214 u44 44),(R (R (R (R Z5716 u42 42) u102 102) u106 106) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3206 126),Z6582,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z575,(R Z4802 u102 102),(R Z7692 u28 28),Z575⟩,⟨Z1443,(R Z5427 u93 93),Z1443,Z1443⟩,⟨(R (R Z2452 u79 79) u127 127),Z5825,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3568,Z6834,Z3568,Z3568⟩⟩,⟨⟨(R Z806 u79 79),Z4962,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1701 65),(R (R Z5521 u93 93) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6050,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3829,Z7038,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4276 u42 42) u106 106),Z7243,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z5223 u93 93),Z1079,Z1079⟩,⟨(R u46 Z1935 46),Z5639,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2956 121),Z6430,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4576 u42 42) u106 106),(R Z7512 u28 28),(R u65 Z428 65)⟩,⟨Z1328,(R Z5338 u93 93),Z1328,Z1328⟩,⟨(R u108 Z2277 108),(R (R Z5742 u102 102) u127 127),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3319,Z6680,Z3319,Z3319⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z4825 u93 93) u127 127),(R Z7741 u28 28),(R (R Z620 u5 5) u15 15)⟩,⟨Z1554,(R (R Z5444 u42 42) u106 106),Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z5852 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z6866,Z3620,Z3620⟩⟩,⟨⟨Z869,Z4982,Z869,Z869⟩,⟨Z1767,(R (R (R Z5544 u42 42) u93 93) u106 106),Z1767,Z1767⟩,⟨Z2757,(R Z6132 u28 28),Z2757,Z2757⟩,⟨Z3880,Z7069,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4026,(R Z7108 u28 28),(R u1 Z16 1)⟩,⟨Z907,(R (R Z5011 u102 102) u127 127),Z907,Z907⟩,⟨Z1825,(R Z5572 u93 93),Z1825,Z1825⟩,⟨(R u23 Z2834 23),Z6244,(R u23 Z2834 23),(R u23 Z2834 23)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R Z4366 u127 127),Z7300,(R (R Z268 u5 5) u8 8)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5262 u102 102),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5665 u42 42) u106 106),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u57 Z3032 57),Z6502,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4690 u127 127),(R Z7589 u28 28),(R Z489 u106 106)⟩,⟨Z1378,(R (R Z5372 u102 102) u127 127),Z1378,Z1378⟩,⟨Z2336,(R (R Z5770 u42 42) u106 106),Z2336,Z2336⟩,⟨Z3413,(R Z6754 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z684,Z4873,Z684,Z684⟩,⟨Z1633,(R Z5487 u127 127),Z1633,Z1633⟩,⟨(R u116 Z2598 116),Z5956,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3696,Z6923,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4082 u42 42) u106 106),Z7145,(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),Z5038,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1857,Z5594,Z1857,Z1857⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6316,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4474 u42 42) u106 106),Z7398,(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),Z5295,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2099 57),Z5702,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z6546 u28 28),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4770 u93 93),Z7624,(R Z541 u79 79)⟩,⟨Z1427,(R Z5411 u127 127),Z1427,Z1427⟩,⟨Z2407,(R (R Z5786 u42 42) u106 106),Z2407,Z2407⟩,⟨Z3471,Z6809,Z3471,Z3471⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z4936 u127 127),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1658,(R Z5509 u93 93),Z1658,Z1658⟩,⟨Z2655,Z5998,Z2655,Z2655⟩,⟨Z3784,(R Z6982 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4214 u42 42) u106 106),(R Z7205 u28 28),(R u65 Z64 65)⟩,⟨Z1023,Z5205,Z1023,Z1023⟩,⟨Z1914,(R (R Z5613 u42 42) u106 106),Z1914,Z1914⟩,⟨(R u57 Z2939 57),Z6404,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4542 u102 102),(R Z7450 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5319,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2220 108),(R (R Z5724 u102 102) u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6602,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4808,Z7698,(R u108 Z579 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5432 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,Z5832,Z2463,Z2463⟩,⟨Z3579,(R Z6841 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z811,(R Z4967 u93 93),Z811,Z811⟩,⟨Z1712,(R Z5530 u93 93),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6060,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3839,Z7044,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4306,(R Z7252 u28 28),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1103,(R Z5230 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z5643,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2960 121),Z6446,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z440,(R (R (R Z4586 u42 42) u106 106) u127 127),(R Z7524 u28 28),Z440⟩,⟨Z1338,(R (R Z5342 u42 42) u106 106),Z1338,Z1338⟩,⟨(R u108 Z2287 108),(R (R Z5752 u102 102) u127 127),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3333,Z6715,Z3333,Z3333⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4839 u42 42) u106 106),(R Z7747 u28 28),(R (R Z649 u79 79) u93 93)⟩,⟨(R u23 Z1562 23),(R Z5460 u102 102),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R u121 Z2541 121),Z5857,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z6887,Z3644,Z3644⟩⟩,⟨⟨Z883,(R Z4990 u127 127),Z883,Z883⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R (R Z5548 u42 42) u93 93) u106 106),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2767,Z6176,Z2767,Z2767⟩,⟨Z3884,Z7074,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4036,Z7119,(R u65 Z20 65)⟩,⟨Z917,(R (R Z5015 u42 42) u106 106),Z917,Z917⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5578 u93 93),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u23 Z2843 23),(R Z6256 u28 28),(R u23 Z2843 23),(R u23 Z2843 23)⟩⟩,⟨⟨(R Z272 u5 5),(R Z4386 u93 93),(R Z7322 u28 28),(R Z272 u5 5)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5270 u42 42) u106 106),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2064,(R (R Z5669 u42 42) u106 106),Z2064,Z2064⟩,⟨(R u121 Z3047 121),Z6512,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z493,Z4712,(R Z7594 u28 28),Z493⟩,⟨Z1388,(R (R Z5376 u42 42) u106 106),Z1388,Z1388⟩,⟨(R Z2345 u110 110),(R (R Z5774 u42 42) u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3424,Z6764,Z3424,Z3424⟩⟩,⟨⟨Z692,(R Z4888 u127 127),Z692,Z692⟩,⟨Z1638,Z5492,Z1638,Z1638⟩,⟨Z2632,Z5964,Z2632,Z2632⟩,⟨Z3718,(R Z6936 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4094,Z7155,(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5042,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5599 u102 102),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2907,Z6350,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z361 71),Z4494,(R Z7413 u28 28),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R Z5302 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2125 121),(R (R (R Z5708 u42 42) u102 102) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6558 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z546,(R Z4783 u127 127),(R Z7649 u28 28),Z546⟩,⟨Z1432,(R Z5417 u127 127),Z1432,Z1432⟩,⟨(R (R Z2426 u15 15) u39 39),Z5792,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3495,Z6813,Z3495,Z3495⟩⟩,⟨⟨Z797,(R Z4941 u102 102),Z797,Z797⟩,⟨(R u1 Z1668 1),(R Z5513 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2693 116),Z6010,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3801,(R Z6993 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4240,Z7219,(R u65 Z68 65)⟩,⟨(R u23 Z1038 23),Z5209,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R Z1922 u102 102),(R Z5624 u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6412 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4556 u42 42) u106 106),Z7463,(R u1 Z401 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5327 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2224 108),(R Z5728 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3301 126),Z6632,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4813 u93 93),Z7709,(R u108 Z585 108)⟩,⟨(R u126 Z1539 126),Z5436,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2487 108),Z5840,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3594,(R Z6847 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z845 65),(R Z4973 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,(R (R Z5534 u93 93) u102 102),Z1754,Z1754⟩,⟨Z2735,Z6104,Z2735,Z2735⟩,⟨Z3860,Z7050,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4322,Z7265,(R u84 Z181 84)⟩,⟨Z1108,Z5235,Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z5648,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),(R Z6454 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z454,Z4614,Z7539,Z454⟩,⟨Z1358,Z5349,Z1358,Z1358⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5758 u42 42) u106 106),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3341,Z6733,Z3341,Z3341⟩⟩,⟨⟨Z653,(R (R (R Z4849 u42 42) u102 102) u106 106),(R Z7754 u28 28),Z653⟩,⟨(R u23 Z1571 23),(R (R Z5464 u42 42) u106 106),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u121 Z2548 121),(R Z5861 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z6891 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z888 u20 20),Z4995,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1794,(R Z5552 u93 93),Z1794,Z1794⟩,⟨(R u126 Z2800 126),Z6190,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3982,Z7084,Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4046 u127 127),(R Z7128 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z947 84),(R (R Z5019 u42 42) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1848,(R Z5582 u93 93),Z1848,Z1848⟩,⟨(R (R Z2873 u87 87) u127 127),Z6276,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z290,(R Z4408 u93 93),Z7334,Z290⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R Z5274 u42 42) u106 106),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R Z2077 u102 102),(R Z5679 u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z3060 121),Z6524,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4730 u127 127),Z7604,(R (R Z514 u3 3) u15 15)⟩,⟨Z1392,(R (R Z5380 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3437,(R Z6783 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z702 u110 110),(R Z4897 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1649,Z5500,Z1649,Z1649⟩,⟨(R u116 Z2640 116),Z5978,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3756,Z6950,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4112,Z7183,(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),Z5052,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,(R Z5605 u102 102),Z1879,Z1879⟩,⟨(R u116 Z2911 116),Z6358,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4510 u127 127),Z7418,(R u71 Z365 71)⟩,⟨(R Z1232 u87 87),Z5307,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2189,(R (R (R Z5712 u42 42) u102 102) u106 106),Z2189,Z2189⟩,⟨(R u126 Z3200 126),Z6570,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z557,Z4797,Z7659,Z557⟩,⟨Z1436,(R Z5422 u93 93),Z1436,Z1436⟩,⟨Z2438,Z5819,Z2438,Z2438⟩,⟨Z3547,Z6830,Z3547,Z3547⟩⟩,⟨⟨Z801,(R Z4952 u93 93),Z801,Z801⟩,⟨(R u65 Z1694 65),(R Z5517 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2698 116),Z6028,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3823,(R Z7000 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,Z4248,Z7232,Z87⟩,⟨(R Z1074 u93 93),Z5218,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1928,(R Z5631 u127 127),Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z6422,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4566 u42 42) u106 106),(R Z7491 u28 28),(R u65 Z421 65)⟩,⟨Z1319,(R Z5332 u93 93),Z1319,Z1319⟩,⟨(R u108 Z2273 108),(R Z5734 u102 102),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3305 126),Z6652,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4819 u93 93),(R Z7735 u28 28),(R u108 Z591 108)⟩,⟨(R u126 Z1545 126),Z5440,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2499 108),(R Z5846 u127 127),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3615,Z6855,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4978 u93 93) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u106 106),(R (R Z5539 u93 93) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2746,Z6124,Z2746,Z2746⟩,⟨Z3864,Z7057,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4332 u42 42) u106 106),Z7273,(R u84 Z187 84)⟩,⟨Z1118,Z5243,Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5652 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6472,Z3018,Z3018⟩⟩,⟨⟨Z469,Z4636,Z7558,Z469⟩,⟨(R Z1364 u28 28),(R (R Z5353 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R (R Z5762 u42 42) u106 106),Z2295,Z2295⟩,⟨Z3355,Z6740,Z3355,Z3355⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4863 u42 42) u106 106),Z7771,(R u46 Z659 46)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z5468 u42 42) u106 106),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2560,(R Z5865 u127 127),Z2560,Z2560⟩,⟨Z3661,Z6909,Z3661,Z3661⟩⟩,⟨⟨Z895,(R Z5001 u127 127),Z895,Z895⟩,⟨Z1813,(R Z5560 u93 93),Z1813,Z1813⟩,⟨(R u126 Z2813 126),Z6200,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3992,Z7090,Z3992,Z3992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4010 u42 42) u106 106),Z7102,(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R Z5008 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1818,(R Z5569 u93 93),Z1818,Z1818⟩,⟨Z2827,Z6236,Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4350,Z7296,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R Z5257 u127 127),Z1127,Z1127⟩,⟨Z2044,(R (R Z5662 u102 102) u127 127),Z2044,Z2044⟩,⟨(R u57 Z3029 57),(R Z6496 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z483,Z4682,Z7581,Z483⟩,⟨Z1373,(R (R (R Z5363 u42 42) u102 102) u106 106),Z1373,Z1373⟩,⟨Z2310,(R (R (R Z5767 u42 42) u106 106) u127 127),Z2310,Z2310⟩,⟨Z3375,Z6750,Z3375,Z3375⟩⟩,⟨⟨Z679,Z4868,Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5480 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2587 116),(R Z5870 u127 127),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3690,Z6920,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,(R Z7134 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),Z5031,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1853 108),(R Z5587 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2878,Z6304,Z2878,Z2878⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4430 u42 42) u106 106),(R Z7359 u28 28),(R Z298 u102 102)⟩,⟨Z1197,Z5288,Z1197,Z1197⟩,⟨(R Z2082 u102 102),Z5698,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6538 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z529,(R (R Z4741 u42 42) u106 106),Z7613,Z529⟩,⟨Z1424,Z5394,Z1424,Z1424⟩,⟨Z2401,(R (R Z5783 u42 42) u106 106),Z2401,Z2401⟩,⟨Z3449,(R Z6796 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z777,(R (R Z4927 u42 42) u106 106),Z777,Z777⟩,⟨Z1655,Z5506,Z1655,Z1655⟩,⟨(R u116 Z2647 116),(R Z5990 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3778,Z6971,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4200 u93 93),Z7195,(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5198 u42 42) u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1908,(R (R Z5610 u42 42) u106 106),Z1908,Z1908⟩,⟨(R u116 Z2923 116),Z6370,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4524 u102 102),(R Z7446 u28 28),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R Z5312 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2216 108),(R Z5717 u102 102),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3208 126),Z6584,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4803 u42 42) u106 106),(R Z7694 u28 28),(R u108 Z576 108)⟩,⟨Z1458,(R Z5428 u93 93),Z1458,Z1458⟩,⟨(R (R Z2453 u79 79) u127 127),Z5828,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3570,Z6836,Z3570,Z3570⟩⟩,⟨⟨(R Z807 u79 79),Z4963,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u65 Z1703 65),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6052,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3830,Z7040,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4278,(R Z7248 u28 28),Z141⟩,⟨Z1082,(R (R (R Z5225 u42 42) u93 93) u106 106),Z1082,Z1082⟩,⟨Z1937,Z5640,Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z6432,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4578 u42 42) u106 106),Z7513,(R u65 Z430 65)⟩,⟨Z1331,(R (R Z5339 u93 93) u127 127),Z1331,Z1331⟩,⟨(R u108 Z2278 108),(R Z5747 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3321,Z6688,Z3321,Z3321⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z4828 u42 42) u106 106),(R Z7742 u28 28),(R (R Z621 u5 5) u15 15)⟩,⟨Z1557,Z5449,Z1557,Z1557⟩,⟨(R u57 Z2518 57),Z5853,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,Z6875,Z3632,Z3632⟩⟩,⟨⟨Z871,Z4983,Z871,Z871⟩,⟨Z1773,(R (R (R Z5545 u42 42) u93 93) u106 106),Z1773,Z1773⟩,⟨Z2758,Z6136,Z2758,Z2758⟩,⟨Z3881,Z7070,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4028,Z7109,(R u1 Z17 1)⟩,⟨Z908,(R (R Z5012 u42 42) u106 106),Z908,Z908⟩,⟨Z1831,(R Z5575 u93 93),Z1831,Z1831⟩,⟨Z2836,Z6248,Z2836,Z2836⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),(R Z4374 u93 93),Z7308,(R (R Z269 u5 5) u8 8)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5266 u102 102),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z5666 u42 42) u106 106),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u57 Z3033 57),Z6506,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4696,(R Z7590 u28 28),(R Z490 u106 106)⟩,⟨Z1379,(R (R Z5373 u42 42) u106 106),Z1379,Z1379⟩,⟨Z2339,(R (R Z5771 u42 42) u106 106),Z2339,Z2339⟩,⟨Z3415,Z6756,Z3415,Z3415⟩⟩,⟨⟨Z686,(R Z4875 u127 127),Z686,Z686⟩,⟨Z1634,Z5488,Z1634,Z1634⟩,⟨(R u116 Z2602 116),Z5958,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3703,Z6925,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4084 u42 42) u106 106),Z7147,(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5039,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5596,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6322,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4476 u42 42) u106 106),(R Z7401 u28 28),(R u71 Z326 71)⟩,⟨(R u84 Z1221 84),(R Z5297 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2105 u42 42),(R Z5704 u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 Z3116 108),(R Z6548 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z543,(R (R Z4774 u42 42) u106 106),(R Z7633 u28 28),Z543⟩,⟨(R u84 Z1428 84),Z5413,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2413,(R (R (R Z5787 u42 42) u106 106) u127 127),Z2413,Z2413⟩,⟨Z3472,Z6810,Z3472,Z3472⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z4938 u93 93),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1659,(R (R Z5510 u93 93) u102 102),Z1659,Z1659⟩,⟨Z2658,Z6000,Z2658,Z2658⟩,⟨Z3786,Z6983,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4216 u42 42) u106 106),Z7208,(R u65 Z65 65)⟩,⟨(R u23 Z1025 23),Z5206,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R Z1919 u102 102),(R (R Z5614 u42 42) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2941 57),Z6406,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4546 u102 102),(R Z7452 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5321,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2221 108),(R Z5725 u102 102),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6610,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),Z4810,Z7704,(R u108 Z581 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5433 u42 42) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),(R Z5834 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3589,(R Z6842 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4968 u93 93) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R (R Z5531 u93 93) u127 127),Z1724,Z1724⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6064 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3854,Z7045,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z4308,(R Z7254 u28 28),(R (R Z165 u3 3) u20 20)⟩,⟨Z1105,(R Z5231 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z5644,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),Z6448,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z441,Z4590,(R Z7526 u28 28),Z441⟩,⟨Z1339,Z5344,Z1339,Z1339⟩,⟨(R u108 Z2288 108),(R (R Z5755 u42 42) u106 106),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3335,Z6716,Z3335,Z3335⟩⟩,⟨⟨(R Z650 u93 93),Z4844,(R Z7749 u28 28),(R Z650 u93 93)⟩,⟨(R u23 Z1564 23),(R Z5461 u102 102),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u121 Z2542 121),Z5858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z6888,Z3645,Z3645⟩⟩,⟨⟨Z884,(R Z4991 u102 102),Z884,Z884⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R (R Z5549 u42 42) u93 93) u106 106),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2769,Z6182,Z2769,Z2769⟩,⟨Z3886,Z7075,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,Z7120,(R u65 Z21 65)⟩,⟨(R u23 Z935 23),(R (R Z5016 u42 42) u106 106),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1845,(R Z5579 u93 93),Z1845,Z1845⟩,⟨Z2852,Z6260,Z2852,Z2852⟩⟩,⟨⟨Z284,(R Z4392 u93 93),Z7325,Z284⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5271 u42 42) u106 106),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2073,(R (R Z5670 u42 42) u106 106),Z2073,Z2073⟩,⟨(R u121 Z3048 121),Z6514,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z496,Z4716,(R Z7596 u28 28),Z496⟩,⟨Z1389,(R (R Z5377 u42 42) u106 106),Z1389,Z1389⟩,⟨(R Z2346 u110 110),(R (R Z5775 u42 42) u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3425,Z6771,Z3425,Z3425⟩⟩,⟨⟨Z695,Z4892,Z695,Z695⟩,⟨Z1640,(R Z5493 u127 127),Z1640,Z1640⟩,⟨(R Z2634 u52 52),Z5968,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3750,Z6937,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,Z7173,(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),(R Z5046 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1862 108),(R Z5600 u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2908,Z6352,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z362 71),Z4498,Z7415,(R u71 Z362 71)⟩,⟨(R u84 Z1226 84),Z5303,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2126 121),(R (R (R Z5709 u42 42) u102 102) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),(R Z6560 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z547,(R Z4785 u93 93),(R Z7651 u28 28),Z547⟩,⟨Z1433,(R Z5419 u93 93),Z1433,Z1433⟩,⟨Z2428,(R Z5795 u127 127),Z2428,Z2428⟩,⟨Z3505,Z6815,Z3505,Z3505⟩⟩,⟨⟨Z798,(R (R Z4942 u42 42) u106 106),Z798,Z798⟩,⟨(R u1 Z1672 1),(R Z5514 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2694 116),Z6012,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3803,(R Z6994 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4242,Z7220,(R u65 Z69 65)⟩,⟨Z1056,Z5210,Z1056,Z1056⟩,⟨Z1923,Z5625,Z1923,Z1923⟩,⟨(R u121 Z2949 121),Z6414,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4560 u42 42) u106 106),Z7465,(R u1 Z405 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5328 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2225 108),(R Z5730 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 Z3302 126),Z6634,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4815 u93 93) u102 102),Z7713,(R u108 Z587 108)⟩,⟨(R u126 Z1541 126),Z5437,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2489,Z5841,Z2489,Z2489⟩,⟨Z3596,Z6848,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R Z4974 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5535 u93 93) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6112,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3861,Z7054,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4326 u102 102),Z7267,(R u84 Z183 84)⟩,⟨Z1112,(R (R Z5237 u42 42) u106 106),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z5649 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6456 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z461,(R Z4618 u127 127),Z7541,Z461⟩,⟨Z1361,Z5350,Z1361,Z1361⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5759 u42 42) u106 106),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3351,Z6735,Z3351,Z3351⟩⟩,⟨⟨Z654,(R (R Z4859 u42 42) u106 106),(R Z7760 u28 28),Z654⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R Z5465 u42 42) u106 106),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R u121 Z2550 121),(R Z5862 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3654,Z6892,Z3654,Z3654⟩⟩,⟨⟨(R u84 Z891 84),Z4996,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1802,(R Z5554 u93 93),Z1802,Z1802⟩,⟨(R u126 Z2803 126),Z6192,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3986,(R Z7085 u28 28),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4048 u127 127),(R Z7129 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5020 u42 42) u106 106) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1849 108),(R (R Z5583 u93 93) u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2874 u87 87),Z6284,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z294,(R Z4412 u93 93),(R Z7353 u28 28),Z294⟩,⟨Z1182,(R (R Z5275 u42 42) u106 106),Z1182,Z1182⟩,⟨(R Z2078 u102 102),Z5685,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z3069 u127 127),Z6530,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4732 u127 127),Z7605,(R (R Z515 u3 3) u15 15)⟩,⟨Z1393,(R (R (R Z5381 u42 42) u106 106) u127 127),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5779 u42 42) u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3441,Z6785,Z3441,Z3441⟩⟩,⟨⟨(R Z703 u110 110),Z4899,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1651,Z5501,Z1651,Z1651⟩,⟨(R u116 Z2642 116),Z5980,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3757,(R Z6961 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,Z7188,(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5054,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1888,(R Z5606 u102 102),Z1888,Z1888⟩,⟨Z2914,Z6360,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4514 u42 42) u102 102) u106 106),Z7420,(R u71 Z366 71)⟩,⟨Z1235,Z5308,Z1235,Z1235⟩,⟨Z2207,(R (R (R Z5713 u42 42) u102 102) u106 106),Z2207,Z2207⟩,⟨(R u126 Z3201 126),Z6574,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4798 u127 127),(R Z7688 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1437 84),(R Z5423 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2449 u79 79),Z5820,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3563,Z6831,Z3563,Z3563⟩⟩,⟨⟨Z803,Z4953,Z803,Z803⟩,⟨(R u65 Z1695 65),(R Z5518 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6032,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3826,Z7001,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4256,Z7235,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u87 87) u93 93),Z5220,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R u46 Z1929 46),Z5636,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2953 121),Z6424,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4568 u42 42) u106 106),Z7494,(R u65 Z422 65)⟩,⟨Z1320,(R Z5335 u93 93),Z1320,Z1320⟩,⟨(R u108 Z2274 108),(R Z5735 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3306 126),Z6656,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z593,(R Z4822 u93 93),(R Z7736 u28 28),Z593⟩,⟨(R u126 Z1546 126),Z5441,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2504 u110 110),Z5847,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3616,Z6857,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z856 65),Z4979,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5541 u93 93) u102 102) u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2748,Z6126,Z2748,Z2748⟩,⟨Z3866,(R Z7058 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z189,Z4334,Z7275,Z189⟩,⟨Z1123,Z5245,Z1123,Z1123⟩,⟨Z2024,(R (R (R Z5653 u42 42) u102 102) u106 106),Z2024,Z2024⟩,⟨(R u57 Z3019 57),Z6476,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z472,Z4644,(R Z7568 u28 28),Z472⟩,⟨(R Z1365 u28 28),Z5355,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2297 46),(R (R Z5763 u42 42) u106 106),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3357,Z6741,Z3357,Z3357⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4864 u42 42) u106 106),Z7777,(R u46 Z661 46)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R Z5469 u42 42) u106 106),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5866,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3663,Z6912,Z3663,Z3663⟩⟩,⟨⟨Z899,(R (R (R Z5002 u42 42) u102 102) u106 106),Z899,Z899⟩,⟨Z1814,(R Z5562 u93 93),Z1814,Z1814⟩,⟨(R u126 Z2816 126),Z6202,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3996 u93 93),Z7095,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4012 u42 42) u106 106),Z7104,(R u1 Z7 1)⟩,⟨(R u84 Z905 84),(R Z5009 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1819,(R Z5570 u93 93),Z1819,Z1819⟩,⟨Z2830,Z6240,Z2830,Z2830⟩⟩,⟨⟨Z247,Z4356,(R Z7297 u28 28),Z247⟩,⟨Z1128,(R (R (R Z5258 u42 42) u102 102) u106 106),Z1128,Z1128⟩,⟨Z2047,(R (R Z5663 u42 42) u106 106),Z2047,Z2047⟩,⟨(R u57 Z3030 57),Z6498,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z487,Z4684,Z7582,Z487⟩,⟨Z1374,(R Z5365 u102 102),Z1374,Z1374⟩,⟨Z2332,(R (R Z5768 u42 42) u106 106),Z2332,Z2332⟩,⟨Z3376,Z6751,Z3376,Z3376⟩⟩,⟨⟨Z680,Z4869,Z680,Z680⟩,⟨(R (R Z1630 u30 30) u64 64),Z5482,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2589 116),(R Z5871 u127 127),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3691,Z6921,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u93 93),(R Z7136 u28 28),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5035 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u108 Z1855 108),(R (R Z5588 u42 42) u106 106),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2888,Z6306,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4432 u42 42) u106 106),(R Z7361 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5289,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2083,Z5699,Z2083,Z2083⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6542 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z535,(R Z4750 u127 127),Z7615,Z535⟩,⟨(R u84 Z1425 84),(R Z5396 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2402,(R (R Z5784 u42 42) u106 106),Z2402,Z2402⟩,⟨Z3469,Z6807,Z3469,Z3469⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z4932,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1656,(R Z5507 u127 127),Z1656,Z1656⟩,⟨(R u116 Z2649 116),(R Z5992 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3780,(R Z6972 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4208,Z7197,(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5200,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1909,(R (R Z5611 u42 42) u106 106),Z1909,Z1909⟩,⟨Z2924,Z6374,Z2924,Z2924⟩⟩,⟨⟨Z386,(R Z4526 u102 102),(R Z7447 u28 28),Z386⟩,⟨(R u121 Z1270 121),Z5315,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2217 108),(R Z5718 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6592,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z577,Z4804,(R Z7696 u28 28),Z577⟩,⟨Z1461,(R Z5429 u93 93),Z1461,Z1461⟩,⟨Z2454,Z5829,Z2454,Z2454⟩,⟨Z3572,(R Z6839 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z808 u79 79),(R Z4965 u127 127),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u65 Z1704 65),(R Z5525 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6056,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3833,Z7041,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4292,(R Z7249 u28 28),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1088,(R Z5227 u93 93),Z1088,Z1088⟩,⟨(R u46 Z1939 46),Z5641,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2958 121),Z6438,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4582 u42 42) u106 106),(R Z7522 u28 28),(R u65 Z431 65)⟩,⟨Z1336,Z5340,Z1336,Z1336⟩,⟨(R u108 Z2285 108),(R Z5748 u102 102),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3323,Z6708,Z3323,Z3323⟩⟩,⟨⟨Z632,Z4831,(R Z7743 u28 28),Z632⟩,⟨(R u23 Z1558 23),(R Z5453 u127 127),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u57 Z2522 57),Z5854,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3635,Z6884,Z3635,Z3635⟩⟩,⟨⟨Z873,Z4984,Z873,Z873⟩,⟨Z1779,(R (R (R Z5546 u42 42) u93 93) u106 106),Z1779,Z1779⟩,⟨Z2761,Z6138,Z2761,Z2761⟩,⟨Z3882,(R Z7072 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4030,Z7111,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z910,(R (R Z5013 u42 42) u106 106),Z910,Z910⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5576 u93 93) u127 127),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u23 Z2838 23),Z6250,(R u23 Z2838 23),(R u23 Z2838 23)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R (R (R Z4382 u42 42) u93 93) u106 106),Z7309,(R (R Z270 u5 5) u8 8)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R Z5268 u42 42) u106 106),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5667 u42 42) u106 106),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u57 Z3034 57),Z6508,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z491 u106 106),Z4698,(R Z7591 u28 28),(R Z491 u106 106)⟩,⟨Z1384,(R (R Z5374 u42 42) u106 106),Z1384,Z1384⟩,⟨(R Z2342 u110 110),(R (R Z5772 u42 42) u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3417,Z6757,Z3417,Z3417⟩⟩,⟨⟨Z689,Z4876,Z689,Z689⟩,⟨Z1635,Z5490,Z1635,Z1635⟩,⟨Z2611,Z5960,Z2611,Z2611⟩,⟨Z3706,Z6932,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4088,Z7149,(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),Z5040,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 Z1859 108),(R Z5597 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6324,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4478,Z7403,(R u71 Z329 71)⟩,⟨Z1222,Z5299,Z1222,Z1222⟩,⟨(R u121 Z2121 121),(R Z5706 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6550 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z544 u79 79),Z4775,Z7637,(R Z544 u79 79)⟩,⟨(R u84 Z1429 84),(R Z5414 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R (R Z5788 u42 42) u106 106) u127 127),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3475,Z6811,Z3475,Z3475⟩⟩,⟨⟨(R Z784 u8 8),Z4939,(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R u1 Z1663 1),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z6002,Z2659,Z2659⟩,⟨Z3787,Z6984,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4224,Z7210,(R u65 Z66 65)⟩,⟨(R u23 Z1027 23),(R Z5207 u127 127),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R Z1920 u102 102),(R (R Z5615 u42 42) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2945 57),Z6408,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4548 u102 102),Z7453,(R u1 Z396 1)⟩,⟨(R Z1282 u93 93),Z5323,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2222 108),(R Z5726 u102 102),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6618,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z582 108),Z4811,Z7705,(R u108 Z582 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5434,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2485 108),Z5835,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3591,(R Z6843 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4969 u42 42) u93 93) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1734 u42 42),(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2713 116),Z6068,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3858,Z7046,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4314 u93 93),(R Z7256 u28 28),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1106,(R Z5233 u93 93),Z1106,Z1106⟩,⟨(R u71 Z2013 71),Z5645,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z6450,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z443,Z4602,Z7531,Z443⟩,⟨Z1340,Z5347,Z1340,Z1340⟩,⟨(R u108 (R Z2289 u106 106) 108),(R (R Z5756 u42 42) u106 106),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3337,Z6718,Z3337,Z3337⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4845,(R Z7751 u28 28),(R (R Z651 u79 79) u93 93)⟩,⟨Z1566,(R Z5462 u102 102),Z1566,Z1566⟩,⟨(R u121 Z2544 121),(R Z5859 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3647,Z6889,Z3647,Z3647⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4992 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2770,Z6184,Z2770,Z2770⟩,⟨Z3974,Z7077,Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,Z7121,(R u65 Z22 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z5017 u42 42) u106 106),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u108 Z1846 108),(R (R Z5580 u93 93) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2854,Z6268,Z2854,Z2854⟩⟩,⟨⟨Z285,(R Z4396 u93 93),Z7329,Z285⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5272 u42 42) u106 106),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2074,(R (R (R Z5671 u42 42) u106 106) u127 127),Z2074,Z2074⟩,⟨(R u121 Z3058 121),Z6516,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z497,(R Z4720 u127 127),Z7597,Z497⟩,⟨Z1390,(R (R Z5378 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2347,(R (R Z5776 u42 42) u106 106),Z2347,Z2347⟩,⟨Z3427,Z6780,Z3427,Z3427⟩⟩,⟨⟨(R Z700 u110 110),(R Z4893 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1642,Z5497,Z1642,Z1642⟩,⟨(R Z2635 u52 52),Z5972,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3752,Z6939,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,Z7176,(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),Z5048,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5601 u102 102),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2909 116),Z6354,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4502,Z7416,(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),Z5305,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2128 121),(R (R (R Z5710 u42 42) u102 102) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3197 126),(R Z6566 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z548,(R (R Z4789 u42 42) u106 106),Z7652,Z548⟩,⟨(R u84 Z1434 84),(R (R Z5420 u93 93) u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2429,(R Z5810 u127 127),Z2429,Z2429⟩,⟨Z3528,Z6818,Z3528,Z3528⟩⟩,⟨⟨Z799,Z4945,Z799,Z799⟩,⟨(R u65 Z1689 65),(R Z5515 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6020,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3805,(R Z6995 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4244,Z7222,(R u65 Z70 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5212 u42 42) u106 106),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1925,Z5626,Z1925,Z1925⟩,⟨(R u121 Z2950 121),Z6416,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4562 u42 42) u106 106),Z7467,(R u65 Z415 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5329 u93 93) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2230,(R (R Z5731 u102 102) u127 127),Z2230,Z2230⟩,⟨(R u126 Z3303 126),Z6636,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 Z588 108),(R (R (R Z4816 u42 42) u93 93) u106 106),(R Z7733 u28 28),(R u108 Z588 108)⟩,⟨(R u126 Z1542 126),Z5438,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2497 108),(R Z5842 u127 127),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3613,Z6849,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),(R Z4976 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5537 u93 93) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6114,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3862,Z7055,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4328 u102 102),Z7269,(R u84 Z184 84)⟩,⟨Z1114,Z5239,Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z5650,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6460,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z462 u42 42),Z4624,Z7547,(R Z462 u42 42)⟩,⟨(R Z1362 u28 28),(R Z5351 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2293 108),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3352,Z6737,Z3352,Z3352⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4860 u42 42) u106 106),(R Z7762 u28 28),(R u46 Z656 46)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5466 u42 42) u106 106),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2551 121),Z5863,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3656,Z6901,Z3656,Z3656⟩⟩,⟨⟨(R u84 Z892 84),Z4997,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1805,(R (R Z5558 u93 93) u127 127),Z1805,Z1805⟩,⟨(R u126 Z2807 126),(R Z6194 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3988,Z7086,Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R Z7130 u28 28),(R u65 Z26 65)⟩,⟨(R Z969 u87 87),Z5021,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u116 Z1850 116),(R Z5584 u93 93),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6292,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4414 u93 93),(R Z7354 u28 28),(R Z295 u102 102)⟩,⟨(R u23 Z1184 23),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R Z2079 u102 102),(R Z5686 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3071,Z6532,Z3071,Z3071⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z4737 u93 93),Z7607,(R (R Z518 u3 3) u15 15)⟩,⟨Z1421,Z5390,Z1421,Z1421⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5780 u42 42) u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3443,Z6786,Z3443,Z3443⟩⟩,⟨⟨(R Z704 u110 110),Z4901,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1652,(R Z5502 u127 127),Z1652,Z1652⟩,⟨(R u116 Z2644 116),Z5984,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3763,Z6963,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4116,Z7189,(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5055 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5607 u102 102) u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u116 Z2916 116),(R Z6362 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4516 u42 42) u102 102) u106 106),Z7422,(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z5309 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u44 44),(R (R (R Z5714 u42 42) u102 102) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3203 126),Z6576,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z573,(R Z4799 u93 93),(R Z7689 u28 28),Z573⟩,⟨(R u84 Z1438 84),(R Z5425 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5822 u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3564,Z6832,Z3564,Z3564⟩⟩,⟨⟨Z804,(R Z4955 u102 102),Z804,Z804⟩,⟨(R u65 Z1698 65),(R Z5519 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6046,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3827,Z7011,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4260 u93 93),(R Z7238 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5221 u127 127),Z1076,Z1076⟩,⟨Z1931,(R Z5637 u127 127),Z1931,Z1931⟩,⟨(R u121 Z2954 121),Z6426,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4570 u42 42) u106 106),(R Z7502 u28 28),(R u65 Z424 65)⟩,⟨Z1322,(R Z5336 u93 93),Z1322,Z1322⟩,⟨(R u108 Z2275 108),(R Z5736 u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3315 u127 127),Z6664,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z599,(R Z4823 u93 93),(R Z7738 u28 28),Z599⟩,⟨(R Z1547 u93 93),(R Z5442 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2507,(R Z5849 u127 127),Z2507,Z2507⟩,⟨Z3617,Z6858,Z3617,Z3617⟩⟩,⟨⟨Z859,(R Z4980 u102 102),Z859,Z859⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5542 u42 42) u93 93) u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2751,Z6128,Z2751,Z2751⟩,⟨Z3868,Z7059,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4340,Z7293,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R Z5246 u127 127),Z1124,Z1124⟩,⟨Z2030,(R Z5654 u102 102),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z6484,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z477,(R Z4648 u127 127),Z7572,Z477⟩,⟨(R Z1366 u28 28),Z5356,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2299 46),(R (R Z5764 u42 42) u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3359,Z6743,Z3359,Z3359⟩⟩,⟨⟨Z663,(R (R Z4865 u42 42) u106 106),Z7800,Z663⟩,⟨Z1606,(R (R Z5470 u42 42) u106 106),Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5867 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3665,Z6917,Z3665,Z3665⟩⟩,⟨⟨(R u84 Z901 84),(R Z5003 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1815,(R Z5563 u93 93),Z1815,Z1815⟩,⟨(R Z2821 u102 102),Z6206,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z4002,(R Z7097 u28 28),Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4014,Z7107,(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5010 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1822,(R (R Z5571 u93 93) u127 127),Z1822,Z1822⟩,⟨(R u23 Z2832 23),Z6242,(R u23 Z2832 23),(R u23 Z2832 23)⟩⟩,⟨⟨Z267,Z4362,Z7298,Z267⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5261 u102 102),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5664 u42 42) u106 106),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u57 Z3031 57),Z6500,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z488 u106 106),Z4688,(R Z7588 u28 28),(R Z488 u106 106)⟩,⟨Z1375,(R Z5366 u102 102),Z1375,Z1375⟩,⟨Z2334,(R (R Z5769 u42 42) u106 106),Z2334,Z2334⟩,⟨Z3380,Z6753,Z3380,Z3380⟩⟩,⟨⟨Z683,Z4870,Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5484,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R Z5872 u127 127),Z2596,Z2596⟩,⟨Z3692,(R Z6922 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4078 u102 102),Z7137,(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),Z5036,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 Z1856 116),Z5591,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6310 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4472 u102 102),Z7362,(R u71 Z319 71)⟩,⟨(R u84 Z1219 84),Z5292,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2097 57),(R Z5701 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6544 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R Z540 u79 79),Z4769,Z7620,(R Z540 u79 79)⟩,⟨Z1426,(R Z5407 u127 127),Z1426,Z1426⟩,⟨Z2404,(R (R (R Z5785 u42 42) u106 106) u127 127),Z2404,Z2404⟩,⟨Z3470,(R Z6808 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z4935,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1657,(R Z5508 u127 127),Z1657,Z1657⟩,⟨Z2651,Z5996,Z2651,Z2651⟩,⟨Z3783,Z6977,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4210 u102 102),Z7202,(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),Z5203,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1911,(R (R Z5612 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2928,Z6402,Z2928,Z2928⟩⟩,⟨⟨Z387,(R Z4540 u102 102),(R Z7448 u28 28),Z387⟩,⟨(R u121 Z1271 121),(R (R Z5317 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2219 108),(R Z5720 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3231,Z6600,Z3231,Z3231⟩⟩,⟨⟨Z578,Z4807,Z7697,Z578⟩,⟨(R (R Z1469 u30 30) u61 61),Z5431,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),(R Z5831 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3575,(R Z6840 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z809 u79 79),(R Z4966 u93 93),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1706,(R Z5527 u93 93),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6058,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3835,(R Z7043 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4300,(R Z7250 u28 28),(R (R Z163 u3 3) u8 8)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5229 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5642 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),Z6440,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z436,(R (R Z4584 u42 42) u106 106),(R Z7523 u28 28),Z436⟩,⟨Z1337,(R Z5341 u102 102),Z1337,Z1337⟩,⟨(R u108 Z2286 108),(R Z5750 u102 102),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3327,Z6714,Z3327,Z3327⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4837 u127 127),(R Z7745 u28 28),(R (R Z646 u79 79) u93 93)⟩,⟨Z1560,(R (R (R Z5454 u42 42) u102 102) u106 106),Z1560,Z1560⟩,⟨(R u121 Z2538 121),(R Z5856 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3642,Z6885,Z3642,Z3642⟩⟩,⟨⟨Z882,Z4989,Z882,Z882⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R (R Z5547 u42 42) u93 93) u106 106),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2766,Z6172,Z2766,Z2766⟩,⟨Z3883,Z7073,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R Z7118 u28 28),(R u65 Z19 65)⟩,⟨Z915,(R (R Z5014 u42 42) u106 106),Z915,Z915⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5577 u93 93),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u23 Z2840 23),Z6252,(R u23 Z2840 23),(R u23 Z2840 23)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R (R (R Z4384 u42 42) u93 93) u106 106),Z7320,(R (R Z271 u5 5) u8 8)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5269 u42 42) u106 106),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2061,(R (R Z5668 u42 42) u106 106),Z2061,Z2061⟩,⟨(R u121 Z3046 121),Z6510,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z492 u106 106),Z4704,(R Z7592 u28 28),(R Z492 u106 106)⟩,⟨Z1386,(R (R Z5375 u42 42) u106 106),Z1386,Z1386⟩,⟨(R Z2344 u110 110),(R (R (R Z5773 u42 42) u106 106) u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3422,Z6759,Z3422,Z3422⟩⟩,⟨⟨Z690,(R Z4882 u127 127),Z690,Z690⟩,⟨Z1637,Z5491,Z1637,Z1637⟩,⟨Z2613,Z5962,Z2613,Z2613⟩,⟨Z3716,Z6934,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,Z4092,Z7153,Z35⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5041 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1860 116),(R (R (R Z5598 u42 42) u102 102) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2905 116),Z6328,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4490,Z7412,(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1223,Z5301,Z1223,Z1223⟩,⟨(R u121 Z2123 121),(R Z5707 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6552 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4782,(R Z7646 u28 28),(R Z545 u79 79)⟩,⟨(R u84 Z1431 84),(R Z5416 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2425 u15 15) u39 39),Z5789,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3489,Z6812,Z3489,Z3489⟩⟩,⟨⟨Z796,Z4940,Z796,Z796⟩,⟨(R u1 Z1666 1),(R Z5512 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z6008,Z2665,Z2665⟩,⟨Z3789,(R Z6992 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4226,(R Z7217 u28 28),(R u65 Z67 65)⟩,⟨Z1032,(R Z5208 u93 93),Z1032,Z1032⟩,⟨(R Z1921 u102 102),(R (R (R Z5616 u42 42) u106 106) u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2946 57),(R Z6410 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4554 u42 42) u106 106),Z7461,(R u1 Z398 1)⟩,⟨Z1288,Z5325,Z1288,Z1288⟩,⟨(R u108 Z2223 108),(R Z5727 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6626,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z583,(R Z4812 u127 127),Z7707,Z583⟩,⟨(R Z1473 u61 61),Z5435,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2486 108),(R Z5836 u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3593,(R Z6845 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z843 65),(R Z4972 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,(R (R Z5533 u93 93) u102 102),Z1741,Z1741⟩,⟨Z2719,Z6080,Z2719,Z2719⟩,⟨Z3859,Z7048,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4316 u93 93),Z7258,(R u84 Z179 84)⟩,⟨Z1107,(R (R Z5234 u93 93) u127 127),Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R Z5646 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z6452,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z452,Z4610,Z7538,Z452⟩,⟨Z1341,Z5348,Z1341,Z1341⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R Z5757 u42 42) u106 106),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3339,Z6720,Z3339,Z3339⟩⟩,⟨⟨Z652,(R Z4848 u127 127),(R Z7753 u28 28),Z652⟩,⟨(R u23 Z1568 23),(R (R Z5463 u102 102) u127 127),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u121 Z2547 121),Z5860,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z6890,Z3649,Z3649⟩⟩,⟨⟨(R Z887 u20 20),Z4994,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1793,(R Z5551 u93 93),Z1793,Z1793⟩,⟨Z2771,Z6188,Z2771,Z2771⟩,⟨Z3976,Z7083,Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,Z7123,(R u65 Z23 65)⟩,⟨(R u84 Z945 84),(R (R Z5018 u42 42) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1847 116),(R Z5581 u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2863,Z6272,Z2863,Z2863⟩⟩,⟨⟨Z287,(R Z4406 u93 93),Z7332,Z287⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5273 u42 42) u106 106),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2076,Z5675,Z2076,Z2076⟩,⟨(R u121 Z3059 121),Z6522,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z503,Z4724,Z7598,Z503⟩,⟨Z1391,(R (R Z5379 u42 42) u106 106),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5777 u42 42) u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3430,Z6782,Z3430,Z3430⟩⟩,⟨⟨(R Z701 u110 110),Z4896,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1646,(R Z5498 u127 127),Z1646,Z1646⟩,⟨(R Z2637 u52 52),Z5976,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3753,(R Z6949 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4108,Z7180,(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5050 u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1871,(R Z5603 u102 102),Z1871,Z1871⟩,⟨(R u116 Z2910 116),Z6356,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4506,Z7417,(R u71 Z364 71)⟩,⟨Z1228,(R Z5306 u127 127),Z1228,Z1228⟩,⟨(R Z2131 u106 106),(R (R (R Z5711 u42 42) u102 102) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3199 126),(R Z6568 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z551,Z4794,Z7654,Z551⟩,⟨(R u84 Z1435 84),(R (R (R Z5421 u42 42) u93 93) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2432,Z5817,Z2432,Z2432⟩,⟨Z3530,(R Z6829 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z800,(R Z4951 u127 127),Z800,Z800⟩,⟨(R u65 Z1692 65),(R Z5516 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2697 116),Z6026,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3806,(R Z6996 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4246,(R Z7228 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1073 u87 87) u93 93),Z5217,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u46 Z1926 46),Z5629,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2951 121),Z6418,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4564 u42 42) u106 106),Z7469,(R u65 Z418 65)⟩,⟨Z1317,(R (R (R Z5330 u42 42) u93 93) u106 106),Z1317,Z1317⟩,⟨Z2241,(R Z5732 u102 102),Z2241,Z2241⟩,⟨(R u126 Z3304 126),Z6642,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4818 u93 93),(R Z7734 u28 28),(R u108 Z590 108)⟩,⟨(R u126 Z1544 126),Z5439,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2498 108),Z5844,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3614,Z6851,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z853 65),(R Z4977 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u102 102),(R (R Z5538 u93 93) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6118,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3863,Z7056,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4330 u42 42) u106 106),Z7271,Z185⟩,⟨Z1115,Z5241,Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R Z5651 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6468,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z467,Z4632,Z7549,Z467⟩,⟨(R Z1363 u28 28),(R Z5352 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z5761 u42 42) u106 106),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3353,(R Z6738 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z657,(R (R Z4862 u42 42) u106 106),Z7769,Z657⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R Z5467 u42 42) u106 106),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2556,Z5864,Z2556,Z2556⟩,⟨Z3658,(R Z6907 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u84 Z894 84),Z5000,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1808,(R Z5559 u93 93),Z1808,Z1808⟩,⟨(R u126 Z2809 126),(R Z6196 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3990,Z7088,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,(R Z7131 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),Z5023,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1851,(R (R Z5585 u93 93) u127 127),Z1851,Z1851⟩,⟨(R (R Z2876 u87 87) u127 127),Z6298,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4416 u93 93),(R Z7355 u28 28),(R Z296 u102 102)⟩,⟨(R u23 Z1186 23),Z5285,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R Z2080 u102 102),Z5694,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6534 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4738,Z7609,(R (R Z519 u3 3) u15 15)⟩,⟨(R u84 Z1422 84),Z5391,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5781 u42 42) u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3445,Z6788,Z3445,Z3445⟩⟩,⟨⟨Z758,(R Z4903 u127 127),Z758,Z758⟩,⟨Z1653,Z5504,Z1653,Z1653⟩,⟨(R u116 Z2645 116),Z5986,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3775,Z6964,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4120 u127 127),Z7191,(R u1 Z43 1)⟩,⟨(R u84 Z1013 84),(R Z5194 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z5608 u42 42) u106 106),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2920,(R Z6364 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z368 71),(R Z4518 u102 102),(R Z7444 u28 28),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),Z5310,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u44 44),(R (R (R Z5715 u42 42) u102 102) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3204 126),Z6580,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z574,Z4800,(R Z7690 u28 28),Z574⟩,⟨(R u84 Z1440 84),(R Z5426 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5824,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3566,Z6833,Z3566,Z3566⟩⟩,⟨⟨(R Z805 u79 79),(R (R Z4956 u42 42) u106 106),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u65 Z1700 65),(R (R Z5520 u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6048,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3828,Z7037,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4274 u42 42) u106 106),Z7241,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5222 u93 93),Z1077,Z1077⟩,⟨(R u46 Z1933 46),Z5638,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2955 121),Z6428,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4574 u42 42) u106 106),Z7503,(R u65 Z427 65)⟩,⟨Z1326,(R Z5337 u93 93),Z1326,Z1326⟩,⟨(R u108 Z2276 108),(R (R Z5737 u102 102) u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3317,Z6672,Z3317,Z3317⟩⟩,⟨⟨Z609,(R Z4824 u93 93),(R Z7740 u28 28),Z609⟩,⟨Z1553,(R Z5443 u102 102),Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z5851 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z6860,Z3619,Z3619⟩⟩,⟨⟨Z864,(R (R Z4981 u42 42) u106 106),Z864,Z864⟩,⟨Z1765,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1765,Z1765⟩,⟨Z2755,(R Z6130 u28 28),Z2755,Z2755⟩,⟨Z3875,Z7068,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4346,Z7294,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R (R Z5248 u42 42) u106 106),Z1125,Z1125⟩,⟨Z2041,(R Z5655 u102 102),Z2041,Z2041⟩,⟨(R u57 Z3021 57),Z6492,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z478,Z4662,(R Z7578 u28 28),Z478⟩,⟨Z1368,Z5358,Z1368,Z1368⟩,⟨(R u46 Z2300 46),(R (R Z5765 u42 42) u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3372,Z6748,Z3372,Z3372⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4866 u42 42) u106 106),Z7809,(R u46 Z665 46)⟩,⟨Z1614,(R (R Z5471 u42 42) u106 106),Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5868 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3670,Z6918,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z902 84),(R Z5006 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1816,(R (R Z5565 u93 93) u127 127),Z1816,Z1816⟩,⟨Z2825,Z6214,Z2825,Z2825⟩,⟨(R Z4006 u102 102),Z7099,(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37610 ok37610)
