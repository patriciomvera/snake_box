import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s44202 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227907) (lf 155655) (lf 155655)) (node (lf 87421577519247) (lf 98966515908636) (lf 87421577519247) (lf 87421577519247)) (node (lf 3825639449) (lf 16577331248) (lf 3825639449) (lf 3825639449)) (node (lf 1761431) (lf 114359544709146) (lf 1761431) (lf 1761431))) (node (node (lf 900812294652502148) (lf 3424553) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 125906229502117) (lf 138551351017536) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971869) (lf 81372987424776) (lf 139100905971869) (lf 139100905971869)) (node (lf 106993846205060452603936802) (lf 8117504248913009967172) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 7822122132367603810436) (lf 3473751) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094042157) (lf 954857685445673004) (lf 4094042157) (lf 4094042157)) (node (lf 55531042054213) (lf 7674566187574735667212) (lf 55531042054213) (lf 55531042054213)) (lf 140203773452463)) (node (node (lf 1286173) (lf 10201096216) (lf 1286173) (lf 1286173)) (node (lf 132504104607917) (lf 9530433550) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731143) (lf 8781587005880947834894) (lf 7449731143) (lf 7449731143)) (lf 974935))) (node (node (node (lf 1597579) (lf 3178765) (lf 1597579) (lf 1597579)) (node (lf 53330676293657) (lf 10604183582) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228358203) (lf 13153894451) (lf 4228358203) (lf 4228358203)) (node (lf 8255135771) (lf 990879885126320160) (lf 8255135771) (lf 8255135771))) (node (node (lf 1215997190170861574) (lf 3424565) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 15503515811) (lf 6641584554839210524696) (lf 15503515811) (lf 15503515811)) (node (lf 8523341855) (lf 90169080578056) (lf 8523341855) (lf 8523341855)) (lf 15369543845)) (node (node (lf 14429642899) (lf 3375461) (lf 14429642899) (lf 14429642899)) (node (lf 103365905588364) (lf 806225706286743560) (lf 103365905588364) (lf 103365905588364)) (node (lf 98531217821732469624815622) (lf 8117414146134136815628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194289)) (node (node (lf 51131384602653) (lf 14228676692) (lf 51131384602653) (lf 51131384602653)) (node (lf 1482805) (lf 9932529684) (lf 1482805) (lf 1482805)) (node (lf 1513271053890756686) (lf 87970862596116) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17114833147))) (node (node (node (lf 1006706695) (lf 3178773) (lf 1006706695) (lf 1006706695)) (node (lf 1335331) (lf 11543511084) (lf 1335331) (lf 1335331)) (node (lf 33539064504365) (lf 990906279244038224) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 936838887815823396) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1812127763) (lf 3440961) (lf 1812127763) (lf 1812127763)) (node (lf 97318121824421) (lf 9371720694350722990108) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738221944865) (lf 8781587002582412951560) (lf 35738221944865) (lf 35738221944865)) (lf 16175112393)) (node (node (lf 10268893333) (lf 3457393) (lf 10268893333) (lf 10268893333)) (node (lf 97318524477583) (lf 12013600776) (lf 97318524477583) (lf 97318524477583)) (node (lf 647235) (lf 7231790287708884205582) (lf 647235) (lf 647235)) (lf 2007267)) (node (node (lf 103914654638229) (lf 878300893853155356) (lf 103914654638229) (lf 103914654638229)) (node (lf 134702859460757) (lf 16577151002) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 990873288056553492) (lf 14430134419) (lf 14430134419)) (lf 16980598973))) (node (node (node (lf 40134926082057) (lf 3293467) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528357437477) (lf 131953475846196) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187757) (lf 16577839214) (lf 106115557187757) (lf 106115557187757)) (node (lf 1135028616360984732) (lf 114361021104176) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 46731190542357) (lf 3260747) (lf 46731190542357) (lf 46731190542357)) (node (lf 6789194545579406164104) (lf 1026906485001322524) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953559225) (lf 7674512144379207122956) (lf 12953559225) (lf 12953559225)) (lf 16040943843)) (node (node (lf 17044376608787) (lf 3473785) (lf 17044376608787) (lf 17044376608787)) (node (lf 35737416622121) (lf 936847138179645452) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925315) (lf 8117306060842591354894) (lf 1925315) (lf 1925315)) (lf 8389566549)) (node (node (lf 18144022454295) (lf 1026927929504596020) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564857) (lf 1112519960582537248) (lf 1564857) (lf 1564857)) (node (lf 117112149942421) (lf 7231916395095520575514) (lf 117112149942421) (lf 117112149942421)) (lf 17114718399)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 12819095707) (lf 116558702215196) (lf 12819095707) (lf 12819095707)) (node (lf 8120705081) (lf 135802303070268) (lf 8120705081) (lf 8120705081)) (node (lf 14295834777) (lf 7674584212968361459744) (lf 14295834777) (lf 14295834777))) (node (node (lf 1155085) (lf 3162411) (lf 1155085) (lf 1155085)) (node (lf 8412490009117514285188) (lf 131954818023496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401632412) (lf 84671522357256) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772442787) (lf 8781641078763290329156) (lf 15772442787) (lf 15772442787))) (node (node (lf 7822230220957885309060) (lf 3490139) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094009357) (lf 1144008871808598060) (lf 4094009357) (lf 4094009357)) (node (lf 125908377215173) (lf 7231862344203410636812) (lf 125908377215173) (lf 125908377215173)) (lf 9372026984762097385646)) (node (node (lf 51129505521691) (lf 13087522846) (lf 51129505521691) (lf 51129505521691)) (node (lf 1080969475564880044) (lf 738671706172063764) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16040730831) (lf 5903651739295679725588) (lf 16040730831) (lf 16040730831)) (lf 206716307161204))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756967207516225564) (lf 98967321215016) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 94905178124558541550665754) (lf 1071964475467087940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846135515) (lf 114359947362336) (lf 16846135515) (lf 16846135515))) (node (node (lf 9961593105864873598982) (lf 3424567) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8486285992611741450374) (lf 7822176177757792567324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 8781442887394336833544) (lf 17114341567) (lf 17114341567)) (lf 61029808365639)) (node (node (lf 1253401) (lf 3506533) (lf 1253401) (lf 1253401)) (node (lf 3288719399) (lf 720650710592782344) (lf 3288719399) (lf 3288719399)) (node (lf 40136939708425) (lf 107761535320076) (lf 40136939708425) (lf 40136939708425)) (lf 16174948529)) (node (node (lf 51131384569869) (lf 15302418532) (lf 51131384569869) (lf 51131384569869)) (node (lf 64325524299797) (lf 1071955127537877012) (lf 64325524299797) (lf 64325524299797)) (node (lf 1080978823360118984) (lf 90169885884436) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114816747))) (node (node (node (lf 1543626759) (lf 3293461) (lf 1543626759) (lf 1543626759)) (node (lf 319523) (lf 138550008840236) (lf 319523) (lf 319523)) (node (lf 35738221977645) (lf 13960110160) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839366271999406669852) (lf 120957285662756) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 10403094675) (lf 3195205) (lf 10403094675) (lf 10403094675)) (node (lf 11879653543) (lf 6862999529118679597084) (lf 11879653543) (lf 11879653543)) (node (lf 11806208975238779568160) (lf 5903597691702104670220) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 131956832239816)) (node (node (lf 88520954912905) (lf 3391859) (lf 88520954912905) (lf 88520954912905)) (node (lf 131403519221903) (lf 806225706555179020) (lf 131403519221903) (lf 131403519221903)) (node (lf 876611) (lf 6493947546356924235790) (lf 876611) (lf 876611)) (lf 2023651)) (node (node (lf 121508719763613) (lf 1035935127148740636) (lf 121508719763613) (lf 121508719763613)) (node (lf 9002857885867424759956) (lf 1112496870838009888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 114359142055956) (lf 46734814781461) (lf 46734814781461)) (lf 16980353213))) (node (node (node (lf 9740205152083657170950) (lf 3211553) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10773348923201055662114) (lf 116560715481146) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 103916399665309) (lf 7674476113383164837896) (lf 103916399665309) (lf 103916399665309)) (node (lf 139652608213150) (lf 8117450201319434911804) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 10182981059645553156114) (lf 3211601) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3959791651) (lf 1134992876326813724) (lf 3959791651) (lf 3959791651)) (node (lf 106115288670369) (lf 5903651734897633214476) (lf 106115288670369) (lf 106115288670369)) (lf 62129856929895)) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (node (lf 62125695672361) (lf 990890333708189708) (lf 62125695672361) (lf 62125695672361)) (node (lf 8634058124478226382986) (lf 7231970431693979353102) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 112434676557187076642734132)) (node (node (lf 34636831121423) (lf 1135032463510175844) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564851) (lf 936838887815667748) (lf 1564851) (lf 1564851)) (node (lf 16443416773) (lf 846761397039104026) (lf 16443416773) (lf 16443416773)) (lf 17114718399)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 10469965852) (lf 1318945) (lf 1318945)) (node (lf 12953526453) (lf 12616958003) (lf 12953526453) (lf 12953526453)) (node (lf 117661972889752) (lf 846764695573987360) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 147337511141389) (lf 3309867) (lf 147337511141389) (lf 147337511141389)) (node (lf 3154452519) (lf 131955757547606) (lf 3154452519) (lf 3154452519)) (node (lf 4362592303) (lf 7231844327605877866504) (lf 4362592303) (lf 4362592303)) (node (lf 64328208785445) (lf 1071971067906097222) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 2080563219) (lf 3293533) (lf 2080563219) (lf 2080563219)) (node (lf 33538124849165) (lf 1026937269984690260) (lf 33538124849165) (lf 33538124849165)) (node (lf 7822338331541218279556) (lf 90169349013516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 202317723713616)) (node (node (lf 33537051025421) (lf 13087653934) (lf 33537051025421) (lf 33537051025421)) (node (lf 434227) (lf 846775146168942612) (lf 434227) (lf 434227)) (node (lf 16040714383) (lf 7674539170375017906196) (lf 16040714383) (lf 16040714383)) (lf 8523849851))) (node (node (node (lf 13221568645) (lf 3244303) (lf 13221568645) (lf 13221568645)) (node (lf 106113677910169) (lf 11275075624) (lf 106113677910169) (lf 106113677910169)) (node (lf 1126004373065261234) (lf 114357195898950) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1794203) (lf 130852622024736) (lf 1794203) (lf 1794203))) (node (node (lf 927828394254614662) (lf 3522875) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 26940786663433) (lf 6641602571436743295004) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819226783) (lf 8117450172732132589576) (lf 12819226783) (lf 12819226783)) (lf 16040911075)) (node (node (lf 31337759285257) (lf 3424615) (lf 31337759285257) (lf 31337759285257)) (node (lf 26941189316623) (lf 1112496869227397128) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 9395814412) (lf 14027399365) (lf 14027399365)) (lf 958515)) (node (node (lf 121506840682651) (lf 16913031292) (lf 121506840682651) (lf 121506840682651)) (node (lf 93091568025198314593337364) (lf 84667093377050) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 846758098504220692) (lf 5839167571) (lf 5839167571)) (lf 9372081034554964132026))) (node (node (node (lf 9597689991) (lf 3424537) (lf 9597689991) (lf 9597689991)) (node (lf 15235080355) (lf 105564793733166) (lf 15235080355) (lf 15235080355)) (node (lf 68723570810925) (lf 1112519963803762768) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053717709) (lf 103365904662576) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 7748434236364146507923) (lf 3342661) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879653541) (lf 837755300651417628) (lf 11879653541) (lf 11879653541)) (node (lf 106115691421873) (lf 78074720927756) (lf 106115691421873) (lf 106115691421873)) (lf 131956832010408)) (node (node (lf 10268876937) (lf 3539315) (lf 10268876937) (lf 10268876937)) (node (lf 1071961176731410598) (lf 1112479277309526028) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1679555) (lf 8781343811501069385742) (lf 1679555) (lf 1679555)) (lf 1859763)) (node (node (lf 121508719730829) (lf 878296496611885096) (lf 121508719730829) (lf 121508719730829)) (node (lf 466983) (lf 1112503467907874848) (lf 466983) (lf 466983)) (node (lf 64327135043605) (lf 720660607472500762) (lf 64327135043605) (lf 64327135043605)) (lf 1720444884832141422))) (node (node (node (lf 92919001325701) (lf 3326241) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119098552483) (lf 138550948364346) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557138605) (lf 7231763262812585050120) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332555735073) (lf 990895278289109052) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (node (lf 7181131811) (lf 954849990474891294) (lf 7181131811) (lf 7181131811)) (node (lf 7121298999747529801888) (lf 693631313126834188) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 69826572574767)) (node (node (lf 10404369013426366930962) (lf 3441021) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11216124826914795126824) (lf 12013633548) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832738501) (lf 8117450176030667472910) (lf 14832738501) (lf 14832738501)) (lf 16443547861)) (node (node (lf 88521357615247) (lf 94568200896536) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564823) (lf 11006271524) (lf 1564823) (lf 1564823)) (node (lf 121510330671253) (lf 8117450182627737239578) (lf 121510330671253) (lf 121510330671253)) (lf 16980517057)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 53328528793625) (lf 94568603549726) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526425) (lf 107764152582212) (lf 12953526425) (lf 12953526425)) (node (lf 6241869907) (lf 8117450185926272122912) (lf 6241869907) (lf 6241869907))) (node (node (lf 918828891447050372) (lf 3244337) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745435815) (lf 16912449632) (lf 11745435815) (lf 11745435815)) (node (lf 4228341791) (lf 8781370829800298774536) (lf 4228341791) (lf 4228341791)) (node (lf 15369789605) (lf 8781641085360360095824) (lf 15369789605) (lf 15369789605))) (node (node (lf 10671562903) (lf 3490145) (lf 10671562903) (lf 10671562903)) (node (lf 103915460010125) (lf 2023475) (lf 103915460010125) (lf 103915460010125)) (node (lf 56630687899719) (lf 8117360102938608271372) (lf 56630687899719) (lf 56630687899719)) (lf 1974511)) (node (node (lf 33537319477269) (lf 13087752250) (lf 33537319477269) (lf 33537319477269)) (node (lf 1482931) (lf 936830091722645524) (lf 1482931) (lf 1482931)) (node (lf 62128917192777) (lf 6936696429023057936404) (lf 62128917192777) (lf 62128917192777)) (lf 8523833435))) (node (node (node (lf 11074183301) (lf 3358995) (lf 11074183301) (lf 11074183301)) (node (lf 864779649745649816) (lf 102266124582956) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1548349) (lf 1466438) (lf 1548349) (lf 1548349)) (node (lf 53332555817045) (lf 8117414159328276348964) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 1204243) (lf 3277117) (lf 1204243) (lf 1204243)) (node (lf 31339370061833) (lf 774704904257503260) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356260913) (lf 9127378952) (lf 35738356260913) (lf 35738356260913)) (lf 15504023753)) (node (node (lf 10330428896601853558792) (lf 3211631) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228243471) (lf 1112503466297262088) (lf 4228243471) (lf 4228243471)) (node (lf 1712329) (lf 8781587004781436207116) (lf 1712329) (lf 1712329)) (lf 679987)) (node (node (lf 103914386186381) (lf 878294296783290396) (lf 103914386186381) (lf 103914386186381)) (node (lf 101716973625493) (lf 936847139119169562) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151123) (lf 8117450179329202356244) (lf 5839151123) (lf 5839151123)) (lf 1711436586065756220))) (node (node (node (lf 11208351879) (lf 3162395) (lf 11208351879) (lf 11208351879)) (node (lf 29139809902627) (lf 102266661453876) (lf 29139809902627) (lf 29139809902627)) (node (lf 95509714830349899919622172) (lf 16577691740) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 995415378645057692) (lf 8781532981377116962864) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 46730922074131) (lf 3342663) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716705222793) (lf 9298113862040845713436) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953575601) (lf 6051198665889813790732) (lf 12953575601) (lf 12953575601)) (lf 8255299691)) (node (node (lf 12416458905) (lf 3375481) (lf 12416458905) (lf 12416458905)) (node (lf 1071961176664227982) (lf 882803942651101196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695939) (lf 8117288046444081840142) (lf 1695939) (lf 1695939)) (lf 8121131109)) (node (node (lf 8117414157133615939724) (lf 878304193461829676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 319511) (lf 10738393120) (lf 319511) (lf 319511)) (node (lf 14295916741) (lf 8781370839695903424538) (lf 14295916741) (lf 14295916741)) (lf 14093884496544902529086))) (node (node (node (lf 900803497552822404) (lf 3260709) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 99517413531813) (lf 125357211287616) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472877) (lf 6493920521460625080328) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913040483) (lf 120958896275516) (lf 6913040483) (lf 6913040483))) (node (node (lf 117108257235077) (lf 3490133) (lf 117108257235077) (lf 117108257235077)) (node (lf 1342130966965354530) (lf 9298113868637915480104) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1614019) (lf 8781343810401557757964) (lf 1614019) (lf 1614019)) (lf 110620845065368920025317422)) (node (node (lf 8043492070650799079562) (lf 3408255) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106114751783085) (lf 1112477078420455438) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 9530032142) (lf 1695823) (lf 1695823)) (lf 2023543)) (node (node (lf 10805829783) (lf 109961363914776) (lf 10805829783) (lf 10805829783)) (node (lf 9076653869361316282518) (lf 96761721282608) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1761367) (lf 990876586591436826) (lf 1761367) (lf 1761367)) (lf 17047617728))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 10671579287) (lf 102265050841116) (lf 10671579287) (lf 10671579287)) (node (lf 8120639541) (lf 882808893070671932) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 120956614574106) (lf 14430150857) (lf 14430150857))) (node (node (lf 1155211) (lf 3457321) (lf 1155211) (lf 1155211)) (node (lf 125906229436549) (lf 139650862661696) (lf 125906229436549) (lf 125906229436549)) (node (lf 139100905906333) (lf 6051225685288554807304) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 114362363281476) (lf 15504023779) (lf 15504023779))) (node (node (lf 7822230220957885309074) (lf 3490135) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3288702989) (lf 9298113870836938735660) (lf 3288702989) (lf 3288702989)) (node (lf 1459212463588810818) (lf 8117288045344570212364) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 9372026984762366017742)) (node (node (lf 18143888236565) (lf 13087473688) (lf 18143888236565) (lf 18143888236565)) (node (lf 864788446912544936) (lf 16577052686) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5302181903) (lf 120955809267726) (lf 5302181903) (lf 5302181903)) (lf 2089207))) (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 10625612834976808796184) (lf 138549069316126) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4094124059) (lf 13154803780) (lf 4094124059) (lf 4094124059)) (node (lf 12765696388745191374874) (lf 10737991712) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 1216014782356905990) (lf 3522869) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11745419399) (lf 6641602569237720039448) (lf 11745419399) (lf 11745419399)) (node (lf 12953575611) (lf 7674638242969750470664) (lf 12953575611) (lf 12953575611)) (lf 134705543946405)) (node (node (lf 14429708439) (lf 3391845) (lf 14429708439) (lf 14429708439)) (node (lf 103365704188044) (lf 666607519627640840) (lf 103365704188044) (lf 103365704188044)) (node (lf 98531217821735768159698950) (lf 103363488743436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507191877809)) (node (node (lf 33537050976269) (lf 14362894422) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538930286629) (lf 12013699092) (lf 33538930286629) (lf 33538930286629)) (node (lf 1513271053890756680) (lf 8781370836397368541204) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16980599019))) (node (node (node (lf 1543577607) (lf 3195157) (lf 1543577607) (lf 1543577607)) (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 990906275217506384) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 11006427172) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 5570256915) (lf 3522881) (lf 5570256915) (lf 5570256915)) (node (lf 92919941079177) (lf 783712103512260636) (lf 92919941079177) (lf 92919941079177)) (node (lf 35737953509409) (lf 120955406614536) (lf 35737953509409) (lf 35737953509409)) (lf 16175112361)) (node (node (lf 88520954929289) (lf 3482023) (lf 88520954929289) (lf 88520954929289)) (node (lf 131403519221927) (lf 9127780360) (lf 131403519221927) (lf 131403519221927)) (node (lf 745551) (lf 666610814874189838) (lf 745551) (lf 745551)) (lf 2007251)) (node (node (lf 121506840682645) (lf 954848892238331932) (lf 121506840682645) (lf 121506840682645)) (node (lf 134702322458773) (lf 806234503990509600) (lf 134702322458773) (lf 134702322458773)) (node (lf 8043744303020015894674) (lf 9932685332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139105067049149))) (node (node (node (lf 1188972293469052934) (lf 3326235) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 55528894308389) (lf 138550545711156) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187741) (lf 5239505895649074839560) (lf 106115557187741) (lf 106115557187741)) (node (lf 17114521759) (lf 120958090969136) (lf 17114521759) (lf 17114521759))) (node (node (lf 46732801155093) (lf 3293515) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154485283) (lf 9298185919634883772444) (lf 3154485283) (lf 3154485283)) (node (lf 106115557105825) (lf 8117234002149041668108) (lf 106115557105825) (lf 106115557105825)) (lf 16846282987)) (node (node (lf 32437673631771) (lf 3506553) (lf 32437673631771) (lf 32437673631771)) (node (lf 62125695688745) (lf 936825696293617676) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925339) (lf 90169483231246) (lf 1925339) (lf 1925339)) (lf 8389566517)) (node (node (lf 18144022454287) (lf 107214464286772) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515687) (lf 846766893926080548) (lf 1515687) (lf 1515687)) (node (lf 14832804037) (lf 96767358402586) (lf 14832804037) (lf 14832804037)) (lf 2089151)))) (node (node (node (node (lf 1161964990027153414) (lf 3326211) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 10671546511) (lf 10469769244) (lf 10671546511) (lf 10671546511)) (node (lf 3825541145) (lf 936852081955274803) (lf 3825541145) (lf 3825541145)) (node (lf 14363033800) (lf 90170691190816) (lf 14363033800) (lf 14363033800))) (node (node (lf 17985404941) (lf 3195179) (lf 17985404941) (lf 17985404941)) (node (lf 8412526037914533249156) (lf 14227865684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298010295745849426076) (lf 8781343808202534502408) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8634112179769926238370) (lf 130855037943876) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1677910035) (lf 3178845) (lf 1677910035) (lf 1677910035)) (node (lf 33538393350181) (lf 837768493180338228) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377247941) (lf 738667309400621068) (lf 125908377247941) (lf 125908377247941)) (lf 9372022478413690945710)) (node (node (lf 15944730714125) (lf 13087604776) (lf 15944730714125) (lf 15944730714125)) (node (lf 1080969475564880040) (lf 738671710735466516) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14027448463) (lf 6493947549655459119124) (lf 14027448463) (lf 14027448463)) (lf 1693419988264583224))) (node (node (node (lf 9463472261) (lf 3326221) (lf 9463472261) (lf 9463472261)) (node (lf 10625756967207516225560) (lf 102265856147496) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 105016045559963) (lf 1112519962998456388) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853147) (lf 8781587015776552484896) (lf 14832853147) (lf 14832853147))) (node (node (lf 96217938911367) (lf 3506487) (lf 96217938911367) (lf 96217938911367)) (node (lf 1384489) (lf 756690505747988508) (lf 1384489) (lf 1384489)) (node (lf 12819325103) (lf 7231970428395444469768) (lf 12819325103) (lf 12819325103)) (lf 61029808136231)) (node (node (lf 13745439023113) (lf 3539301) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228259887) (lf 806234502379896840) (lf 4228259887) (lf 4228259887)) (node (lf 44535120453641) (lf 8781532961585907662860) (lf 44535120453641) (lf 44535120453641)) (lf 1007733)) (node (node (lf 88521223397525) (lf 15436636262) (lf 88521223397525) (lf 88521223397525)) (node (lf 64324987297813) (lf 806234503587856410) (lf 64324987297813) (lf 64324987297813)) (node (lf 131955422773452) (lf 8117360107336654782484) (lf 131955422773452) (lf 131955422773452)) (lf 17114816731))) (node (node (node (lf 4764852231) (lf 3326229) (lf 4764852231) (lf 4764852231)) (node (lf 811043) (lf 139649520484396) (lf 811043) (lf 811043)) (node (lf 35738221977629) (lf 13959618640) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441861148) (lf 8781641061171104284708) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 14161191059) (lf 3227973) (lf 14161191059) (lf 14161191059)) (node (lf 11342766217) (lf 7379508363183486566428) (lf 11342766217) (lf 11342766217)) (node (lf 11806208975238779502624) (lf 7231763265011608305676) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 131956832239784)) (node (node (lf 101715631349909) (lf 3424627) (lf 101715631349909) (lf 101715631349909)) (node (lf 131403384938639) (lf 806229005090111500) (lf 131403384938639) (lf 131403384938639)) (node (lf 876635) (lf 7231817309306648477710) (lf 876635) (lf 876635)) (lf 2056419)) (node (node (lf 103914386137229) (lf 85771236081692) (lf 103914386137229) (lf 103914386137229)) (node (lf 9002839869819446395028) (lf 87965628260384) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327672045637) (lf 120956211920916) (lf 64327672045637) (lf 64327672045637)) (lf 139104664395965))) (node (node (node (lf 1188989886728962057) (lf 3244321) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 10773348927599102173218) (lf 12483035194) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 103916399599773) (lf 76974940848136) (lf 103916399599773) (lf 103916399599773)) (node (lf 139652608147614) (lf 107764756545596) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 10182981059645553180693) (lf 3244369) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 7181017123) (lf 1144000075715772444) (lf 7181017123) (lf 7181017123)) (node (lf 12953526449) (lf 6493947545257412608012) (lf 12953526449) (lf 12953526449)) (lf 62129856929839)) (node (node (lf 10404224882845128286226) (lf 3375485) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 62126769446957) (lf 990868891822161932) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432133) (lf 846754799969337358) (lf 14027432133) (lf 14027432133)) (lf 16980549861)) (node (node (lf 10551816850933027127318) (lf 138551552344184) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1466535) (lf 936847139790258212) (lf 1466535) (lf 1466535)) (node (lf 14295802005) (lf 8117414153830718210074) (lf 14295802005) (lf 14295802005)) (lf 17114833137)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 18144022470681) (lf 138548935098396) (lf 18144022470681) (lf 18144022470681)) (node (lf 12416622761) (lf 12617932860) (lf 12416622761) (lf 12416622761)) (node (lf 14362935448) (lf 8117414157129253093408) (lf 14362935448) (lf 14362935448))) (node (node (lf 112711552966797) (lf 3326251) (lf 112711552966797) (lf 112711552966797)) (node (lf 6912548903) (lf 15435874400) (lf 6912548903) (lf 6912548903)) (node (lf 4362592287) (lf 720650711867850760) (lf 4362592287) (lf 4362592287)) (node (lf 1603345245797105732) (lf 14764703814) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 5838659603) (lf 3342685) (lf 5838659603) (lf 5838659603)) (node (lf 103915728511141) (lf 9298185950421209350228) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412634141899923931268) (lf 7231916387398939181068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 202317723713584)) (node (node (lf 51129237069837) (lf 12080734260) (lf 51129237069837) (lf 51129237069837)) (node (lf 483379) (lf 882803943187972116) (lf 483379) (lf 483379)) (node (lf 1712209) (lf 8117261028144852451348) (lf 1712209) (lf 1712209)) (lf 8389615723))) (node (node (node (lf 10000375941) (lf 3260687) (lf 10000375941) (lf 10000375941)) (node (lf 106113677893785) (lf 131952670539816) (lf 106113677893785) (lf 106113677893785)) (node (lf 9224227824150620029082) (lf 135803645329478) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 7674638258362913259556) (lf 14698569883) (lf 14698569883))) (node (node (lf 927837190347636870) (lf 3178813) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339370061861) (lf 6862963500321660567580) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114325167) (lf 107761266884616) (lf 17114325167) (lf 17114325167)) (lf 16040911015)) (node (node (lf 31338296188937) (lf 3457383) (lf 31338296188937) (lf 31338296188937)) (node (lf 61026184060943) (lf 74771488727048) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646789) (lf 1071933684510670860) (lf 1646789) (lf 1646789)) (lf 1007715)) (node (node (lf 86322065875085) (lf 17047249022) (lf 86322065875085) (lf 86322065875085)) (node (lf 93091568007182266614972436) (lf 98416626024474) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107603027) (lf 8117414150532183326740) (lf 6107603027) (lf 6107603027)) (lf 2072701))) (node (node (node (lf 10134560903) (lf 3473689) (lf 10134560903) (lf 10134560903)) (node (lf 1017911383462019235) (lf 109962840309806) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 68723570810909) (lf 14764703795) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053717661) (lf 7674728336952530599984) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 1220629) (lf 3162439) (lf 1220629) (lf 1220629)) (node (lf 101716168319113) (lf 7379562406379015110684) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691421857) (lf 8781289767206029213708) (lf 106115691421857) (lf 106115691421857)) (lf 131956697792680)) (node (node (lf 12416393365) (lf 3228021) (lf 12416393365) (lf 12416393365)) (node (lf 1071953480082833550) (lf 846753699786547212) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1794253) (lf 7231844330904412749838) (lf 1794253) (lf 1794253)) (lf 9224480056518695862450)) (node (node (lf 6936696433977169445004) (lf 878300894658461736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 466967) (lf 1112510064977739808) (lf 466967) (lf 466967)) (node (lf 12544308438262509879316) (lf 7674566195271317061658) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 14093884496544902529086))) (node (node (node (lf 110511187370117) (lf 3178789) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517145063587) (lf 109964048269376) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557138589) (lf 78074452492296) (lf 106115557138589) (lf 106115557138589)) (node (lf 193520556802128) (lf 12617039932) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 99516339658901) (lf 3375445) (lf 99516339658901) (lf 99516339658901)) (node (lf 1342104577880981538) (lf 774711501327269928) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 565315) (lf 7674539165976971395084) (lf 565315) (lf 565315)) (lf 69826438324327)) (node (node (lf 87421711769747) (lf 3539325) (lf 87421711769747) (lf 87421711769747)) (node (lf 11216124835161333678124) (lf 9396215820) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 13758931085) (lf 107761669537806) (lf 13758931085) (lf 13758931085)) (lf 16443547829)) (node (node (lf 105014166282395) (lf 95667712540696) (lf 105014166282395) (lf 105014166282395)) (node (lf 2023615) (lf 12013830180) (lf 2023615) (lf 2023615)) (node (lf 134705007206549) (lf 107762474844186) (lf 134705007206549) (lf 134705007206549)) (lf 17047716080)))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 1335431) (lf 1335431)) (node (lf 53330676293663) (lf 95668115193886) (lf 53330676293663) (lf 53330676293663)) (node (lf 12416524441) (lf 936856486645727300) (lf 12416524441) (lf 12416524441)) (node (lf 8255152219) (lf 107762877497376) (lf 8255152219) (lf 8255152219))) (node (node (lf 918828892453707914) (lf 3260721) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11342766215) (lf 131956831289446) (lf 11342766215) (lf 11342766215)) (node (lf 8523341883) (lf 6493992579054663139336) (lf 8523341883) (lf 8523341883)) (node (lf 125909316706469) (lf 130855843250256) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10268893319) (lf 3514795) (lf 10268893319) (lf 10268893319)) (node (lf 846773498580074636) (lf 1466487) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 98531217821735768226848834) (lf 96766418878476) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16175194321)) (node (node (lf 51129505521685) (lf 12886040640) (lf 51129505521685) (lf 51129505521685)) (node (lf 1532083) (lf 936847138716516372) (lf 1532083) (lf 1532083)) (node (lf 12396716473473078771784) (lf 720657308937617428) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 8523833403))) (node (node (node (lf 13221666949) (lf 3391763) (lf 13221666949) (lf 13221666949)) (node (lf 105563922088092) (lf 105564659515436) (lf 105563922088092) (lf 105563922088092)) (node (lf 35738222026805) (lf 974918) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057755) (lf 103365099356196) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1543675923) (lf 3309885) (lf 1543675923) (lf 1543675923)) (node (lf 10920724719606218145828) (lf 8855211860285916020764) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 35738356162593) (lf 1071931485487415304) (lf 35738356162593) (lf 35738356162593)) (lf 15504023721)) (node (node (lf 10330428900450345582600) (lf 3285391) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7449600047) (lf 990890333439754248) (lf 7449600047) (lf 7449600047)) (node (lf 14027399305) (lf 120955675049996) (lf 14027399305) (lf 14027399305)) (lf 111830139851395718072385586)) (node (node (lf 121506572230797) (lf 878296495806578716) (lf 121506572230797) (lf 121506572230797)) (node (lf 134702591025317) (lf 1112503467505221658) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 107762072190996) (lf 14430150867) (lf 14430150867)) (lf 14020088513050675216444))) (node (node (node (lf 747680011046158471) (lf 3195163) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 55528088969251) (lf 105565196386356) (lf 55528088969251) (lf 55528088969251)) (node (lf 95509714816837451367415836) (lf 15972810803) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1135028616763703452) (lf 936845484885590064) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 46731190509587) (lf 3162443) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416589993) (lf 963856090218020892) (lf 12416589993) (lf 12416589993)) (node (lf 12953575585) (lf 6936642381429482881036) (lf 12953575585) (lf 12953575585)) (lf 909419)) (node (node (lf 12416393353) (lf 3408249) (lf 12416393353) (lf 12416393353)) (node (lf 1450033) (lf 1112496869495832588) (lf 1450033) (lf 1450033)) (node (lf 1794255) (lf 87970459942926) (lf 1794255) (lf 1794255)) (lf 8121131093)) (node (node (lf 8117414155484147122316) (lf 1026927928967725100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 974871) (lf 16577200160) (lf 974871) (lf 974871)) (node (lf 14295916693) (lf 7231862351899992031258) (lf 14295916693) (lf 14295916693)) (lf 17114816751))) (node (node (node (lf 900812293645844612) (lf 3309861) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 95119098552453) (lf 126456722931776) (lf 95119098552453) (lf 95119098552453)) (node (lf 139101174472861) (lf 6936642379230459625480) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181475939) (lf 130854501072956) (lf 7181475939) (lf 7181475939))) (node (node (lf 117110136316053) (lf 3359063) (lf 117110136316053) (lf 117110136316053)) (node (lf 1342130966965370914) (lf 1134999473396383784) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1728707) (lf 6051252709085342334988) (lf 1728707) (lf 1728707)) (lf 110621361578709332567638062)) (node (node (lf 8043618172539944263818) (lf 3441023) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106114751783081) (lf 806234502782550030) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465223) (lf 1071934784022298638) (lf 5436465223) (lf 5436465223)) (lf 991351)) (node (node (lf 105014166282383) (lf 92369446043676) (lf 105014166282383) (lf 105014166282383)) (node (lf 1515577) (lf 11811577904) (lf 1515577) (lf 1515577)) (node (lf 1540295949585891350) (lf 10335338522) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16913400000))))) (node (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 105014032031887) (lf 105563585773596) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362543145) (lf 103358791122995) (lf 4362543145) (lf 4362543145)) (node (lf 14430150809) (lf 8781641055673546145818) (lf 14430150809) (lf 14430150809))) (node (node (lf 1171595) (lf 3506473) (lf 1171595) (lf 1171595)) (node (lf 6641602578041397330052) (lf 13422559304) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7084401006900703232156) (lf 7231817306008113594376) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789603) (lf 8781587035567761784900) (lf 15369789603) (lf 15369789603))) (node (node (lf 7822230218758660702340) (lf 3539287) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094009381) (lf 94566053838892) (lf 4094009381) (lf 4094009381)) (node (lf 1459221259681833026) (lf 87970325725196) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 8855513644349823500462)) (node (node (lf 18143888236557) (lf 10470121500) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855301943827497320616) (lf 1071955127135223822) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 7449731087) (lf 8781641049076476379150) (lf 7449731087) (lf 7449731087)) (lf 2023655))) (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 10625756950164884652056) (lf 94569274638376) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8254890043) (lf 13154312260) (lf 8254890043) (lf 8254890043)) (node (lf 1810651) (lf 1071944679626948640) (lf 1810651) (lf 1810651))) (node (node (lf 1216014783430647814) (lf 3359031) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 15503581351) (lf 6346391615862070296604) (lf 15503581351) (lf 15503581351)) (node (lf 12953575599) (lf 8117360100739585015816) (lf 12953575599) (lf 12953575599)) (lf 1099004218327990436)) (node (node (lf 14429642887) (lf 3424613) (lf 14429642887) (lf 14429642887)) (node (lf 846773498580074636) (lf 693629112828510216) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646665) (lf 8781496932788888633356) (lf 1646665) (lf 1646665)) (lf 1974481)) (node (node (lf 51129237020685) (lf 1138784) (lf 51129237020685) (lf 51129237020685)) (node (lf 31339638464533) (lf 9933086740) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823360118984) (lf 7674584206371291693076) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16980599003))) (node (node (node (lf 2617319431) (lf 3227925) (lf 2617319431) (lf 2617319431)) (node (lf 303139) (lf 131952938975276) (lf 303139) (lf 303139)) (node (lf 68723570860077) (lf 1112510068198965328) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057693) (lf 8117504231320823922724) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 82814444134824463330082835) (lf 3547567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11342766245) (lf 8855220867485170778140) (lf 11342766245) (lf 11342766245)) (node (lf 96716463925156082222497824) (lf 8781641045777941495816) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 15369576617)) (node (node (lf 10805780631) (lf 3539313) (lf 10805780631) (lf 10805780631)) (node (lf 105015240155279) (lf 16577003528) (lf 105015240155279) (lf 105015240155279)) (node (lf 876623) (lf 81373390077966) (lf 876623) (lf 876623)) (lf 2007219)) (node (node (lf 103914654638221) (lf 954870333855924252) (lf 103914654638221) (lf 103914654638221)) (node (lf 6936804533563976614036) (lf 1112492472791433248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 1071938082557181972) (lf 1744981) (lf 1744981)) (lf 16980549853))) (node (node (node (lf 1188989885655097350) (lf 3440927) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 55528894341157) (lf 105565599039546) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472891) (lf 7231754255613330292744) (lf 139101174472891) (lf 139101174472891)) (node (lf 139652608213198) (lf 130853695766576) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 10182836931263069331474) (lf 3342667) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3959808045) (lf 1035913684256079900) (lf 3959808045) (lf 3959808045)) (node (lf 12953559217) (lf 81373255860236) (lf 12953559217) (lf 12953559217)) (lf 137454927306978)) (node (node (lf 32437673615379) (lf 3539321) (lf 32437673615379) (lf 32437673615379)) (node (lf 62126769446959) (lf 1112503466565697548) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794187) (lf 7231916388498450808846) (lf 1794187) (lf 1794187)) (lf 7852564565)) (node (node (lf 34636831121435) (lf 1135014320964337722) (lf 34636831121435) (lf 34636831121435)) (node (lf 1515671) (lf 882803944261713956) (lf 1515671) (lf 1515671)) (node (lf 16443482325) (lf 8781442897289941483546) (lf 16443482325) (lf 16443482325)) (lf 17114816751)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 12819095695) (lf 125354795368476) (lf 12819095695) (lf 12819095695)) (node (lf 8120639529) (lf 990895284127760444) (lf 8120639529) (lf 8120639529)) (node (lf 117661972889752) (lf 7674638256163890004000) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 17985536013) (lf 3244331) (lf 17985536013) (lf 17985536013)) (node (lf 8412526040113556504708) (lf 138552693194836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 6493974564656153624584) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 990906273405468742) (lf 1876069) (lf 1876069))) (node (node (lf 2080579607) (lf 3195229) (lf 2080579607) (lf 2080579607)) (node (lf 26941055082509) (lf 8855337974269622157364) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377182341) (lf 7674584201973245181964) (lf 125908377182341) (lf 125908377182341)) (lf 1974385)) (node (node (lf 33537051025429) (lf 11543863340) (lf 33537051025429) (lf 33537051025429)) (node (lf 1080969475564863656) (lf 792714901700608020) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1958095) (lf 6936669407425293664276) (lf 1958095) (lf 1958095)) (lf 206716307161144))) (node (node (node (lf 10000343173) (lf 3162383) (lf 10000343173) (lf 10000343173)) (node (lf 10625756967207516209176) (lf 105564391079976) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 138001394393243) (lf 114354578571315) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794259) (lf 120957017227296) (lf 1794259) (lf 1794259))) (node (node (lf 113811198697607) (lf 3522871) (lf 113811198697607) (lf 113811198697607)) (node (lf 26940786663461) (lf 756690507358601244) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819325087) (lf 103363220307976) (lf 12819325087) (lf 12819325087)) (lf 13208400242012121219110)) (node (node (lf 18143619768329) (lf 3359079) (lf 18143619768329) (lf 18143619768329)) (node (lf 3288719375) (lf 846775145363636232) (lf 3288719375) (lf 3288719375)) (node (lf 44535120437257) (lf 936825693676290060) (lf 44535120437257) (lf 44535120437257)) (lf 958563)) (node (node (lf 88521223397517) (lf 16107724912) (lf 88521223397517) (lf 88521223397517)) (node (lf 93089501971846011145191444) (lf 882803943590625306) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131955422773448) (lf 96766955749396) (lf 131955422773448) (lf 131955422773448)) (lf 17114816699))) (node (node (node (lf 4764917767) (lf 3375385) (lf 4764917767) (lf 4764917767)) (node (lf 11208532131) (lf 98967723868206) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311925) (lf 16577593424) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492372788973043740) (lf 130852890460196) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 10403111059) (lf 3260741) (lf 10403111059) (lf 10403111059)) (node (lf 101716705222821) (lf 810733701276532764) (lf 101716705222821) (lf 101716705222821)) (node (lf 11806208975238511067168) (lf 639588117598289932) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1080990369708572840)) (node (node (lf 10805780629) (lf 3473779) (lf 10805780629) (lf 10805780629)) (node (lf 131404458745999) (lf 1112477078286237708) (lf 131404458745999) (lf 131404458745999)) (node (lf 1486246157188972610) (lf 693632412638461966) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2056371)) (node (node (lf 121506572181645) (lf 107212853674012) (lf 121506572181645) (lf 121506572181645)) (node (lf 9002857884217955877012) (lf 936836688792412192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 130851816718356) (lf 51132995510293) (lf 51132995510293)) (lf 1139548161054572732))) (node (node (node (lf 92919001325703) (lf 3277089) (lf 92919001325703) (lf 92919001325703)) (node (lf 10773348927599370608674) (lf 131953878499386) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 139100906021037) (lf 5682236760618164142088) (lf 139100906021037) (lf 139100906021037)) (node (lf 139652339712158) (lf 8781532987974186729532) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 99516071190675) (lf 3260753) (lf 99516071190675) (lf 99516071190675)) (node (lf 7181131821) (lf 7822176178857304195102) (lf 7181131821) (lf 7181131821)) (node (lf 12953526433) (lf 6936669403027247153164) (lf 12953526433) (lf 12953526433)) (lf 69826572574823)) (node (node (lf 10404368998033204142098) (lf 3391869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 62126769446953) (lf 1112510063635562508) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832771277) (lf 103363622961166) (lf 14832771277) (lf 14832771277)) (lf 16980549845)) (node (node (lf 10551816850933027094542) (lf 85772107743256) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1466519) (lf 1112503468176310308) (lf 1466519) (lf 1466519)) (node (lf 16443416725) (lf 103364428267546) (lf 16443416725) (lf 16443416725)) (lf 17114833089)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 53328528793629) (lf 139648446742556) (lf 53328528793629) (lf 53328528793629)) (node (lf 12416622745) (lf 12617441340) (lf 12416622745) (lf 12416622745)) (node (lf 14228717720) (lf 103364830920736) (lf 14228717720) (lf 14228717720))) (node (node (lf 774704907278172292) (lf 3178801) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6912598055) (lf 16107044960) (lf 6912598055) (lf 6912598055)) (node (lf 8523358271) (lf 7674566185375712411656) (lf 8523358271) (lf 8523358271)) (node (lf 1603345245797105700) (lf 15972810822) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 5838725143) (lf 3318163) (lf 5838725143) (lf 5838725143)) (node (lf 97318390243469) (lf 1135032458745249888) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670170696942895236) (lf 792710504929165324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1657386792661942320)) (node (node (lf 51131384569883) (lf 13087703092) (lf 51131384569883) (lf 51131384569883)) (node (lf 417827) (lf 81368558493716) (lf 417827) (lf 417827)) (node (lf 53331750412361) (lf 84672327663636) (lf 53331750412361) (lf 53331750412361)) (lf 8389615675))) (node (node (node (lf 11074117765) (lf 3293455) (lf 11074117765) (lf 11074117765)) (node (lf 864779649745649816) (lf 95669054717996) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1126004373065261210) (lf 120958292295750) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16846119067) (lf 8117360116132747804708) (lf 16846119067) (lf 16846119067))) (node (node (lf 927837191354310794) (lf 3195197) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 26940786647049) (lf 7084324429206577840156) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114325151) (lf 8781532959386884407304) (lf 17114325151) (lf 17114325151)) (lf 1108016365720846502)) (node (node (lf 10330320810210796666888) (lf 3506535) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3154436111) (lf 98415418064904) (lf 3154436111) (lf 3154436111)) (node (lf 13490495625) (lf 8117504218126684389388) (lf 13490495625) (lf 13490495625)) (lf 1007699)) (node (node (lf 103914386186389) (lf 878287699444989976) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916265447589) (lf 135800021368858) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 103364025614356) (lf 5704933395) (lf 5704933395)) (lf 68727731888189))) (node (node (node (lf 11208302727) (lf 3490073) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 131953073193006) (lf 1351717) (lf 1351717)) (node (lf 68723570745373) (lf 14765416540) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053652125) (lf 8117450194722365145136) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 15944596496403) (lf 3211591) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416524453) (lf 8412670146501176623132) (lf 12416524453) (lf 12416524453)) (node (lf 12953575613) (lf 5682263784414951669772) (lf 12953575613) (lf 12953575613)) (lf 1925227)) (node (node (lf 101715631349897) (lf 3309941) (lf 101715631349897) (lf 101715631349897)) (node (lf 1071961176731410574) (lf 846753703746043916) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1925325) (lf 720654010402734094) (lf 1925325) (lf 1925325)) (lf 2007157)) (node (node (lf 8117288054694580748428) (lf 1026927928699289640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 417815) (lf 10737836064) (lf 417815) (lf 417815)) (node (lf 12544308434414017740820) (lf 8117288053041151606810) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1720444884832141374))) (node (node (node (lf 110512261243017) (lf 3195173) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413499043) (lf 117660629778496) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472885) (lf 5903624711100845686792) (lf 139101174472885) (lf 139101174472885)) (node (lf 193520556802080) (lf 1071960072789737532) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 117108525703317) (lf 3391829) (lf 117108525703317) (lf 117108525703317)) (node (lf 1342130966160048162) (lf 7822257249148155150376) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 581699) (lf 8117261023746805940236) (lf 581699) (lf 581699)) (lf 61030076833839)) (node (node (lf 102815008792731) (lf 3359103) (lf 102815008792731) (lf 102815008792731)) (node (lf 11216124835161333678120) (lf 16577036300) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832738445) (lf 8781532962685419290638) (lf 14832738445) (lf 14832738445)) (lf 16443416757)) (node (node (lf 10805829787) (lf 98966247473176) (lf 10805829787) (lf 10805829787)) (node (lf 1368215) (lf 11006828580) (lf 1368215) (lf 1368215)) (node (lf 134704470204565) (lf 8781532969282489057306) (lf 134704470204565) (lf 134704470204565)) (lf 139654890127552)))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 98966650126366) (lf 53328528777241) (lf 53328528777241)) (node (lf 864792845361676440) (lf 1112503470323793988) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241869851) (lf 8781532972581023940640) (lf 6241869851) (lf 6241869851))) (node (node (lf 7527046286980775231620) (lf 3309873) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15503532199) (lf 16912449656) (lf 15503532199) (lf 15503532199)) (node (lf 4228243487) (lf 7231862342004387381256) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 130856648556636) (lf 16443547845) (lf 16443547845))) (node (node (lf 14429659287) (lf 3539297) (lf 14429659287) (lf 14429659287)) (node (lf 103365905588388) (lf 806221308240166920) (lf 103365905588388) (lf 103365905588388)) (node (lf 98530627489893313900199942) (lf 7231970430594467725324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175194289)) (node (node (lf 33537319477261) (lf 13087801408) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466531) (lf 1112503467102568468) (lf 1466531) (lf 1466531)) (node (lf 1513262256791076936) (lf 7674566191972782178324) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8255266875))) (node (node (node (lf 13221798021) (lf 3473683) (lf 13221798021) (lf 13221798021)) (node (lf 105563922088088) (lf 109962706092076) (lf 105563922088088) (lf 105563922088088)) (node (lf 35738222026797) (lf 2023494) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555816989) (lf 7674728330355460833316) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 10920724715757726105608) (lf 774704905868115996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 35738222010417) (lf 8117504215927661133832) (lf 35738222010417) (lf 35738222010417)) (lf 16175128745)) (node (node (lf 88520954929301) (lf 3309935) (lf 88520954929301) (lf 88520954929301)) (node (lf 7449468943) (lf 1112510063367127048) (lf 7449468943) (lf 7449468943)) (node (lf 14027399305) (lf 8781641047976964751372) (lf 14027399305) (lf 14027399305)) (lf 2023669)) (node (node (lf 121508719730843) (lf 783712106397941788) (lf 121508719730843) (lf 121508719730843)) (node (lf 103915996881045) (lf 990890334647713818) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698586323) (lf 8781532965983954173972) (lf 14698586323) (lf 14698586323)) (lf 1711436585662906428))) (node (node (node (lf 1122313) (lf 3244315) (lf 1122313) (lf 1122313)) (node (lf 55528357404707) (lf 109963242962996) (lf 55528357404707) (lf 55528357404707)) (node (lf 95509714830349899516968988) (lf 15973376110) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1135028616763637916) (lf 11811733552) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 46732801122323) (lf 3195211) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879653513) (lf 1026906483659112476) (lf 11879653513) (lf 11879653513)) (node (lf 106115557171377) (lf 7231790286609372577804) (lf 106115557171377) (lf 106115557171377)) (lf 876643)) (node (node (lf 6789122479188201341064) (lf 3424633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 26941189365801) (lf 98415686500364) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695883) (lf 8781370833098833657870) (lf 1695883) (lf 1695883)) (lf 8121131061)) (node (node (lf 8117414157133615890572) (lf 107213927415852) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 93696104730989123072213014) (lf 1071944679626792992) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510330785989) (lf 7674584209669826576410) (lf 121510330785989) (lf 121510330785989)) (lf 2089211))) (node (node (node (lf 7379454317793297612932) (lf 3375401) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 125905692598437) (lf 131954281152576) (lf 125905692598437) (lf 125905692598437)) (node (lf 103915996946589) (lf 7231790284410349322248) (lf 103915996946589) (lf 103915996946589)) (node (lf 6778806307) (lf 936856480001867844) (lf 6778806307) (lf 6778806307))) (node (node (lf 117110136348821) (lf 3408215) (lf 117110136348821) (lf 117110136348821)) (node (lf 1417261) (lf 7379508371979579588652) (lf 1417261) (lf 1417261)) (node (lf 1859779) (lf 6936696424625011425292) (lf 1859779) (lf 1859779)) (lf 140203907735727)) (node (node (lf 8043618171440365453450) (lf 3506559) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 132504104607919) (lf 9529876494) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449747535) (lf 8117504219226196017166) (lf 7449747535) (lf 7449747535)) (lf 1040503)) (node (node (lf 10805829775) (lf 94568469331996) (lf 10805829775) (lf 10805829775)) (node (lf 4362543157) (lf 12013928496) (lf 4362543157) (lf 4362543157)) (node (lf 1761491) (lf 1071941381092065306) (lf 1761491) (lf 1761491)) (lf 3162371))))) (node (node (node (node (node (lf 548883) (lf 3293443) (lf 548883) (lf 548883)) (node (lf 10671579279) (lf 109961632350236) (lf 10671579279) (lf 10671579279)) (node (lf 4362543129) (lf 103366106071100) (lf 4362543129) (lf 4362543129)) (node (lf 14430052505) (lf 130852219371546) (lf 14430052505) (lf 14430052505))) (node (node (lf 1269899) (lf 3522857) (lf 1269899) (lf 1269899)) (node (lf 8412526040113757855906) (lf 125357748158536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808194401697948) (lf 7674539163777948139528) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 120959433146436) (lf 15504007331) (lf 15504007331))) (node (node (lf 7822230220957683957892) (lf 3359067) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3020201997) (lf 1135001672419639340) (lf 3020201997) (lf 3020201997)) (node (lf 1459221260487139394) (lf 8781370831999322030092) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 9372026984762365821102)) (node (node (lf 33537319477275) (lf 13087506460) (lf 33537319477275) (lf 33537319477275)) (node (lf 1080961229026328744) (lf 720657307662549012) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1712335) (lf 130851414065166) (lf 1712335) (lf 1712335)) (lf 2023639))) (node (node (node (lf 1597603) (lf 3260685) (lf 1597603) (lf 1597603)) (node (lf 87046201075363972919820312) (lf 95668786282536) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228341787) (lf 16577495108) (lf 4228341787) (lf 4228341787)) (node (lf 14832853203) (lf 8117504229121800667168) (lf 14832853203) (lf 14832853203))) (node (node (lf 1216014783430770703) (lf 3408183) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 15503515783) (lf 711654511084814364) (lf 15503515783) (lf 15503515783)) (node (lf 12953575583) (lf 96766150443016) (lf 12953575583) (lf 12953575583)) (lf 1892455)) (node (node (lf 7895918115861830975622) (lf 3457381) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1433647) (lf 806229004821676040) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 7674728317161321299980) (lf 44535120453701) (lf 44535120453701)) (lf 1974449)) (node (node (lf 51131384569877) (lf 1597536) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661720085) (lf 16577101844) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912791199944) (lf 8117306064141126238228) (lf 114912791199944) (lf 114912791199944)) (lf 16980598971))) (node (node (node (lf 4764803079) (lf 3277077) (lf 4764803079) (lf 4764803079)) (node (lf 6644080675) (lf 11543707692) (lf 6644080675) (lf 6644080675)) (node (lf 68723570860061) (lf 13959299123) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 114360215797796) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 10134659219) (lf 3178821) (lf 10134659219) (lf 10134659219)) (node (lf 97318121824393) (lf 783712105122873372) (lf 97318121824393) (lf 97318121824393)) (node (lf 11806208975238779568176) (lf 130851011411976) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16174882985)) (node (node (lf 10268893321) (lf 3359091) (lf 10268893321) (lf 10268893321)) (node (lf 131404458762415) (lf 1071955126732570632) (lf 131404458762415) (lf 131404458762415)) (node (lf 745539) (lf 8781316789903305113614) (lf 745539) (lf 745539)) (lf 2056439)) (node (node (lf 121506840682637) (lf 1026927927893983260) (lf 121506840682637) (lf 121506840682637)) (node (lf 9002857885867424759972) (lf 882803943993278496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995625029) (lf 8117504222524730900500) (lf 51132995625029) (lf 51132995625029)) (lf 16980549821))) (node (node (node (lf 1188989886728839174) (lf 3178785) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 10773132750418941878306) (lf 109963645616186) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 103916399665325) (lf 630578719320277000) (lf 103916399665325) (lf 103916399665325)) (node (lf 119861130412190) (lf 882808885755805756) (lf 119861130412190) (lf 119861130412190))) (node (node (lf 10182981046451145187346) (lf 3178833) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7181033517) (lf 1080949680529866780) (lf 7181033517) (lf 7181033517)) (node (lf 12953559201) (lf 8781316788803793485836) (lf 12953559201) (lf 12953559201)) (lf 1957999)) (node (node (lf 50029859659795) (lf 3187075) (lf 50029859659795) (lf 50029859659795)) (node (lf 35737416605737) (lf 990868890009886732) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925259) (lf 96766553096206) (lf 1925259) (lf 1925259)) (lf 7852564533)) (node (node (lf 18144022421519) (lf 125357412778084) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023609) (lf 1112496871106445348) (lf 2023609) (lf 2023609)) (node (lf 14832803989) (lf 7231970438291049119770) (lf 14832803989) (lf 14832803989)) (lf 140204578824383)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 7010483411371519295630) (lf 131951865233436) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8120639513) (lf 1112510066856788028) (lf 8120639513) (lf 8120639513)) (node (lf 14363033752) (lf 96767761055776) (lf 14363033752) (lf 14363033752))) (node (node (lf 147337511141389) (lf 3260715) (lf 147337511141389) (lf 147337511141389)) (node (lf 8412526040113757855876) (lf 14362083414) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592315) (lf 6936696422425988169736) (lf 4362592315) (lf 4362592315)) (node (lf 55531981545509) (lf 13959299142) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5838675991) (lf 3277149) (lf 5838675991) (lf 5838675991)) (node (lf 33538393350157) (lf 954865383637680186) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670172896167502018) (lf 8117306059743079727116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129856716849)) (node (node (lf 51129237069845) (lf 13087637548) (lf 51129237069845) (lf 51129237069845)) (node (lf 1466419) (lf 846758097833058324) (lf 1466419) (lf 1466419)) (node (lf 1695887) (lf 693635711173345300) (lf 1695887) (lf 1695887)) (lf 2056315))) (node (node (node (lf 11074084997) (lf 3211535) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910173) (lf 109962437656616) (lf 106113677910173) (lf 106113677910173)) (node (lf 855787295844221082) (lf 114361222430790) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2056411) (lf 8781641058972081029152) (lf 2056411) (lf 2056411))) (node (node (lf 783713206178758790) (lf 3359035) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 22542605918217) (lf 9297915703657241051164) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325179) (lf 7674728314962298044424) (lf 17114325179) (lf 17114325179)) (lf 13208400238163494748198)) (node (node (lf 18143619751945) (lf 3408231) (lf 18143619751945) (lf 18143619751945)) (node (lf 7449485359) (lf 882803942382665736) (lf 7449485359) (lf 7449485359)) (node (lf 14027399365) (lf 990868890010042380) (lf 14027399365) (lf 14027399365)) (lf 958547)) (node (node (lf 103914654638235) (lf 1597560) (lf 103914654638235) (lf 103914654638235)) (node (lf 93091568025198314593337380) (lf 1112496870435356698) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131955422757064) (lf 7231970434992514236436) (lf 131955422757064) (lf 131955422757064)) (lf 16846250171))) (node (node (node (lf 4765048839) (lf 3408153) (lf 4765048839) (lf 4765048839)) (node (lf 15235063971) (lf 102266258800686) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311917) (lf 1071971072536854608) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492374438441811996) (lf 846773491667009584) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 14161240211) (lf 3293509) (lf 14161240211) (lf 14161240211)) (node (lf 97318121808009) (lf 7822257242551085383708) (lf 97318121808009) (lf 97318121808009)) (node (lf 11806208974138999439392) (lf 8117206980551277395980) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 126459139653800)) (node (node (lf 101715094446217) (lf 3506547) (lf 101715094446217) (lf 101715094446217)) (node (lf 855780697969049742) (lf 806234502648332300) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695949) (lf 84671925010446) (lf 1695949) (lf 1695949)) (lf 1859795)) (node (node (lf 121508719730837) (lf 878296495940796446) (lf 121508719730837) (lf 121508719730837)) (node (lf 516153) (lf 936847139521822752) (lf 516153) (lf 516153)) (node (lf 64327672045589) (lf 6936696432321592819738) (lf 64327672045589) (lf 64327672045589)) (lf 2089087))) (node (node (node (lf 110511187370119) (lf 3293473) (lf 110511187370119) (lf 110511187370119)) (node (lf 10773348927599370633253) (lf 12483231802) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 139100906021021) (lf 6493893499862860808200) (lf 139100906021021) (lf 139100906021021)) (node (lf 1144034166482518174) (lf 936852081955356732) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 117108257235091) (lf 3293521) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959808035) (lf 6641602572536254922782) (lf 3959808035) (lf 3959808035)) (node (lf 12953460897) (lf 7231817308207136849932) (lf 12953460897) (lf 12953460897)) (lf 62129856897071)) (node (node (lf 10404369013426501156891) (lf 3416479) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11215908654132681343016) (lf 9395658764) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027432077) (lf 882783596988366862) (lf 14027432077) (lf 14027432077)) (lf 16980549813)) (node (node (lf 88521357615255) (lf 92369177608216) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564839) (lf 990890335318802468) (lf 1564839) (lf 1564839)) (node (lf 134705007206597) (lf 7674728324857902694426) (lf 134705007206597) (lf 134705007206597)) (lf 17114734785)))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 1138823) (lf 1138823)) (node (lf 35736342749209) (lf 92369580261406) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526441) (lf 16577429564) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 7674728328156437577760) (lf 1794139) (lf 1794139))) (node (node (lf 918820095354028164) (lf 3211569) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11342766243) (lf 983136) (lf 11342766243) (lf 11342766243)) (node (lf 4228341807) (lf 87970057289736) (lf 4228341807) (lf 4228341807)) (node (lf 15369789637) (lf 120960238452816) (lf 15369789637) (lf 15369789637))) (node (node (lf 10268893331) (lf 3440993) (lf 10268893331) (lf 10268893331)) (node (lf 103915728511117) (lf 16576462899) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412670172895966150788) (lf 7674638245168773726220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 202317723467824)) (node (node (lf 18143888187405) (lf 12483387450) (lf 18143888187405) (lf 18143888187405)) (node (lf 417811) (lf 98416223371284) (lf 417811) (lf 417811)) (node (lf 62128917192783) (lf 8781343814799604269076) (lf 62128917192783) (lf 62128917192783)) (lf 8523833451))) (node (node (node (lf 13221601413) (lf 3326223) (lf 13221601413) (lf 13221601413)) (node (lf 88521290514584) (lf 98967589650476) (lf 88521290514584) (lf 88521290514584)) (node (lf 1126003273486450842) (lf 573491) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1810525) (lf 96768029491236) (lf 1810525) (lf 1810525))) (node (node (lf 7600842271574514024582) (lf 3244349) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31338833158153) (lf 7822194192156302082076) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 936823494653034504) (lf 1581121) (lf 1581121)) (lf 16175128805)) (node (node (lf 10330428900450345598996) (lf 3539303) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7449468967) (lf 936823494652878856) (lf 7449468967) (lf 7449468967)) (node (lf 13490495625) (lf 114358605185036) (lf 13490495625) (lf 13490495625)) (lf 811091)) (node (node (lf 121506572230805) (lf 756690508633669660) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916265447573) (lf 936833390257528858) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 7674728321559367811092) (lf 6107619411) (lf 6107619411)) (lf 1711436586065756252))) (node (node (node (lf 10134610055) (lf 3522841) (lf 10134610055) (lf 10134610055)) (node (lf 24741763391523) (lf 11677925422) (lf 24741763391523) (lf 24741763391523)) (node (lf 95507501207548606221221916) (lf 14764925020) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1135028616763703500) (lf 107763951239216) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 29138736029715) (lf 3227975) (lf 29138736029715) (lf 29138736029715)) (node (lf 11342749833) (lf 954848890963263516) (lf 11342749833) (lf 11342749833)) (node (lf 106115691323553) (lf 5903624713299868942348) (lf 106115691323553) (lf 106115691323553)) (lf 7449960547)) (node (node (lf 10805780617) (lf 3252619) (lf 10805780617) (lf 10805780617)) (node (lf 8781505959783715618958) (lf 1112492471449255948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679499) (lf 7674566188674247294990) (lf 1679499) (lf 1679499)) (lf 8389599349)) (node (node (lf 8117414157133615939732) (lf 878300894926897196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516135) (lf 12013797408) (lf 516135) (lf 516135)) (node (lf 14832804051) (lf 87971265249306) (lf 14832804051) (lf 14832804051)) (lf 1720444884563640382))) (node (node (node (lf 756688309476966532) (lf 3227941) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 125906229436579) (lf 12885688384) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557073053) (lf 6051198663690790535176) (lf 106115557073053) (lf 106115557073053)) (node (lf 193520556703776) (lf 114361826410556) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 99516071190661) (lf 3473749) (lf 99516071190661) (lf 99516071190661)) (node (lf 1342130966965370924) (lf 954855486422417448) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 811075) (lf 84671790792716) (lf 811075) (lf 811075)) (lf 69826438291503)) (node (node (lf 6862900449933387776138) (lf 3383707) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11216124835161333661736) (lf 1071955127001006092) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 990906280989720716) (lf 936826793187917838) (lf 990906280989720716) (lf 990906280989720716)) (lf 1135041811574325428)) (node (node (lf 88521357582479) (lf 102264782405656) (lf 88521357582479) (lf 88521357582479)) (node (lf 2023591) (lf 16577232932) (lf 2023591) (lf 2023591)) (node (lf 9003002017000365523092) (lf 936833390257684506) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17047716032)))) (node (node (node (node (lf 1335435) (lf 3326217) (lf 1335435) (lf 1335435)) (node (lf 53330676293661) (lf 102265185058846) (lf 53330676293661) (lf 53330676293661)) (node (lf 1531963) (lf 990899682174271556) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 936836688792567840) (lf 6107586587) (lf 6107586587))) (node (node (lf 1171471) (lf 3391797) (lf 1171471) (lf 1171471)) (node (lf 11745419427) (lf 6346382606463792283672) (lf 11745419427) (lf 11745419427)) (node (lf 8523341871) (lf 7674584199774221926408) (lf 8523341871) (lf 8523341871)) (lf 16443547813)) (node (node (lf 10671546515) (lf 3309923) (lf 10671546515) (lf 10671546515)) (node (lf 96768634421388) (lf 666607515064238088) (lf 96768634421388) (lf 96768634421388)) (node (lf 98531217785703672605851654) (lf 846753700457709580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194321)) (node (node (lf 51129505521677) (lf 13423370312) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466515) (lf 990890334245060628) (lf 1466515) (lf 1466515)) (node (lf 1513271052884099144) (lf 8117288049742616723476) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8255135803))) (node (node (node (lf 1105927) (lf 3490067) (lf 1105927) (lf 1105927)) (node (lf 105563922071704) (lf 116559775957036) (lf 105563922071704) (lf 105563922071704)) (node (lf 68723839311931) (lf 130853897093190) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 107763145932836) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 5570207763) (lf 3375425) (lf 5570207763) (lf 5570207763)) (node (lf 10920724719606218145800) (lf 9297933718055750565916) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 35738222010401) (lf 114358336749576) (lf 35738222010401) (lf 35738222010401)) (lf 15503794345)) (node (node (lf 84122774184073) (lf 3441009) (lf 84122774184073) (lf 84122774184073)) (node (lf 61027123585039) (lf 9127223304) (lf 61027123585039) (lf 61027123585039)) (node (lf 1646729) (lf 130851279847436) (lf 1646729) (lf 1646729)) (lf 2056437)) (node (node (lf 88521223348365) (lf 878297595318222876) (lf 88521223348365) (lf 88521223348365)) (node (lf 134702859460773) (lf 12013748250) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 936830091722801172) (lf 14295916691) (lf 14295916691)) (lf 16980599005))) (node (node (node (lf 22541666164743) (lf 3277083) (lf 22541666164743) (lf 22541666164743)) (node (lf 29140078370853) (lf 12080382004) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187765) (lf 15972884590) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298154428528259072156) (lf 8117504237917893689392) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 29139004497941) (lf 3244363) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524425) (lf 85769960816668) (lf 12416524425) (lf 12416524425)) (node (lf 106115557171361) (lf 666609715362562060) (lf 106115557171361) (lf 106115557171361)) (lf 1007723)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 62125695688749) (lf 936825693676134412) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794243) (lf 6936714440123032567822) (lf 1794243) (lf 1794243)) (lf 8389566565)) (node (node (lf 1302559) (lf 1144021519279570988) (lf 1302559) (lf 1302559)) (node (lf 1515699) (lf 1071944680231256096) (lf 1515699) (lf 1515699)) (node (lf 121510330785941) (lf 90170288537626) (lf 121510330785941) (lf 121510330785941)) (lf 2089199))) (node (node (node (lf 900812294652502150) (lf 3408169) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 125906229469349) (lf 12885884992) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971885) (lf 7674512142180183867400) (lf 139100905971885) (lf 139100905971885)) (node (lf 7181492323) (lf 13153910852) (lf 7181492323) (lf 7181492323))) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288703013) (lf 810742497369554988) (lf 3288703013) (lf 3288703013)) (node (lf 1613893) (lf 720652910891106316) (lf 1613893) (lf 1613893)) (lf 131407411994799)) (node (node (lf 8043618172539877081226) (lf 3539327) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106114751766697) (lf 12013649934) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465167) (lf 114358739402766) (lf 5436465167) (lf 5436465167)) (lf 974951)) (node (node (lf 12819112095) (lf 95667980976156) (lf 12819112095) (lf 12819112095)) (node (lf 3825639465) (lf 11812134960) (lf 3825639465) (lf 3825639465)) (node (lf 14430134423) (lf 8117504225823265783834) (lf 14430134423) (lf 14430134423)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p44202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40660429012a02f0214739835b0af234c48038969112e0dcc1bb8327055602dc00c800d0036014465c82b5011a390c4148915117640540c081a903223a4c7928dfaa02b11741d083210509404e02880b0a0230674047500d8afe35e40428e73201a06040ca81a71bf6370c807c0c90c6205e2806c57f1af202142bc85430c96244448a889d06e60c9c05a500b8aea0214804c1c7012d401e411808d1a6140163c387830cdd400e2ca85410cba196c7f985c51f1540062a9854f1fff1e1c3c186649ffb1c743824ff5839208fa7f9c57b0afe3fcc6bc85710af63fd47494ffb817204027fac57b0afa154c2a786711fe93fe63ef8e949feb3a543ef8ff50cd53fde0fe82071ba13fd60fe8e229f2306147c84ff38af639fa7c8cfc5017a3e4242fc93b10bd3fc62f381cf0cb53fbe41089671fdb2164786c42302dd0eee1dd828a83db1c84383411182de05c40888f0d03d93fae0fe8fe98fbe19aa7f3c03100f91f063e087c70ea53f962f581009fc70c4c1c14fe18f663f7e38c87fa9fbb136c27683f89fb715442ab8fd9873e0e740144fd7856a099a7eac5e70c1d3f4e3fd86fd0fed3f4648a889c9f9f1f7c3f94fcd83fa199a7e5c8f1122616742a186489f930b7c0a7807c9f8f00ec2b885f10a213f160cb808a9f8707dc0fd83f89f830a4c13d4fbf8ce2168a336c573013919a601e8514885f19b42ad8668878f0e6c23383c9078e10bc01c8275019200a27dec0310a6a14527ddc39901e610541e44fab87363eaa7dcc71f0b553ade1228eb69f6f0194416c82d12ce20527dac6b305512396472854c9f6723244744fb1811a3ebe2ce8fad905622f44784fab895a10ba7d4c5390b4d3e9e046882500ce3e964ab88189ecf3d9c4ba4f53810e02147a94fa38246083a7d0c565010e1574042866b0cca3d4e3008f529f3f179c0e9401f8aca157400f84a90cc93e7616b828488530e4c0b1842887cb0e4c21443e187ca0f841074f9b92ee25d27ccc0bd02d93e5e7c4808c9f2b20bc464c96911913e4e2f185109f2305b47c7cebf10413e2e7c5808a9f1b179c32c4f8b8a063e2641588bd11a13e1e46b895710613e1676180a29f07054403c48a192be2282457c977115d1e363bd878c9eff12c41a748fb822a23ea44fc4a51efd2036406889f07613e067ab83b09eff0a641bd834e9efb14e42d24f7b860e391a7bcc15700f13d661c8875d1eb13dde0ab82389eeb175c3a94f598ef6100c7ac4f73829a03fa7b8c4b30e093dbe07d865891f71dec3ad8eb10f163d9c47d4ed785760f7476b887c9edb07ac786c3dd1e1a2192451c1a719e9204640888a287630e441d84f6b92de23d27b4c39908ea10443b783c89ecf25dc4ac4f61881a1dec7b04f659ebe0afa441c94311053d8e460895d92be25721e6c39907993d361cd8f4c9ec30afc3c58f5f9106250c4b04f5d873210441e44f5b881a1dec1c8875d04be3d663c583af1eaf36244ad4f558bce041a7a9c4a7041d3d460c78ce8901f16c440788f90ba53d3e112882312d221a26c6cd8d032636ca461c811118521464af88509e9b128c2174f4b920224ce4a18932928f25bc42748139026251c39d4d8992de227a452c813114a0f72440c95f110124b64bb892c928304dc1ee8ed71099045e4a189408043067c6c4401f8aca157404380850042007c00b800f0cce045c118820e9e931acc1fc4f478ee60f2a7a2c53f1e87055c03e4f418a4e2cd279fc193030a367a42ac80f10a9327664f852719393cf61cd87830f5a1d4a79dc399078d0f2e1cc83ca9e73054403e4f379c6e3cd61838d1a9e6714fc03d4f31925a25dc4264f2f925a25dc43e4c6792ee23ea1aacc6918ca149c633435386a60fbc1aa4f2d829a070c11f4f2b849a0aa2794c8cd1e4f24ec4234f258c5605e21e2c39907893c8e1cd87a7086d3c861cd842e9e3f1db43e64f1d819205e278dc1c7006e025a78cc0351d713c5e0df8f129e2b03d4789c0830066025a788c4eb09b20fe2465c95711953c3e2ba8033039a025a753c0371d4d3c364af88a89e17020c01b857301313c2620b841b04793c1e18a8098822f046408b86670aca00a2782c08501653c0e186808d1e030dc477fc82312d2225a77ec085016202cc03d8079024612c477dc41b1d5d3ae60418eb89df3259c4444803811a209440188cb0a093bde49d890e901320244484ef5829203fa779c4f30a0a09b4778c8cf10f7245443d488b92d2222a777c33301493bb676088729d773aec4454eeb8c6215a275bceb701193ba62c4871b0b513b9e15a8ee58a523b8e02380669dc31b6c19782f49dbf006c0098edd85ba01ea76dc5fb0e7623f476cc96f1291234e4b388d29daf25dc4524ed5864e1c341c34ed3859e01ea768c12f04493b3e444896710413b3602580a49d970b5c03d4ec98b1216a2763c0a51d8b151417a4ec390423b064b3882c8287050c1fc4ebf92ce216275ec85b1d7725a44174eb98ade026275bc2691d6b209443bc95710ed16be2c580b28b5b16b42a785ae9d6719043b087ba9233246c48c4eb18b6217ea384c58d0e113abe3c2829d07f13ab625787ad08653aae3b28ea09d53164405b4ea78ae6144a752c49304361332380c7830e023a8e15286b49d4319e434a42c985b60b241fc4e9f87fa10ec263427b8cf21ab2138c27104f600a23c4c77b0f11) (q (ReplayFast.packedGroup 6 0x4446664d33a056108c447885f02dd333682187b30a86189432e86570302070c0d885c5199a34b46df8fed1bed333631290430af215fc2be8d33199a35ec6a68d43011e20847f4896703be4162699c57d208634ca7f6c08f017a2084412896712ae21644228fec9a6715e40fe86251a66023c410882512ce255c42c8845204e150c6e28dfd017a3fb60b8844301d112f67ee87fa8223154c67f9043113615e47f68d2d022235dc2c2808d1d2220847f4896703be07d442c8df70322401c6df87192005044661790010aae15e404f81fd203202c405a8cb700b2015c193808d1fba20a44108825047624544b389570302227442c8845186230b42a98557042218dc3d9854306e60dc425e843f0972113415881111bee06c432d904902f2171405c80e8a007070c5074fed8afa15fc2bc8d791d2a07f48134f9f801a006c7cf4d339fd234ca7cfc321051135be27c80310a6a144a67fcfed2086226c3d985790c4a33fc6968e1f2022130441489150cba195c44e8373064e41740428f9f016933fe2bf8cff0afa18947f6904311361ecc2bc8541200635546668d7b0982404481388230cae077c4b485c510d208a42f185951f1635ba801c57f19fe15f4312904311361ecc2bc80851c4640bc26090111052208c48a8969113a21a41b98327200602d2817c6251a66409c32e86571f3f081c7cf500383be081c11490031f3e195a7f6d0430af215547f6857f0b0a34b470f8e91202213048174fed9d1e33fc82185790a8615f46bc8d311d2a023c813882103be081c4b38fed1bf533fe67f8d55033a3332817c7df1052245444e902e928f1c6452248f5928e23d2836c579204d226e44d8e72a04315e47dc4a6d817a039244dc89b14da0bf41859021208529b683a906d0ade15e42d5907514da35e42c2871f1d2941d644d8e8ea0e704a4080506d94da226c747906d1af141c63f4866aa0df1d043a587cca0db0d6c1908a450e3e0d6c1a9832d146941ae38f90698fbe1c1a833c71f15770c8455d50658e3e418e3ef87f8a0c31e9c218505f89fa1d4a82ec32d1aed416e318866aa0b32164803504f835a413c04b5057912e22d64b488b4a0ab1064278502b8a8a40aa829c3b9020941467ee823ca09f154c0bc50078a863e62536c89b14da411c7474a6d94da39ca7fbc14900f13df619384b706e539c61908a4494db29b444d90431d1e02142bc81fd200e02d44b48327112e0dcc25b8de9847a08ec6f48fa89cdf019465c4de9810a07f40588019016a154c2b6866b096605340ed817f073637463d684309b6315bc04b809b006a0c726cdc71f0ada3df2536c085113615e46e88a6d0302366c7088e6f0ade3c4c04b8db1001a060c05882071bd1366e53681811ba2226c7388207209a15bc7898d9b1fee06646c74d9b830e06346cd504d9c3e061c6fb4e7194da06046e88085113615e4738818703320684824856f209702c40068096a09337dc6df901b1d1929b65368dd1113639bc823c56f202f15e47d44a6d9ba2226c2bc9017041a081c7118a6d1c4237da536c4c11e42108c5328a6d0fe229c280bc89b1ba2411c73884c1202d411e17e830b2043390c78c8e8ea02f021444d8579202e30e47478dfb0ade18c405880b5003200740bf856909561ebc2185017810a15e405a832706e6225c4b488b5208139c66e8889b0af2387c710c56f1f5137460429017030233fc7088d1f030a065c0cf8de91b6239c4103901a99ff02147108207204237440c88cfe9c4306047108cff204206643188f1d19bd38860c0819d035206440d18e211ba2406c6cd50179ce6405c0ef82071a62410c71184c1010a226c2a1808f10522084411891512ce25a444e88bb10b221a41b9837708ba088c7478dfb064e0e840b68f910172370c8238cb900a216ba823c129056a390c01c80ff020a179c0ec50179c46130480b5045927622e280bd01720870c3c698504188461162415c8bd1055226e2bf889b1af140fe09480649ff3178c32c489b9ff207f444d8e72a07b18942ba8f8d839a3e3244dc89b207921b649d886ca07b408c7fc82071c4637ec26080850af232e402880b3205b0c9c8168373207722244b38894a04306740c38cf091373fe410390370fbe083444d8e230982408c2bc8e93086a408444b903992d2243244dcff9040e40e481181df206e1f7c10685790a86388c6fd84c1030e10d444b889b12d224ec42d88b510da05b422e8223017202f41d081291b86073401980fe886b37ec1b983270e321c1c3718435084629b281cd023010a0d6c2bc900712d2225c7118d31098206741b98377011e0c9c15582b5105202cc7218915001a006c45d9014a06f15f474a4ff98afe3fe46bc50358e321fe2810c54320413fe67fc8e72a01b24c44af897a9ff315f48068ff9010a15e405880b500b2015c74a87df069a19ac217862f0c621e1c79090311fba1d145d987cd084629c2818c787047a05643fb83f90e8a1f32448cdfb011a20a448a8891206140ce042900b001a02c2806ce23206613047498671201940be1b98327205d40863389020a01b408c8068e92a06715f47fcc5791ff24092818d02d205f1c64383502d8a8a0c9c815c42305ed40a665d90278c4a3fa2812c6250cd5408e1808e72a027020c80950218342192a80fc4f90ae600dc3508512a03b021c80dc0c91e49) (ReplayFast.packedGroup 6 0x15bc103904a970b2e140c381a11c092e1671781951bb1227644e8e2f0352341a44ec19d034234f2437c1810ada189432e865920b618940c08d9b033a061c0cc886f170a334c6a88d4701060324792817d04124182437c625010a22744378f0f040e365a44ec08519f222746734d9b8c4a35740428d9b1a0e21bc78782071b4606346ec4d9b810a06040c881a31bb2368c44ec2071e39150645c889d0ade40842a04abb8846299237ec0b50dfa19aa44ec541117204442c18579157633446ad830f011e13044148915113a0dcc193871f20d615542d54abb9b36150418088b906b63fbc55d4d9b8af222e46cd8540a0cf0e6c2194fef840e07648334abb86b615e43ef871f0cd618c40ec8aba8a8322e408885410b06160482381df1c62361c69f82071fdd216642c80e712ce21027f7cfef1c0d150645c85791c42150283ac4c106e5150608885810b06361c84588b9022216042bc8085203238c474e8d3f198e1304187808f1052245444e88bb06e60ddc19382ab056a02dc726800d003601642a08c6108ba0e8484745418b0215e439290751d1614a42a0508f8e4a14e414586d10d321ad2845c8b90af221be312866b0ada16ac2d3886f0fd6195a45cc1110af622e473b50858d420a2a818c1fd206122e608885830af622e46bf4fe1837e053411b48b9917207f4088857b0b023a6c8488fe0a0630214058805700b21f7c818842f0f0e3f72827c085016a0d34058805700b2312462683f909da42127f0c1110af602147f088b90af202c40068019209e02d4180908b08463802818c085016a0d34058805700b21f7c7f5842f0c5e40c2842c085016a0d34058805700b2312462683f920db056411e493192be24c27f0c8b903fa044484780850af63f8483690158302405469a8195034e33cc8078ce0a02b06040c881a3035242127f0c579203204442bd8cbf022222e4849857b211e0c04042835b0af231246268d37011e20a448a889d11760dcc1bb832705560ad405b8e47001a006c02c8057202a3f747f050938222423c848c4b7206b1f7c81a508f8b0215ec74d4a0f8b761d4a45cc1110af622e473b494992921cea45cca0f0222160c2bd8e971afe38a40d084c1060222e40ef82071c02423c82cc4230a864162847d08f022122e62bd83011d2e22e4318857b0b023a6c2bc8fe8917315ec70084231c5213040d085450a86423c22c88b9116624ec4b3888f10b24232847c7b30af616048018e9aa11b05c400282f8a11715141938373112e222c17b5089806606cc0648106a10f108c64350859bfe403c6e3508380360a22840c3a1020d41fe3188fe8a0f71894041841f0846374c103907aa0fb061c679507b837605ea82cc45902de3afc4595041830e4102507c1110b02160c2bd835b0af235fc74d8e29204e13040ef82071c02061c7f78d370aea40f45078dc90f66401c42c896711660c048204fef830e150c1878fef2021410e0c381991b2138ae2c0857b0af238ac81381df040e374c81e8d9d031a401a507ca0f040e409a088c1111ce5405e3ef871f0aa615547f4906b0e0607e41528fdc8a8302347c485410a06190454a4f7d8ac61c1a6a1cf7d0e0d283e0429027041a350a44dc7b32005044644d87b30222283c6bc858520b23a52507c111208e283a737c817108725a44214a0f82221c9480b8d311d2606a48218091104625a440b8c39187a02140888579141e07f480c80b10b5a00fc02c80570a4a39bc7ee81290479283e80b8d311d2606a482180911052245444e85791c4613041b98327010a283c05a820703b141e629c85aca0eb1c942b59074a0ef0fc427848199032255c44c5017a02e044283ac52f0b49405e2b69016a0bb209c436822ca0b71c7c3ef85a50c06199282cc71f1f9d4126074884592ae2112817c0bd02e140b64ae8916a0572164814c967118d3f7e48b88ff92be23fa6fcc29906a121be301866688630e6c218411182223a3a423c12f200e088c21ac85912ce219a088c111113615e42bf857d1af210d404187b303fa02c402c8057187a30e474a8fdd1fbd10d62bf88471af215f481185791bf2077c10682071c463a4c74a84c10ce206843ef8ccd10de245444e8434a0071f7c7f6c7190fe53c360288f049bf315fc6bc857d204604442bc8e231d2a13043ef905b010615e46fd902d0169211e088889b0f6615d442381c71a9b189432e489180a200ac03d4871917a21c2423c1110aea15f42bf889b0f6615e431288471af6409c3ef865d0cca06ec091820f094e1fda423c57d2046044444d87b3108e077c10682070aea020c1ad85791122350e31287df0cae19943c385bb0bca1fdc27883df197615a427e87531e421ec265dc6e30dc21d4a448c6250aea38946fe84c1030e19740e68dc5200e21644b3889510ce0ddc11182ab025204bc65d8051005601da423c89b0f6604448118579204e15e42be9013205218942ba80831c4a130432e8657030207340dd85c51b8a37f409780bd01ce2114423895712762264435881b06e608b41938595016e00fc03241118af2410c6988e8f0afe15f40888d791d2a1f7c7f585630c622242088c1111a62410c2bc85430afe388c260819d202220a44108823122a259c4b4889d10b221a41b983271af233fc0ef8207199a19c47868df899ff021405a4ccd898208a2088c89b19fe))) (q (ReplayFast.packedGroup 6 0x25543b4490792a61da239dc9510e75238e4a7873a91c3252c39d48df929a1cea340c91f0d01188e483862291bb2424311454d91c2153246dc8df0a9922ae46e854c9153238c2a648a791b615321eec8ab07b920fe45483dc9073229c1ee40c59072031241ec83d018920ee41f80c4900b20ec062400b900a002a3ffc7ff0015202e405800a900f201c00548019002002a3fec7fd001542760d680970aa605e2766c5831d993ef627c8fbc8cdb020c336466989f219a2792c0871e4905ee043817a82ef021c0bb417d810e05f20bfc08702fd02be04280ae9d53021475440b7810a02da21bc39b086d05e604381788b8713ec2e1409b8106026a04ec0830139025604180948a2313e428840d1873e03421e4c39907913a8e3c28ea28d6b1e1435a468b89fa1a2a287c4f90a1d145e27c85168a2b13e428a451389f2144a129c39d04a502c604280b08b5f02142d740998106026204bc083012d17be27c85ee816716440594fc789f23f1a84dc58b20313a9e27c8ea6a133171432c509787f2052c1dc80fea12b232440b50938e4e1fe2847c62b1ff117be01e85710bde1a8c28b44bd8c5212f27fcc5711ff13db6095813105223db269ec0851a79422e2a7855b0cb141f604281f11e4a08ec00c80cd09ae13a4057907b86820fe249ec915127941de30b8fcd8b1e3f32832c6970d3a1d4a82dc58f0c4a3f3212cc25901c941662c883490e09403e0a4900ea09f13a48104dd98a7e3762826c04b09ea205c41788d500ca019c05180a50a3a043c24e904b8522405a823c817105e019405181292087077c11b502180a6408281bc4d720630d1c1c55029846e08fc03b81ff03f213a4810c05507f1403e8078100a013020c2ba9008a03704a411b501780ce019476bc40b1dad40563d986170cad403e00c80769e5f3cbc15d4fcf810615d40e3802b012d3e4e2938ed90b3d3c76032881f917a207a78dced91c553c3e2b880831e353c262fc81290c193b664748e718a82022a715c52b0b3d37660ab808185ba01fe03f800d010136c627c85710bc600f42884da38c023f7205ac0b505aa39da560c3dd0e763b6445342d58af639ca147c2d507f10a1e1478013050d02ce0428059069602ca4bac76b0f9924362788411083203fa3ecc41301fd189e10083f8897b189c3a94111800a05c205ac579010a1f640fe80b100ae016405a890d12ea413c088870d1b4616046278c511fba1fe43f187dd07f212f478487cd0e821dac75186ca92eb15e40fe90271b6124363ec85790af63c746d18c3920611f662bc8975121a1f640c08d47158134ce29f80788fb324343ec82071c021f6410381110e1a38ac486830103be3f3c3d98dd90a863c3c6e983651a651f663ec857902221c34715897506b60214058800d003202d41a687df1f9e19ac2a986310c5e025c3fc8f1f03ae13c420c841102091f66180897506b60c843ec820703b227f23ecc57902221c34715890d060225d41ad87df0dce1f647e74e2b921a36c66d88da29c430b7c1fc490d92ea0444386857b0b2e408c4868da292eb0214088870d0af2189478e8f930fbe409c7e78665040e1f144ba81811c4237a42ba8097002a15a26f4cde9033a41f26f4cd010322374a4bacf1d1f260c042bc902703be04443868fcf0f66081c3ef8de90b0208344ba8e2b1e1e0c047384e2b8a8a0d94260907b1c560bdc7f7c80910c125d6790835b064227f45258a390ca61df424d87d7147e25d452389770eb625643c44f939bd2160478e8e9a915b0f7446288ac9bd33c74088870d0af2368c81383011f9e077c10387b3209a37a278ec1110af215ec2cb8da3204e08341038f211bf6108c5354f0fa0b2374a42dc96910b52b0656081950342374a560ce27030e37fa559c03505152a9601181048fb3021467f866b202a0d34318862f06423c840ec87cd15662b0455287550efa12843cd87d9157a25ec77dc95d0f113ab630a86d31df61b22488c6d30da21a0c35a490d9d26388c2608e2303421f7c2bc85431f9e1ecc3258911121a24544b488bb10d2116411481df0cd618c42118dfa9ce3130482c8e009c431e1c2aa81810cb216ec2f38cbb20862f3a6f4ce1f1bee376626090589ba313e42b8853700623e4a6d8c5811d35368e81b8e8e9b3713e42b585109a8f021431882071a8d36166c28cfd19da06246904d859b0a06140cf8dea9b0b384c0c98dce9047205c2a0c9691045044645c90470a82348c08888b90a82361438f835b060639c26cbc4f9007a144a6c2c5811cf53546043900e92770e6c756490f921e24ec4664ce98c4a19622a0c1110b06160445c854119d2361c2bc8fb9200241945bf90169a8f05e400c80b09a7b07c480d4d078e3e41e267cc53d0b592226814888899d322e42bc8e210af222e42a08ce91fd6154c7dc4ce98af222e42a0808503fa02c402b80590222160462e8c611fba37a2673c68d0515333e028802d00ed33263f0834d0e0d2aee830865c913b41dc0ae486f89822aea219c39b095a10ca2a0c8b9022216042c185790a820d6c437889d19ce33242b78fb8999333240ce81a1199d33266ac81a91991339e0c0808519ce36c45c2cb85033a061c0d08cf499cf18c4103808502f205ec3359071073e37425c2cb85035206546744b859a0606446ea489d830222745c28ce71aba06846c24ce78106) (q (ReplayFast.packedGroup 6 0x3240be51f9840a47de2b4817d23eb1ebc21851f38c4a195a8f8c5110a2647be34b9126a3db0e8413651eb8e1a1b4213bc277005147a6350866884b309643fe51e7832e45948d1505382a6414a8f2c6b50d95478e36d82f4a3c3164405851df80ae01641fc46278b1e02c2310c2050c4d187e30f86210ba623e447151dd8b6219e42e991db8d2a248c47b51d985263cbc4a751d78b6217ec2e98f6b11f947562f58510a3a722b448285fb0faa186432451d18bc21a6a8e7c61d03c644140b651cd80360a2a8e5c8a510fa0afa8e4ccbb1dd51ade38386b70e15471e0a9814107f1471609991c3915a24128e0c1df014546fe4368832a04f05448134f39805a3ce28dec1b7204d46ee0f19007014546e605e80e6a36f03248dac02d2367179c0a88100a36317f42e151af8096160c0f18185235b028c761808aa3571a9c3674eeb810e3baa8d4c65f02fa469e2568924a34b01040325193a326022a8d1c12f00c93b1e19682451d8d46860158096a33f3e2485a519d908a21728cdc30d011946468c88ecca33309cc014519781fe1dd408050198b2202cc7e19018a32b104c79d50a78b22429a8c9cf890a094646417918f8a8202328c6c0ff02021dd479d518b83ea05e28c4c51f064e1a9c3825187a2a602328c2c307218f1b6c12290c6a3071a3428251818db622aa8bfc2ab00cd3f9601d8fe4a2fb008c144506b8b0a41aa8b0c30d056a458477141098a3e3e1c766410382120044081517b905e45e62a09177860602328bac159047d45ce0fa90ca83ef42841a480b303f607dc7e182c909d20e2a8b8c047104220944698fa51196147c77185050a0624be33c82930d5a1d9449789090d2945be0f890caa2db00e41448023020145ae353851ea2d312ac49251678db6229a8acd15901153c7678e88d8a2cb208c0455163861a3b9c8b0c8230119457e0d285cd1f1545764648fa5223b4474046515b90ae24aa8acc8251f4a01928abc307011a45564108ec120e1454e74f8820a2a31644809514f8c5e1d4a8a6c5cd01cd452e7618ecca29314d403c514780a214dc7bc51458006147a77ec829104220247608efca28709140488ecf1dc145062e68502a27f38ac4178541011d44f63fe913b9042024289cc5f90c1d44de0fe90a0a26b1f7c21751338d2a248c46f4ec59d8a4182838c58520e144c6058805707f143562c290d4a25f217c2a6512d89e6011c294880b11a2140a895d0950a0544a62c7866aa24f17642f48752a24b18740b8414382aa050a891c8d11056022a890c80110ba05aa88fc8d3118d44762948ee3223709842825119806217ac87851179ce2235288ac5c501cd444e0198106a22300d418a8094a21f16fc068510d8e3225543ef90d2a2171f7c3325109817a063c0b651079d82028a882c85f1066028a881c70d05560e2a880c82f014543fe0548ebb05e943f61558370a1f71dc42fb50f9803201e287bc24505e943d6463861d114d41b605980b119fe015c1a683f91fba41b2775c58d1dd543ce2c68568a1e314d428850ef8566099a876c72121d713bc83150e9905e0292873c80b11c9439684a8504a1c704043b98281082a3cea870c23d0252039a86fc15700fd436e86d82f4a1bb408403b50db9126239286cc573006e025a86bc129219d43560208eeea1a7158c38150a3849e428a868c53f0c29433e277823ca19b247c49750cb835642aa864c2dd0715431e19e82f4a18b1c2c21790c38d4e43062fc8522a17f093401450bd8c3a05ba85dc721071542e60d280908d4706ac813469b8d361a8c3a950b78c62255285ac5cd0a0d425e01c9096a1673afc30e8171000e229a858c61d205d42be29b807ea15b00bc1678076a15703240bc504f89ae413a854c7df0e11429e1a48f04a14b010405150a38d321ac434550a18692427e2c88cfea0e30104835c33d0149418602080a4a04f03240804feb865a0bda7f4c2d700f93f2633584af8f5a12bc2184fc186663b327dcc00101453cfe01180fe9e6b0b1c16c83f89e37077c4624f0783fa163c80c4efd814a3ac600182f49d3f3b04715c32d1d99351e7608d3d8082332619680a495770e6c55d46fd8b221bf24bbc0511df9211e0c1884692df15ec78d496d8af638aa4b4c5911991259e2c68fb892bf00b47e449578b1a41aa4aac58d1fd1254e2c88fea92a31634838494f8efe3f024a6c2ff1e69252e0c58f3e9293020c783427b8efe09ea357c77f0d5d1ab63bf86ac8a0713cc281450789e6141a282c4f30a0917ee3c085fa8fab1e04758478b8ef61e2a3bec77d0fa91f5e3be87d68fa31df43e847d38efa1f4a291c4f50a45146e27a851a8a4313d4290451f89ea147a1d6c39107590ebe1c883ae87670e441d9451d89ea14724a1c48f1d3d249e0d58d3c924b0e6c830491b8b1e351a462c58d204d22c646288b0910f23144434857918a215a470c95f11c120fe4af883e917b257c492480b917a202a449c8bd1125218e45e8862909722f44254837917a20da455c96911551ffe4b487fe90eb25a443a48dd9236237241dc91b1075240e48d890291f3246c47c49239286249a48fc96f129120164b78804922b25bc4b6490992de248a311c9770c4503164bb80c48ed324543b44681922a1a0245dc9151175241e4ab89069003255c40048d792ae235a453c967114d1ff64b387fc8ed3) (ReplayFast.packedGroup 6 0x17ea16ac04709e6141428182d511d223ac7d292e91b6945ae63387d485ab140c2e28505008e13cc4b6870d05aa4bb46da92e9102a3b04469916b25a94bb627991810c2e1964975c1c71c294b5670a8c17182639ec0e381f70cb235b42ad856325a94ba63b2806500ce102c06c92e78ffe43ae1228e118496092443f42d58e1a1a34023881711aa019c875851e825704ac16a8e111a454b967d29072a5c343344a75251808e4942708ce730a4a4b1c7088e78a44b48948554e11808e149431b8e110bce4ae42a0808b0302061497052e38cf204cc43fc2bb10fe1a52970c6590c5637b295cc04723ce13cc40b88d511d2019428e859d025a08740458f8b104a475c46587650a09384629291e71b6904ae7288e11025639ca692c6390a051cc60fe823c8257149409587308e731c740fb4731808e13cc39880d30e722d4c5aa8cfd1a423fec46485050a061d942e38d2511ce23ac4698fa50a3e147403280670cf2043c2058137109a24b4409894f0c364602692c59d12da18e438691811a493fee023881711aa0194033851f0a3a043c2058137052621344298c6711061f542fd82bb0b720914896473981a6011c27987390a822324045808d0a0a140c18387651cf2064c32185c70c7e167445588e70dba0bac46986950ffe147449083970226031239cc04709e6205c46a806500ce147c28e810f081604dc3bf884d2572319c39c85fa8e63011c3988cfd19b634848a088c711a2232c469881f11d61474032896d0bf204a438684ef0ff6183c3fc87a11e3d1cc66da84f322be39e2095c5250256179c3988cfd038633a2398c0d30c6e13cc3988541011602340c083071ff5456e8ad86949ff7179c02386590c2e22ac70a8e3b05d6053401c8ffb0ffd1cc602384f3102e235403280670a3e1474087840b026e1dfc42792b91ed60e5439883970e72174c896507d836241f296fc625250104ae292812b1b694ae6023881711aa23a403280670a3e14744b6810f081604dc149884d10a6220c15d8307048a023441092b90ffa16e406252dd8d1a43ae35382ab0d9504ae02384f30256232428190eb1a454b6e3158658a1d717142a0808b011a060407080db0cb201943ff86171f4a0bac46d412b808e13cc40b88d500ca019c28f851d026204ac1498d2321d6038406a8503225a231c468824510560aec046887d05d6319c96cc8a725af16dc2fd52d58e0a0c9c76650eb852613cc0458f8b104a174406c88cb227a141415d8ea110ff242443f4d25a1d63492969d1c104714b462b18658a59f1e2c7b184c6a59b00cc0e6809ca59718c4964c1b321554b1e9608fad25254b1628e92c38bf2442a960c19f01154afe948859ca57b05640a283f8a21716348855107a20e205295dc1930c3a192295cc04710522084412880911a63e9428e851f1dc601940878293081604dc4268853125a2294441842705760c1c12282f305f21bbc36e86aca31718c48c5513d860e091489e52b79002209295ac58f03fa02c2959c5331cd547d62c791f4a56307f411d52af8d42145a956c32719fd4aae27781f504754aa6277823ea54f13bc1c652a5a20e239a951c67103c615fc94c859ca54320dc478529f83be19aa94ec61d2537229c473529991ce3b048525297817a440294ac1e301454a4e338859ca523207c478528f9cf639e4946c7df0b1a1894332528b900a20e275bc3071d6d4a2602391e6a50f1c344b74e118afe3842942c24504d14a0e46b88eaa503163c333527f91de167a93ecfad011949ee30e88aa9c2315ec2be8e111cea393c89b8d6aa25307f489452799d82225293bc01900f949d6318817ca4e723242814f958b0614a48528f950a0949c61038d50a1c700dc871524d8ee64932937c1df044549b61938704a25f44bc0b84d3382a234ca935c7a720cd49a60948104a4cf17ac08252658d1a3a9a778cef104d1498e1558386a30316048c0511fa23e1412930c5f90b8a183a92fd07b24bb082c058525b806615cc8ea52598c5e15a292bc04b0b06028a839c50320e60192928c61b0c3214a428e8065021e4942839c5c520e549560d981df1aa1494e0a88614a4a3140c282851d0a3e172c33c8edaa49f14fc03f514fa29e15a27c6c6251f19438e064908921c619b2926c2811e75475629991d4a49714cc7e352498b1e491e1069012a48b0ccc053524382fa469c0bc5241800a0bd2777c5851ddd48fe2ba81bb012d48f68a08e9f118d48ee7609236a473100c3c55237867a3b3291ac3f506a122264448504a3f347e47925233848a1ffa918c8cd11a23c9c40f922fa45e039a914c0470a5248a2917c00100c948b62e28502a4570104914d1a3244f42548a05225895a05f2549d22503ad2a3e5428a8f0a322a4a912c58f040e404a911c9150f7148860ef8224a1ff0cf487f521f8dc2449a90ec57309f2020c8fac2070c6202c467f856900320d148fa817ea43720dc489521983be029a8ddc0412375485e02091a3102e205442d8ec1237548560f190a4a20313d402581e30ffe4402909c85f0015484601b85730bc614cc2884e2185963882907c15b028e0fe283dc0b120f63c12906c4150791482e01180b905160e840725209816e481e105820d07f148162fc851aa0f712c483d5203840e05fa769c02f00a23b4a900c6691fce09fc08151ff864e3c128fec1b723f7)))) (q (q (ReplayFast.packedGroup 6 0x107c3d9848aa7a713041bb53d18c3a06240b650f1805615cc87852ad9d7e3be40b782f303be4ab29e7c52d0a054f3602893cb9e1a491c98d53c98a66178c9bd532b91a63b040259311014617e499553c78082412c1308066a78b15b42d253c3808e147a84cc18121314f062b68fa8a77f02c411e805700b23f729dec53927771c942d643d3825208fa09dc1150fa904d609d83d302694ee62b98510a76f022c7d6933ea5b706ec96d53b5883605729d9c5f90252183a9d8c1a3032e38529d7c52d008215fc41088251d823e9405280a300ce4d9c086849d05224eb62058940a75700dc28b52bfa57e01929d4c0470a5201929d3c04511494e961688286954b00e4552828ca7470aec7af878aa5670ecc6c492b2a74316c42e952b392b64aca7d7cfaf01154e7e0cb81991a454e76020857f214a20b49b3539b833236ea9ccc18501154e5e484895aa72b14b42ce5387817a4e1a9c9c00d23994e462c385a6a71f15f4387859ea71b078c0b5538b807204149c4c02305154e1e211816aa70b160c988538393da28040718a08a70315fc2ce537f8346022a9bec31101214dee2b8850e941b281c504850114194de62c580b0a6ef073c08153758eb61e2a07cc57503a20272077c0f901de00a29b9ca410b3228f234dc69b007a145a9b8c041220e019a7aac399073e3d52243c39b0732121a9a6d371269e4d329b8d34f1a354dbe3e287fa89130724244536da1ca01929b5d0e526cd4d4607d9350a6d3070c2f8803b020d4d9e2968064a6cb15fc05253638afe3ede0208fb701494d8638c86d2a2270e641cf9112a6bf07249aec7c90cb5121e0e484e70f92121a9adc8e70b3d4d6642f88eca6af1504474859ea6ab21dc42e5353824200a29a8c77507954d3e9a78e51062238da9a7c30f061a38ea9a6cd23061634429a5c04101414d262bf80a68153012c2c180a8a68f15fc2cf52398eba48e29a2c8af12d54d0e29f8612a6833e5c281533f8af6167a99ec5630ab64cee3c287830e054ce60208066a66f00e407f480389e6200a93fc55f0aca0fb402d8fd891730dcc45c8fd124fd4cd67608ecca6672dfc7668c38a663408403e532f80220034093532d904202327c2c0411f0907b63ef81eca657077c33353299f7205b2993c02b00f14c969818527264723a4990c8c922814c7e41288cb0a064c762e2865a8cc3012c28f465b8cb6154c33052178306485a98dc07900f60a6490751f5840e47d400e80b0a633162c2d3531783a20c5c04d53158022025a989c1b11e494c46025851ca053077c0ff81f901523cd41939029045e0e0a987d0b101d2110c326530d8c3a4422985c4e7047d244e4318912a613052c274823ea60f140c4878648a60b3eb42d0504b80824184051806700ca1274086835d20954c0e2939292a603053c97fc3b701fd4bf60d2808aa5f7011c28e52f99f66140a97bc193011546ee0978183017a039c4208ec11d7e46ea46fc88311bd4bd62c88f0c857b0a4c15e52f38eb21e227b0c0611ec1247642b891c8f4b18c40bd429f80523f6414f83f88f471e8c3d285688fa7127c3e941fb869a07ec67f52f1865e0bda977c5270b394bb627c85710ad14bae2ba81c70cb14ace3ae878aa0cf128c83350f38f221f4a76cc4811f7510ce0ba8432899310243c58f6309913b0e2bf859f2542029273ac62521e5393e157810f25d135ae941896c81af39dc95980d71959302618a809c90a33b6494941f781163b0c91b412b8096028a06bc12b01ae15e42bd857d0afe30246038e4f1cea35ac38e834919fe02cc106820b05920fe4275838a81af39cc0fb852510a2035a7fdc3db129d214642888cb11d64a4c73c4851808e13cc28285031cf24a4c47488e711d6234c7d2851f0a3a0194033877f025a0f6c4a7918124a20e543b4c3970ffd0f6e49a83d592061f5206bc1f7008e13cc29283d5119e231c46888cb11922024469881f11d6147c28e806500ce16744b6877f021e102c1498e791ff64ba42e686db0d521bbc453861b0b6e18ec2fd890118ce240c441895905761e34122912d05ea0e5c06b82610ed2238a1eac04709e6141428187651cf245042e38ffb07b620547d288d311d6147c28e859d12da1dfc33c8639114e460436f8713127e23fc47083d50fa90f6e3b2804700ca019c205885111a60f6a428c40b0a3a043c09b916b10990f6e473859d12da18e445591810dba1b7c389893f022e214409b83db07aa237a7c6c8d31f4a49424a4c035129107de29281f725d63e3472852eb808e13cc46788c711a2232c40488d3103e23ac28f851d23460194033896d025a04cc14992e90db61bbc46d85b70bf6240447e8883057609143fe82fb072e05a440252e98e2624fc96ac93111fe1ab439b85fa9f1b18dc02384f30a0a140c34687651f1a239c47588d31f4a4b527efcfdf00c93e3631b804712da1c349748f8d102a3b04469851f0a3a1a9c2fc92eb23021bbc30b8ecd182e304c6b6858f25be199425a820b05921b2a975c637251d3e3602391a31f1a36d2974c047102e235496ad1a300ca14747efc12d23ad0b56124829505e907de72884f30a4a07dc16a8f171c2907de31b80470a4a231c46888cb1192234c40f88eb0a3a01942ce896d021e1c340fb86db1fbd07de023852525d6385460b8c131cf607dc8238d6c9fbf229c2db86751fbe) (q (ReplayFast.packedGroup 6 0xec2a2ec75d075d516e20894598ede3ceaa2bc0f303a51df63c8877ca8ab12ac38354538afe3e167c2808aa8a33e6c3be41119df23afc17b82f30a9604427a9c91512b53ad675a826c89931d5c264455d8aca15747a987ed0cc9513e3e4865ca89b01048b28066a8971e6c3be4ec590423b0441488091d8946262c1918888b70644211809108b641144135449864e0e2aa23c77501fa3d72873c2e905da439a89fc303227d26964d389a50051227620c823311390ece3ae812f056a0eca84ec1f1035a427404b80190a9e02c298dc4b1263551160168f829dff0ddc77f808ea8871f8c0ff866a886b1c9421a54418c3a108c9fa8fef1e9950fe20d83f8a36700b493b91b2a87b179c30a5279814e49e41b9543b9c56395aa1cc19f011d50be0e58100886b1c6421a541f86e210141b944359d063a2c73f942f086a35ca87ec1d111d9151e0dd809c886b15f402587271cae0ccc0528ec111ce20d47e8882f1116150421a8cb30e1a151c694919b267e38fc29282d700fe055c0a88e1b1f8a36ea2a3c7271cae0ccc2be870d0a8e386c87e82fd06e613047358319218e38fa87ec435196600ac38680990b4215d4a0f45478afa10d465987271cae1c342d0938f0a4a055c2a390fd00fd50bea178d29086a32cc29f8435196600ac028807b059650c46118c272492483aa1bc3a714bd50c603c86c700ed50be3938e57285e20a440494311c7e0c34a1ac2451dc150c63938e57286223a49c78525086a32cca19c0511d9700bc76554318a8250be39391771cad10d63938e570e1a10d469487251d0639fca16c96d285745e447454298f8a20323e5c7cb0ea5509e15a830d06ed4e9e02193a6a84b02ac01454239d823322a10c1b31e254f4e18593d2a83f19c4743541d9992505e760935aa63315bc423c5871f511c7e0c681e3098204bc42344358e4e395c21a8d7326324354745871f086a35cc3938e5726320104741857f19914c663868ec111ce1c94a0f8e82a5e3332493c837091db00d447651bf8ea632ec27e8e74908f211c11191bf21494ab63e481d10aea353283ac56f1e2d3b4633885a094ef00d418c80989277187421193f5000a4ab2476c31901391bf608e86648b17066c76844358e4e395c53b85530a9e162c01a8083127602544768e6b038a06e40e58e1b1be636ec21a81df0df910d62ba8e870ade3a0c3389417086a4c3237ec6fd0cd602c467f87e300b20d42476c58b006a29dc3938e570ade3a0c49d80950aea3a1c3868301148219c470d81bf11da36ea49dc5751d0e154c2a78319012639ac48d8df308460654501893b1e4212b43354a778b1600d43938e570e1a026404b82fd063239ac53b8e1b20163c5c0d68e871b7637cc30e80bd08464fd443088091e9a3a2c38f88ed1d053d3636d92f094ef29dc29c858b006a026418c8e6b0e4e395c2608a770a4a0bf43868e8311721c641978e8a94ef162c01a8099063239ac04b87271cae4c6474190751d0e50746dd8f170366386c6f984c10ce2108c53b8f4d14d5507698c8e8320ea3a1c2c5803501320c6473580970e1a23b4a0e8e1a91db06040d68df30c3a02f4211817110be23b4a0fc96d1cfd50767418671150a14ac73f50758e4e395c2c5803501320c64735809703020bf4805903d0376386c6dd8df3025e1304211901510d2225c111907503be0cbc4628e8aa02b02f4421885b116a039c0b884590b8a4052819c41b05c120363df87528b1740cc4068e830b1615bc2d3480d8e4e395c4068e3ea83715bc9c850339c7e14e481944c38b1e130aa0cc7f1047d40ce3938e571d06203615a870d27f639fa261c1fd206512ee20a83c484d30bfc15a85a311d223bc47588751fa23e941bb93d300ce01ac26184bb0006010c022812f04ce09a441c8767101941d63938e570e1a0bf483a8371056a38faa0bc181044a33340978e6b039636ea83ac7271cae1c3417e831920ea39aaa0ac371112e3f4444588ef05ea15142cf523ba476239aa09c4230db642caa08c16b042e115aa07c12904595036008809ca75b4184148804101460194086849d27594a6e94d859a809301240f380a2a817054403f5107a20e0192a04c1df025208e2a03cd29061239aaa02c1df280712dc1145083801a420aa00c58127854ffe18391851d9e42e2034c0691cde03929fec57f0082167c9488066a7f714ac4b692911dc54426183808c8b5f01442d74eb980563ae2814cfc3015d3c061998f01011d151e0ab85471feb0c0c6944ff3905e150497e454989c63fd22a3c2fd1846309c0158fcf1d72026474380951d063fcc0df81c5035a36ec7358df31cfe3c1c6b9804b0a8e0c0472b45478c3a433c0ef90291d7a4422003c547000e15249fa842310c24fe640482f8a7ef071418b8094a7eb108c0ca8170a7e715d40dd91a08143078c114886910ce216c76080a70142150c000816c83df03340f78178a7e3104c1e253ef838a02529f6c1a119994fae1de8284a7d306d493853e78586093414253e5a60a4bf29f1c59f1fe6168a9f0c33d26c54ae62bd92b8a7bf00c428a43b388060eca9eec393093222b29edc6790d5d3ff62c883491ff94cae2c1932a9e1320947d2882111a6011c2c080651e1214726cbc56b1b2d4f662be859ea7af1b64899518980963b04469918901490efe1448287049e0efc3a953d58742) (ReplayFast.packedGroup 6 0x457a062c397018913de27b868090770e5c41d483d872e20f2402c3971009432e201945ca16300bc9f346618b061982851c575262d41ae01d91d483f716440fd50498c5a46c2813c1f5216d3e3e0c790b09f07163c10684b3016d3b762ba92cc9db315d487e4d3388e6511a616c47528b5302e01b93b8980b15cc9d54bf9882a4d425e5c76f1db12ede37090a297630e4c1ca8b958db60be25c7cb330b3d2e36271838c970f1ff440a806696673ecc2824b2990521b6c9fc4b258a7e1b4a58fc393072a0c2417c4b17a59e461231fc1b7236d16b6252835687230b5c03f412b8b5a18fc0a88b330a7600b4279812b033e4adc01f8078825718fc59985ad0a7613cc1cb839507222004418812a872300fc0258390825704ac8358c5a8b5b41240958c5b0b0a13cc1cb8395172a012c40092b7106206040d4819f1dde028c0ef85ac95932004418463f8256316c2798397072a2cfc0208801106241c22d6cb87171a2e3c271823a87233fdc5e542e7805a34ca095cb3302560b9c29e8f8f2092162427985ad256e022c01f882911761c6c5ca8bb11fee00b44af8bcb15920e446028bb71dba2fe21c8cb17036a18fc1c84ac985963ce231fc0c9027e18fc1018126872306d41c7839107f21b843588f708c7f048c6a84391819200b41c7839307224c041fc842b02fa2b2431a863307821d4a2d6c1810352067c1c78b17172a2ec46028bcb1fee00b406494a726024082173cb3309e60e5c1ca804b0b061ff440092b7104220c40468ecd05ce149438d85ac82573e3c8248b3309e60e5c1ca8c370096160c3fe8801256e2084418819f011a3b3409581df05ce14942948b25163e2ca486585531dd10b9e1ca84f3072e1ff4463880b0a0618fc17388e4979b054c97f4bb7861e52b259bc1ab03e651cc251823896673e3c5db8b3717622edc59b9049172a2edc59b8bcd166613cc01f92b7033e2f2a59bc57f09e60e5c1ca804b0a4e1ff495b88c711ce140c321859c96672ccc0168b371f052f365998bb7166e2f3401f8ff6979b15fc2798397072a1ff4400882110622f340464b33976e30b47c7904916662c7c6058b24985b15fc2798397072a01043fe92b7118e239c6164b33976e15fc2798397072a2ccc3fe92b7118e239c0cf8b29185b4f3c321939498172edc2798397072a2ccc3fe932d0afe13cc1cb8395100220c45e6c0a50146077c865861705ce236a5dbcf8f20922e645db80c9185a06a40cf8c0b294a2f32616c4f3256e012c6164f8f83264bdc7c794c6966f531459b819f0352064c0d281810a4a13cc1cb83952996533428185c50c864e0447487ff00962e545d8802d204d53361cb8395118e1ff40258b951762032460294a51795532ea628b37033e06a40c981a5030214945e68b99176e302c0a4802d0192532407f85c5077a4d041838be8966f064c0d281810a4a13cc1cb839516661ff44108815118e239c04685030a0a190c9c08b99176e2cdc064907300ce00e41308be89667012c0208b32a98b149427994c5256e022c82480411042150459b8b1f1d7e23a42bf9293298e2ca48b98b24a98b531429294cb25821504474947b1859532e29284f31f16022c82485c510423afca638bb1172a2f2ca64c02d02921a8aa63c39707264492a62c4f300964ade1cb8395256e022a7b8cf710e05530e29e9476a98307cca5fc4d7047552f61cb8391034a03a2824c39707224bf42e69048a7d700e49f5519fa33e4bf2a5dc5eb23d141260d29049104942662819099011552e62798f8aa96f3c9c00554b58ae62522a59c39707221734074466d806e19b2a58c12f01c940760db901ca59f202496754af8ae635ba7ebc39507223f5aa56c393072206742608456a957011c9b35323a6464a4aa54c57b0a564f0a2cdcfb30b35529e0d7842b03e605daa52c1f50c6206bc0bc54a3839646827fbc02d1fed42b60a490aca943161c9e2549f8d4e430433350b99f1242e2a4ed20f00f946ce0a891b2a9373b447d694389ef301447bc5499806214dc76e5497805a403a803c183200d525618e8f0a9d3f3a7c473549382f2156c058487790ee2232a48d22d2115523e0209046a91b03b4014505f89f6417a8fcc011002a47e28d4c575039a032431591a9259148be01f9072909719c429685cd025e066c7e5881f109648baa45c533203d52260d99270a373060c8dc5487856a4fea6cbc5311b2d498e19392629b2f1a846cb4ec98e463b228b9c63122e5521631581b11ff14a662bf92992525520e46388d111963b0440f88eb014a019c1b1859ea5b715d496d4ef19de21412763c2b505fe01047635481a28204da988c529262151fe01b85e3277151f60bd817f01920772a3dc57f25253b1e03388151d82205c4458ec6a8f3161c2d554778e5216b284dc051214d16be028909b263616ba8b4c46d22d151d621c8ab1078a0f34208876f156a10fc55f512f88461b6c8975473819205daa38c6010ccd51be3ca87ba8ecf1d9c1d84d858316063c69d44458ebe11125c2cb851b0951b63ba80fb241951ae14a86ef04f551a63ac9467881a1e2a222c795088a1ee2a32c40f26e9512e24d944a9df73bec4b854639f361df2a28d45112b14b3e414808c9183043c09b4811880a1d7496743af87fa1d8c1d78811114325cc3dc43ad9182228418383aca8c31d5c3c5545f8ec6))) (q (q (ReplayFast.packedGroup 6 0x28ec44e89f094eb1f241fc84e10ff529ce68d85910dce09541738c6b2a1a3c1400d803f00ae34c42bd832914ae29cc53a8d2306420c0451a4a7584aa10e41de8f59149929ce6358d0519ca04bc4f992cd02ba106c20a8ce686530d8c1948067102e205446488d30a0614149e189478eca21be750827b125a24823acc5911a3634143ac8327069a21bc69183210602251a437c0b30b222dc443780b11a62006c02b896d27f60fe447482ab076a23248c1828a90df34143bc8ce5040e0ef40ef8d0519ee21bc69d86711f7e06247d988e911e2171442d887127a2089405c926890df0ef45b881cf29ae0fe451688cb11d621ba516c1cf077a140c28285c50d1a5494083841b27111de60ef8779040e33da3bcc86f030604bc47588f10ef23e94438806b06ce088a437c96d1a611de647488eb10b6222c7d28f992346152c75847599e0a006c01f8d3112da4fec47488eb055623247d2850523461a34a998ce485cf54f4626953d2a1a55241738c008de71c343fc42e7805601442798bdb187a15ec4378c610e1e4e3c47386f32abe0b9a379cc6116322f6c3c1877907e60f9c3c28787182e13c42608a7514fa29fc5418a7314f61b0436386f30d5229e451688a70eb251a42db879910262562437cc3d0af62f6c01587830e8e1cf41f983e700a24bd419382e72abe305c27884310602130443788b917821c349f987cd0fe90b9e2bd954d18b24c8c1738ba690df2f6c1f983e7182e13c4437555f9db20c6462c80952646072c5d3554996ea54f2a97c53f0d9d053e0a7952e88fb11f41454fe9805e14fc7f4553daa7a34dc6249548a46b16449e543f187e248d2aaec4a708ee13c2aadc2d7112155660668028aaaf0e641ce828aaaab0c64aa555498b1e4f2aa9ed50d2a9254f2aa9c53f11214f2e29f93caaa93163c29f9548aaa31c3c4d6554f8afa15ec74a554d805615d48d0809903a20c72aa5c1cb012955260158051010a4f2c4cf8fd8aa8f34fc9c788e911165516122894d1dc154f6a9e8d112a1a0c7c4a6853f1479550e38690a8aa831c34592553d85ae346ca86953d1a7e4e3c477893d11d223243878d310af614fc282953f8d1a1b3c35386f8aa7b00bc5b880512a7a0d2c1a682d7293954f60288ea905ae3cac16b802f16e20144106949c85a70b4c16183f886570ca41958838aa77107c17d55398a7e3ce2a9bc5f30ea554d60da817caa670a2414583bd064154c608c83f8aa5f0ee499b549d8a7e52727f8c7c91fe154b649e86f8aa57188480e552989560d4244ac30111291be636d86f8aa4f198c3fb5525877a4ddaa91c18719995436a868c4d0a4e30f28a6c189025e02f48a654c58b1e081ca62817ea0ff1644103907e9f33060c7cc551d901221ec942836321ed544e30e951caa1b5434624852718715436a8695132a41540e3188ed91f92540aa90ce8f0a5232fa245c319077a072c245551f800a03a28d4c5e71db246a2a8ec1890c9153fea7f87bf0f8a3dd496d45478aea151aa89c5252a26543469b551b99fe0d341a5920eaa33483c30a551785961acc3685515837a4d72a89c58f2795543629685272a1a32e2a88c5750c4a074432c550f86324faa147c2c5051d54362c785270a4a4f2c698550b8c56197aa84c1b906393cae3598f2a912b13040c3842306e6044444a5507819206cc0805505819206d499b550383765406315817aa9ff15d40dd8dd4a9fb18c49dc46f9865e1be2a7dc4a709e14f2e028802b279553e60d99472a9ef37548fec7c50979375632e865b0bca12f24a5c62b23f90a0e1a28cff094e0e22010c94b0042065c0d28dd48043252c0108d9284ef0a0c13b517d802245f2a7ac2cd07720a1aa79c19d0352389aa78c1dd2772076292ec05724b953be30e81930c9553b672291e31d3153ae1038ea920f700640bf4e1389c612326cfc05920f536666cf81a9034a36626cfce130346367a7c4c0911f12140a594c19108462ca4048502ba28240ac98654e986820d1489884e905b60e32667c149199d42e685c9140a9cf49f42cf4e258afa15ec71254e58cc6183a0a0c057041618040638141024d478e12291e2a9c7160497d4aa5877a2a9414394e182520aac03554df825e468c00080e4a7cf0b349f3525f82b6163c028925ea9bb192c32785430a021672a6dc39f073605f2a6cc57d1b99535e08f8119266d53562968039050e0a341558023266e041c09485c500d642549e754d38162080483d54d18a4e167aa67c92502f925164a28712a99b149c99f54cb8b1e081c05854c7836207c479294c5803202c2a56c2d300ed2aee0be82051575517606481b528b9529e064945d80720ef4083545b80a23fdaa23c207016d3ece2818fb30b45510644988f0a8274c1404553f58b1e07f467f53e7876a0a1a9dcc0c902fd4eae2518924a6d71dcc79d51319f8644c28ffc03f23fd048e3c3812307f14d463c286caa65b2fa41838bb0a62f062c0b553118a4e2ccc99f5303877a0a1a22dc30908b54c060ca9412875b11041d652978b064a5a8f8c53323e1473e0c491cea203160c880481186da204297fc30128814b3e2bd9302a59b14b49b550e3a1c63012328c6511e3d450e1819142a21b1634886521d8b1e487293fc583262147562b785aa801318749fa40078012001a8d8c7590f15457e0169300a1fb0fac93f468189e6) (ReplayFast.packedGroup 6 0x99c03583a102524ddc18e55479fda390aa99cda91dce370aa6fc8eb1f4a04bc9d9d4ab00d60ad472151fda5f64ecca554a95a4624f3a20cc57b008e10621d1c04f07462a548fe938f1d3a4b3c74a51fd84aa23a447388eb1192234c7d293cf0a0a1d94a9991fd11d2232428293cf0eca23ac7d288e711a623bc7e894df1d6209543cc8e72a9bf0954a6f51fd91d22324282868d279e17144758fa504aa0c6455291fd1b9a1e646e14a959db2013c54a938f1cf6130481e8dcd025e0664aa3954d102a206c469886d045a165c8fd8e94aa9b04bca558e94aa8f25b474a4a9584aa013c47488e711d623244698fa5279e14143b28a952a671c3ca6fcfed1d292a5602788e91192141434693cf0b8a23ac7d288431db215d401a80850b1e189481e865725b619640c083a9152a37346da8d9524170cbc44a4a95825e537c03583a105560a2a1d4c027049e15a43d186e48747013c1d18a9524160954a9983a92a8e3a4c05a9292aa8f1c3437382550af6011c96793951b9639e41808329200613043d995470a0a4b34467821d117611642119549a912380aaa3c4c10af609543469547102e207440a88c91fa2234c9e7836f27861d947ab5547808e52ac0338129043a0aac36586a72952235445a88c908ba4f3c1d0953d8b8a4e2a1d4c6e7109604bc73c8301200613040cc80b51d261ecc02394ab259a0ca440b881d102a22d47e888d308ba0dbc9e183a91ead54cea99884b259e08ac6e1553398aa2edc80187c129af18b4a3ac5fd2215482e12a86e711ce234c4758fa511d2232428293cf0eca3fb44788871207216449058e7328531f7c74990030ce206849f687b303be192c30b866aa41747f49054a95952a3efe7df896d1d2549a636e86df22652a5647488c9279e14143b288eb1f4a239c46986e704aa3fb474987190ce22a52905c8e911924f3c28287650d1a17144758fa511ce234c373825515063fb46e151fd91d63e94425812f29563a4a1d1c04f07460214877d03d174643ba1d1ced9237e0664260812f0aea00d404283a31e36088a80ac30110d7108c80a43a38c4a04bc434886b108623247d293cf0a0a01aca6f85c50d1a0aac1d0865724160a2c3e29049004e0e741d151fba5f652ac2fc881b25be21b493751bf810a304c877c8e120053fb62bd80472786019c7abc2b110dd29d60c3822c84a3196c8fe8658809f2d140278c96845700d4aaa404f809e13cc1158cc7271e23a44648251198645046508a75198d0946650938f11d213cc1288a75990209147ab42519fda4e3a115c22b16820214128900311c24a4c66148e18aea189488585fd0c431efc3e291be874732ec73a422b994213cc47488f1119221c428285030d1a1a3c34885c523f6330c8a085c71902222c43a9039045629d4128c57b197108ae17f82450ce22d0c59f854b0daa1b7c48f88e1109e25c41158cad098206849f6822d021a04e41d190ee845732043388b41087208ac9348c888457072c17f824500660324844810107420edc1e0812904ce08ac2a986330c6a02743a984670d621a2ca7c82510c4108ae064817d2592107c0ef82f306c208aa934c1890f72192a8ffc2b303c204e28fdcfed207a32027f6c8e91192140c2e288b52a22328417f80d3195a0c742608199074e115c21194750376322258ccb1905153e662ba81cd0cbd2a0e01a831915052c660118106809f013c58c8cc69eaf222c2be86db1dc229d417e8edd19852c669c788ef1fa223a4464870f0a0a140c34685c5163232b4758c4c119cf0cbc1808372963300d476c8319198645046408a8383960ef453fc10700460a3253dc0d90ff9013e65c804f14e529d645586170c3a322410392c8809f1b9c53a86dd0dbe013a53ac8e711a615ec2c886e714f629d48ff851e94e72d049678cc30c4a2edc539404f91ce234c47488c90af6095428285030eca2a0c0278a7f10de146a53fc8e911921414281876516862cfc12a8a7e950723a446485050a061d9447388d30af62d0c59f82550a3a29fe2d8913294fb248c34a4a7591d213cc2bd88ab11ce234c464888b0a0629ec2e2851f14ea000c656830105e929ee47484f31156232444582550a0a140c2e2876514ea32b418082d510dd29e60d991fa94eb3b6466193230c3a3204a2e8c8887672dd41d94a738fbe442c7f688f98bfa50a244ec58f1e091d661de938a87670b9ca868d051a360ecc68895471a3631ac68882b501660c7c4a68245144a3bc417084170826106c34883fb148e28ec51b89f10f1613040978f808767346ca8684f304aa0ecc69f857d0e1e4e3c47488ef11ce232449e85030eb214123ccd38f11d2232428285030eca23ac7d288e711a615f4a5593c325f61aa434a812d0b6224843bccc670bf51d663b28d3f1a362dbc5b986db065e1be445386fb0cf216cc3cc91328767346c1738c6b1a0a54342c883b3001a00e478280b119ca0c9c1a687790e1a227220cc96d27f623a447388eb056223244698fa50a0614149e192fb23461d9413d93a111f224d21d9cd1b05ce31ac682950d0eb21c34539834d113a29d4691832109820c0451d84f10832104420b83fb13e2291c51b8a2507663d5c3c64a758166164492e83bd16e20a3c1fc84e102a6107244ec0b30b22346c6358d0516e23394425812f1a76497453a8d2306424e7c260830113fa)) (q (ReplayFast.packedGroup 6 0x2a0e468881f1dce3a3a40ec2b509e6140c2e28e8f008e3b9c40b881d102a3f444698a831cee02d4260830b114e147c1bb836f0daa1a9c386926c950700cc0e5887505fe09143ff82670172420249dc12f228217340cd923088b3163c0c4893b1cee130418084231506233c45d8458950739dc21181890a0a140c3b285c7152a02d45414a9586021304459845991361162541c4231896311c75f88d32166002485e86dd0dbe00044718e8f120604ec28e493b90d6372430e8189039623b42a988e1118e23344688ebf1dee207c49785c50c9a1ecc245841f0fbe4a7c85e492f877a072c01a8103020e04a4011806b0556543a470c5050a061a342e28a8290d74504794914c80d338a481e8dc9025e21ac74d892f1c8e0ad40358817102a210c46980691c02081c96f85f929c63a3a034ce29207a37244708068925f163c49782072a0524be81e8dc91db239dc0cc8e01065e108c1808111102a23848d1486ba07a37240978575189a312447091a3102e206c421886d10d6391c15a80691c02081c0dd92db1e4a17942eb8025239101a60978183017a01a407383a70b8a544473b486ba07a37242ba858f1db239dc26083010332088c0ef950310d63802470c0471d1d2376032806702520aac9c545db809e34da194c5db065122de2f395248f5f00e43128a2d07f208344a843b39976453a027c2e72a1a013c1d9479991ba238a3b3c94f052604cc79746f3864e1c2225cc625221617f43c387df0fe61f2431083df09e2418a21bc195127510662fe875287471ebc21b404f809e397402783a3083238dc732857d1c1e329c02384b9259e25b4731870d207a36b409791a3259a205c40a868d1192234c9e792fb278617142fc86a70c1e43bc96f44b99cca011c2be88e911ce23ac46488d31f4a4f3c28292fb2956468c348810f119239945ff8bfb09e6475c92891808833329c7078e651cba09542be804708324b3c9ca8e631db240f47288dad033204bc8d18a95102e20542e2885b11a64b6c8fd8de304364e1a20cc0470afa23a447388eb1192234c7d293cf0a0a4f0ca5580670eca1aac97143a3809e383c65380851cba2ff460083a3259e25b4731870d0fbe23843f943a3808e15ec47488e711d623244698fa50a0a4f0c03382698d1a1a9c155832a84a315ec9ca81cd808e15ec47488e711d623244698fa5279e14149e1892f00cd013e0e6804f04a2388c7058269271e38c415a857b1dce4fec40b88150e1a232446993cf0a0a4bec9e185c50d1a17e4353832b0c1e106c170834b215109a64758fa51dce388a128c1cd009e09447168e2304aa15ec134938f12da4e54718870d0b222edc3ef87f9096e0e8c9e788c711a64bec9e185f90d4e434c33243a39c62400c3d98bd717b617142e585cd0c86368419487c11c2a0c041d188b3116e234c7d288cb1fda14121d1c45d08b20e8421190891bad0ca6065904884d315ec47488eb04d223247d28e15279e14148a083190b8a1a345528da084a307340278ed91c2a09545eb8bdb1c4602d40238269271e25b47188bb706520c04128881711aa52ac03392fb278604a415585f90d4e0caca7f868d0c1e375c28285e70846231c6d0818d022109462ba8bd717b6216c44588c9279e171496d8dd708460bcc17b80050a9605c40c0825084d3011c12a8bd517b223a447788e711d623247e888d31f4a4f3c28292fb278652ac03387650cf2043c20582b11fda1a543878921114a12e467341cd809e07343a4873d07ee0f9c3c284ff187a09a417086a517ee0ad49fd870d0d9509a612a879904d2316496788e911ce23ac46488d31f4a4f3c28287651fd909a612a87990f060fcc1f386371db2106427886f2839b013c1d181cd04d10cae38c86ca84d340549bb82b5271e163c9da824505fe3bc413488cf119a234443d880910da3bdc40f8fd704ce4ecc7738133025a3a4c61d8e9528521d9c9498d890a8a0cac87b4269a79e09a42e28817271e4ddc7df870d276a537c9d98ee702523a4c74a92930fbe02d480187f9039611d40814269a6ee0bfc12293cf0b8a4e3c9da94df056a40e443a826707424224060881510ce4ecc773812904d1030628280c11d263a546fd86710312226ca6e40c191a614149e7876509e615ec02392cf25f61ff470180c123ad537e6e592cf1b854ed615a84f3109604bc74993b3008e205c40a887511924f3c12282ff0ffa037413353779c924b3c721501591d223249e785c511e221c44758fa5207240549d98ee7025204bc6e182699d2619c42c782690e1a1c3c74a87df200650a43fc8e73185a11ec0814269987630dc13441cd8746073402751bf856a3d62877c6cb04164ed280ac8e9119214149e7876511d63e9447388d31c861e647f641cd839a40549c78085255a0c7476e90ef1b9940569c78575025e4ecc40b881d102a206c43a88c91fa2234c43693cf0a0a17143b28f9926ee537c05a92db237e39ec70384c1033240528dfc12f237e13040cc830106de088c19381df1d5200fcaa68245074e099aaa6c3291c85537e2e29510a6ef167ca8880b49f330ad41588e4310de15ec9e141cd89e623a447588c91f4a4f3c2e293770afa1b6c4558617276604a409795331dba07347cc831d08fe040a9bbd4df11d2232428293cf0eca17144758fa511ce234c43a95331dba0bf4aa382b5048a) (ReplayFast.packedGroup 6 0x2cc2c8808916822d1465c8c97194215ec8cd830d1f62209433888cb1986141492e900320c6231410683f9185a105c18f8a3704c628927dfca2d233632849188e42945b20a441285411fa23e94474933f0b4632e47118e4327660884a13459792ee165c5164a7388220fe2516c255009e553c47c870f1d2a331c8b8917691f3553c3d7d42b0b3d165e4bb804f0f5e165c09483030b221b9c12a808d2682208441288270a82234c7d288cb10da23a42828a2d0eca3fb403593671c4641fc1b6803f1bf602c40c2926e8b2f0c0c3d7870d176e1b9c12a808d26822084412854111a63e9446588e90a0a1d945168fed1c461f7c80188f90ff2165c05a8479148123e6046854111d230e461e93410b8a4a4c74988f90c1d28b65a28cb914e6325a3d7c0b30dce28b465c8e23060630e461e80b30b220234a738821104a150405a8ebf119623a47df907f24ba1ebc6e188c51bf6077c8034a2d8af648c47c9933f16822d1464b819d030a065c0cf88e9195a32246408cc3119200e4516952a92ef3c1c027938b09e6383c72e8bfd0af650547c591931f261714346870d0a7e163c36986c90c2a182c0388976a82b06040c28197033e378c6d691b71cc512e62c8857b1c1e02140458f931042150438688d311d24b3c73186250fbe2314885820d0bf2146c35387030aaa12e29f7c2d726c14ed62fc860aa717013c02880890a7e3b2c18f8303147947f699e900491731a3436943b7a8564cfa173c03523f902b61db8102809f0b9c056804f0a4a4e2c45c9520a13b00bc7bc503fa07e42728fdc62512a1453e2118f4ca1df06fc07f40ad809e47ec1738c4d1892013c9c5909d2016380474b93b51d1e4fd48778e9b256a0164056914f1b9205340df9313046a1294898514f8b021874279914ea1df4fd46268c490b220d3487753b583fa013a9c5c2e71a6d4bfe7e4817ea0db163c0fe80b68767053419483b3077717b41e18104851f016402b801b03fa2edc2c8905b0c4a17f433589510fca0fe414787530d3e0eea173c04f05ce47ec8364913a5fe244c986506d8a5a14947bc8527197122e60158f7885cf013c17388b920d94e1e0df8094a3570aac8d5490fa282243c97f503f801a00440f881ad292522e645c92b527ea40fc02c83510e1a12cc25287f8a07f07f495a93f52a9e00fc02c83510b3e1294475823d1f4a40fa94ec6db253922e68fd88b8a5c70bfc72448b991724b8a989c0b1003203fc2088234a5ff18742e6818f0c914b8e059859117fa07ec6009131257a07f4276823c917322e4386900b25c602cc2c881fd256a497401f931326ee15ec97f5377987230f476d5313902a231c0329141025208f411b81bf174e2e8c7ee52ff83fa44d646992fb0bf244d2971cc5918aa3b6a45cc6e7246222e2936c1bf0201408e2118a02917302cc0fd859103fa4fd461c8c3d064e44c495e823d096e137c81188b8a4634fec4b682b5039941b602782e720da42a465c51fd86324fba8fdc00d2569459e3c38783085d456e19786db048a436a8a6c1bf047d41b62bd84f3215207f426192b5198600348368cc70b1e497402c909d191218748a6814d1902453e8a09167118d45365a28b4120a141b60fe8b451682164483650ef816642fe95e925d20a142a6015853f1ef10b9e02784ff05ce14b485450b39c42050c03f50a99e0e0d52173c2e71a353b6e0fe87df221a10bc3fc86b31b45254e0e1810085cf0b9c0278edb12a542062739034a02b05347bec1c1077a040a798c94f1e625202797cffb0b3d3ca60238f2892a734ec797803f12a634c253ec8eb21023e9477349538af607f44a982b51dce4fec40a870f11a634fc28f86a72219254e2c7857b042229f4840859f271e1c3469f89530fbe3df2797cf2f0af634c2797cf2f1a220ad42c781fd016e405469f870f27f634c280ac32703fa2dc45ba834b129a091480a94149e5f0954797508191d2232428293cf0eca23ac7d288e711a6011c97d851f2956019c08786790572456ca404f2f8b1e07f405b8d3114fb011c8408d3f271e23a447388eb1192234c7d293cf0a0a147c3b28f2f0cf229f4480508183fa2dc45ba86e7069607342cf90158e1a1f7c2178da30ff13b6e1738edb009d3ca679480669ff7239c47488c9279e17144758fd79f4a234c8fe4f2fa5f652ac08787d49e534bec28f94ab021e3fea778c62b03dd1b5e36b93d69db707f482d85f91a6215ec97d88d711d64e3c4628d3e85cf0b9c6354a9583e24c4a2cdc59b22812a0ea3683c90ede196a536c7c90ff505560178155295924be165853f0bb7048c30942e79e0e013a034d4590205013ea8682e7009e176c0348e6091c3061c09783a714d9207627988d324a2229a246c1cb077a543c011933688b3238c0b8c903027501a665f8e2900d23a5c49d8dc92912380422c8e9b02e2391c541861d1896311c27985050a061a3c7478ee70b02205c40a88a710b6234c36c94e30916044c08a93d082e3116474d893b1b925224700814109e6238446388cd11a23afc77b881f02e22072245c5cb0b8e3b6a0b8c61d031200cc6268c49010a0c640e583bd125e23b42e285510c9a1ecc245848d083e138426a817107f202e402c90be91c3522470084f311c2207673b861d0db60cbc97f8301000a02d486d445992763724a448e010c3a163c22c8e47103a))))) (q (q (q (ReplayFast.packedGroup 6 0x73c32d4a7b836e49c24bbc191030a385230fc1cf26b902b630e861e809f02b40278e6092a714fc765494582a23fa2494c1b12a01249e27381af047123e62f3865a910f1194492480fa3560dc23e8c1c30cb51e5e0a681c30cb608e461681028eb305342f389528cfb1c6476d42ad88422b02060ca7b00c902d601c9052809f0ab4056804f2a4232fc74780b51d3619f41818c4b188e023406088212172234c74b94e30bf2416a33eccbf008e312c6238e2923ce0c0c060c58122c602349a08821104a234c7d288cb2802538c28286790b621d9434a93d71252207440740b59d1e458c723804709e61b9c18191772682208441285c511a63e944658ee300ca14148b882ab056204a43468765016a21bc29085b1021e17ec48089230d2a19f43fe80d901810ab678382ac8b9313f41278028856718049a142ad815a0ab471480ad0b1e01440278e9b016214fc6268c4900a2077c1058207041a38847009539030a37240458f91017a2094413861d108a21b474b85c902520aca2e4c1df01ce088c2e284b7098239dc3e495270c150ace7f491431c8d0ab62c8804f015a38a47478c4d189214fca198e472336209c4369091055a04a40a88dc9032e088c0ef951a855b02b471490910eb2013ca198e472336209c436882511962114414880910f63f44410830d0b22312c62380510f2e33fc193824521ee0bcc36f86dd06e60dbc38682ab05660ab4a9c8dc90b9222e428347998c024cba2e4c19709e614042e485d104da1cec07180dd0446096402693dc8f2f3134624820b041a388403f4759809e02b46268c492866391c18693410b8a4bd41a6834b2a3103063ac8dc8815b030405685271cb9030605685270a5a030465c46af8ed61a92060c04f015a149c060870f22ee20a4404870d0a4a166474a808920061f7ca1987f91c860c7c1818c2d048a2c145848aff247225647cd87d128961e5c17c45978d4e09a613491768183013c05685250a4e03042cb852d1971165e84e815700fe0aac0288e43187230f478182cb05be0c9c814459582a222da1bbc15128790b5605f80bd0f31030605685270a5a32e40278303018109a6a9688288183013c046882910120304056852701123a5413495451c8509a60568527009e0234060954f187630dc74a8825119620a4404893d104201442798fe902a2370c13485070b92174436d8ee10df23d3416a88a704961abc3cf90cc84d30b5c414893d0a4a54fa060c0ad0a4e14b40278cb90606023441488270a823f4443688e90b22149471180c10b2a4244711805106e60ddc19382ab19fe54e40ef8dc3032e08a2060cc3d18723b4474988c50c4a1c64801910b041608343e287bf0bfa38843a986b10da102b60278977018209a405643b38c2a5384369428fa4fa4cfa134c2690af63972134cca71cba0ecc38684f304d239947fd859d076e221c14785052326231c46994a925f61ba42fc88a70c7a165a443c817102a150446488d30116140c97d86430bf2165e82d8e62851f1a3417e8ee3055609843658e370d4e52a446a85411192022c1478502876f02349a08821104a17147eb42698766011c04486e704d20edc28292cd118e2344469881f29523b8c20582930b2e253415d4597910e25121dbc6e70b2e0edc41291711f4a09847714597918e2344469881f29523b8ca55840b04c247621dbc3b70a0512e635394a8876f1b9c0e6859d0116190c73185c506124d7c72841cd91d223ac8ae81cc84d30234410882511a63e9446594a91dc609a428243b381120ecc732857d0b3e539c47488eb05fa15044648fa50116140c282868d1e6e0a3e2e2828f1cc61a040d48dad154a3942147c5c5051e36b44938aa51bc60644728428f81c2062c14743b38dce0ecc72e428f80d60a3c6f143b38af64c4499f93fb29ce09840e640ad818225dc02780ad1c1e329c732857d1cba4b1c95c8541011606040c2891b1bc502b60598e5d17fa3004707857b09724b1c0c0819d030a065c7318e511bc636b4a9585e702a602b2128c1c90cb503060278977018209441d9954f1f3208442cb88f929ce0edc516c30d1c850ece37388f90e1a0ecc8bb8821104a234c7d288cb0a0614143b2954722c64dda1d9c6e711f21c341d948f98b2e48c472182b523363c0c41283271f4a019c01f906c8b2f32e4650933f1f5a466a147c2ab22fa2a52128c2550182013c4bb828f2a9e23e4386870f1d2a331c128804722e20234045830f06d239ec03384e7102e1fec46487c90a06190c74e43b78b3e23a446485030a0a1d942a0808b11d63e9447388d327f6538ca558a7d0572043c070813711ea4e82147c0c1009e25dc147870d07660c0c3738255011a4d04410882511a63e9446585050eca3fb49bb43b396822d1476d428f86061b9c1db9231187230f404694e7105202d47e881fd051e41b4193834b069a0dcc25b83b3257a08e21d9c1c90382165c749428f976e30e461e8591011213fc0428019001a007414785771d260ecc2cbd0b91b850ede1db8cb88183013c4bb8597018228b47ccc70f1c9a3a548b18cc6945b28b48bb40c19f7e0c0c3738085011a4d044148821104a209c2a085c510f6234c7d288cb1dee23a49d9850502521d94aa38f9922c6019c61e8e23187241fc001812f04ce54cc1d090030182040c19486550c413efe3738fbf0e1a) (q (ReplayFast.packedGroup 6 0x4fe7f6813e9abf0a9436545f39c5a064c6eb413f9abe17cc9eb813f1cee559c73c91b7036e55aa8dbd1b72ad737b48d78e72827f13cc09f81811f1642c62e29586827f0b7401682fd2b72312462683071c8e0ef498193eb21621a34011919322be03fc0c2819f027e3804ab58e96ab730b74adc95bf2326022c3468541260623a4a3d95c1860e3922adfc185033e380c1838e492b7b05447eb55b985ba56e48d7818523261a3498195baab7316548db95b8ab770c1c72155b9860e377a9ebc5f327ae357aabad565126955b61de93eb0046054407f53d7a7ae376470a53d785ba0bf49eb802d1c52312462681c10292138c1c18077046a006402a80530962457c1fc5539905e3b0446488e70a06190c9c053d7a7ae464c16e868d26060bf4045854111d24d1c3868b8d294d4f5e16e82fd2ada0bf416e818127ae529e1838e0aa7af05242718b8d046a0e0c38681df064e4f5a2f9cd5f2a7235b416e85f323261a3498195a28be72e0c5bf8181030a067c6a78d832b4617cca5355399abe35b417e95a305ba4fac00d90ad1ab548be2a094269abf48bca9c8e771abe09546b6857f182a32b460895b51ce2509a6afd22f2a7255d46af55b58afe5394ac69394aaeb39dc5fa8cacaa730bf4aba95a31ef656d45fac57f05fa54e4a72870d270256e4282958d011651342a0826117e9563610a821d220d48be91795bb1c2a39dc6b6857f05fa00e4168957704aa305c60a8cad1822509c2a088c9011614140c0868d2b1a0a248be8129027a09349f09363212e39ec19384d70e3a0e12adcc8c711a23b0440f95b8ab7748bca1ec3071c75357e1838d5ea45f48bc1de825505fa0b44143868d0a0a231c46888cb1d82207c47595bb287a2f6464b8e2917aa15fc825543d877a00e41688285049a070489d8fe309c6121438e943cab770b446ad8d7f27b244eaad8d3470e1a56e2a04d1a50afe5024051522fa45e56c2adcd33924c64182adbc041267215fc9a380a505563b52adac307194156c628295b12b4556ce1838e44ab6323241838bf4ab574694a04934a97eb391c2bf8bf4a7b31c3438e93d91b0d48bead1922f2b5615fc0458541060e2fd2917d5a3060e48bc7054bf597ea2fc4a138ca0ab57391c65f8261289948be91795aaab5f16144698ec1197e167cab28cb8ab5b31cc7718d78a69701049a58067064e0aac1c255ab860e39240c991731bbd56a67609060a45f2fd45f88ca11c8e15fc917479783be1e5aad3c8151dc548be9179426ab4b17149af55a3860e358aad0d5771e220e32acfc6612b3b1a9c29f86ccab3708244a855999006565e3468b248de71a9c37949358cc24e1492b8ecd052a09ec0b88934ab2b55c402a8910ab270fe4ab4838b2b2312a4383540b8a7e502aac7cebb05ed563628285030d1a17148b6558b91721412ac4c323070d56063469580aad30d0cab455878a7e494aac1c68d2b0556161899574ab070b74ac0c727164955fe0da90aaaafb1344810557baa8249baabcc53f1da555de1cc839d050955d627293b2aae7077c92b55718f0a1b42ab7c53b272129b62728a6caadb4fac00d8944aad70fe4215894aaad30d1c1fc5567a8f63eb67d692c098f7065c0ce8c7aaac71414281868d0b8a558aab2cecd0dde1982ab1c03906260ef40e78a7eaac30b241c35555a6a255528d3c2c90da53b8680e894b234e3b829dcc2072771557e1d088dcaaab29cc14543b38a720ecaaa6c10f23ad551e04688251f4a14e49a085c510061a341d94a73873229caaa2c7c903a554fe046854111d22084760857f1046429410c9380aa7b22dc09492ccaa7353949a35533862606f48be8f248be74c0c4a585df0be61a64a96c42d0ea554964698820aa431c9c365550d8fbe5432a8dc51b0a3e01348eb550d9e221fe2795c0591e55541639386d2aa0713941c255018e12158c3598f110c02442aa72c57f11d2239c47585411d823e9404590a504264692997c11902b921de43b9284a1934cbc86454e18aaa3ff2a6fc72707154f9e0d481911bfd4ece1688727071906ae0d593b2a7470c4c9f344e9a7ea0d140fe9167256a01642c784e88e6310349d144e9a57a44c427487309fc7138c7f154dd86260e12a67c00101d152b64668f2701d5524e35286cea41b1dcc90650f5a1ea4502a24d04f071550f62558358a20f0104883542b8f061c22a14c0230026041aa13c817105e412aa0ac399073612129ebc57f268e4a84053406989d205340e185e700d223e29d9c0c9212d4e2e00894cea6ef1894995500f8386403a9aec88b05e94cbe1c384e30645208e046882323494c0e1899302a277138c89d52f9874e39da97ac2cf21bd49f63c187f8a4df15fca73523183de0b22917c8c9245b48b49af51d98b0a0cf477ecefd011946ae3d987faa2e317148aed2f90b3d450e2b68966a2770c4c1c6510d8d061dac36950cd8d3e1dbc143506d8b8a49ca341c6d30da21a0c352505383be08e2814d4e5047904462118191022244ea803c541119242627fdc2ab28913fb639390788b5715642a885aa82a7054c2f686149eeb17947ba4fd7877a54127dfc4d51f331f8c3fc44f7849613da1d9c72507651dde1e185ed0eed3b860db950a9db715ec7944b098a0a140c346953c960b3e0c8124aff803248ba552c1fd22192a56211811082ab01440aa901894fb) (ReplayFast.packedGroup 6 0x403e6da81a91b953ca664086811985357e0c0857f09e6010485885050a0648b42bf8ba1174a372ca9c8643278e4a449c04c1189e60d6c6af8c11197e372473b81a31db7464c60a8f8a982313cc1ad857f1822464c7c5808b104220947608fa51db630541848cac982b022c4128fa510421d94020944d234a03041308f289823304465681a3190130462bf84f30082403c0d18c11182a47649168502a3b3010427988d11192207ca1391a52672095c06a880aa01f0c246da4d5f89e6357c8074f29826238426afcf2903920bf4271941523b2313465f8dc9031638041838e471abe1a3428288c711a23b0440f95aaa3b33ca40e482fd09c650542bf91d9168a32040c58307191232841688d5f070a1a3434c869f064e14144638ec1014e077c7928929019e54b2916c0e101b646947db82e3902e0b8c3ff51d989c6072491690b18082231c4688ec1103e5022794c70d0e3a3ca48c9808b104220942a08ec11f4a23a49a38c4b188e32fc74d8585278d3ca638e8f291896311c65f8dc91d361614183833d284e3edc464905381c2140a794c71d0e1a15fc9a388e911ce23ac4648ec11f4a1414281868d1db6062c07091a5198e3224183833d1942029c16881df2a653b6e6408ba1174a4f1a244c489061235b2244c0691a8a1a046c18b8316fe0bf42718edb0d1a464c0c58d4f2b461a6434f8f290ea610b43e184889e53033ca524edb98e635fc3408d831db64f642798f291a9e062c807d5a51f153ca65c18b7f05fa568c6afc62b039207bc27182d1274654cc1c281f31abe0fe276dc8e911d615044648fa50116140c07094ab1af12c262c3937682e34ce4205858324fe4f0c92b8ecd0f02043c149849d02e20f72095c40b0082418405182910255250627787fa8a8b150c2a2908c91eb091459443b78af60eda441c6d90915214e42b8136827f4cfc2bd94a91e521ba440e4069827e01a48589340907b023441288cb0a0a20844698ec1268255d4937483b9bb2388a3e8c08d104a232c282868d05ba55ea236cec111a655d222dc4a30715059e36d91d8818b00b4807406980d204fc41d883d08da20f41688cbf011a2084412854126823b0446988cb11d214143469303195a059c661947b018a325a0b3c5050eca17142bf80d30c6e116c64b804902cd116e01c814d0d461f445848c890f660e8422d483d85a20d6c411808d025220944658b09077a00e4411812926821714279808d1042010412a88251f4a4ce4465850508161d9470887fd0172040408585b510522024069808911ea174c31b888310a620f409b815f04220762441c08d104a3e9499c88cb0a0a208c20593410eca384444182bb05223b1247ac40b1c2223dc49188830d2a0aec33d829105e920ee09f8c732a8e04fc3cbcedb01190ece046953f275d01a609f83b300d2551c236c729011a208419fc5390b0e16942a9932b197104ae086849d128101a61d9813f01a601a40958cbf192e02342bf9567104220949a08ec111a6232c02485050eca059e8eb9385197104ae06984f30112208c0468041025220a44108825268222ec76088d31f4a232c2e293390a0a0aac205876502ce54fc0968e471896311c157826304b604ac3fe87970b6a0c9c1c58387096e0cfc2368637107611dc0ec8e7702be115c4028497107120ee0818471064511b68eb93851d1d0cfe0c0819d020611c473b416797aa38a45ec93ae80d301a404688210a8223a4062c4ef206a56bc66340698422034c2798823011a0104410882526823b0475f8fa511964ce4282840b00d24adc0b3879705220cfc7238c4b1d2e096c2e387fd021604dc42688a5018a125c24e90bc867f20844698211275e1dfc3308c3a82cf209446585050eca102c2e288210252084406984f30c6e070c08181671c8e096c3fe85b50216174c47a813682cf2084760905282574d040468825119614143b288231f4a4ce420588211d820104279870d0e3a49bc74d8e4718961614157825b0d1e418405187fd067e04342da83dd107220ec48f81670db2229a034c08d104a232c28288231f4a4ce4205934110423b0409480410422034c279818108da01a43cb82910256138c9698e471896311c74b825b0326171c19c87fd02164a2a969c57f25a504ae41288cb0a0a1a347d293390556208446986cb0d4e198474981a9025630549d78e768f2f4184766857f1d1d01a62e281290302040c3cb8068a0a715fc98f80a3185a414a3cbc089064611fc3e84069904a17147d288211d821e5c27180688f2f1e5c9a5446d904602344128fa52672102c465850510423b049a0804109e61c3438e926f1d36391c6258c470b0a0abc12d906101461ff419f810d0b6a058494543b3827e31cc236935f0122209446585030b8a14143468fa507654d7e23680911db720944658fa51042234c6398d7f0a0614149af8edb1af14d7e2be83b71af111b67f6818101120234ab5832326be356c0c2819f1a9e360c236894aa6bf4d042e2935f1b06064cac3446d88da4c7aab5cd632ad635b40ce81911ab6561e8b98d4eaad735fc046854111d24f6441288cb0a0a561c15582632ad6356c0c2819f071a28dc6a78d8308be252aab5c4e32ad60e12ac3c08d104a3e94ad6556b811a20a440493410b8a0c9c87b85451f62190c9af8d82827f0c2409f53d7a676564a8dbc1851c05))) (q (ReplayFast.packedGroup 6 0x1f4631b80d30fa13f7e4698fa51fbd1f4673b80470a5213d47148d370fa24df441088251f16464c4698fa50d223f7e7ef94e2a9231734a569140a87b3a0ca138aa18a52011ca1e44258ffa20548d14205874e0c1498f91e3083e1084212833704090feea5b934a840b2ebc05c80bf017605fc48f8201040a20e416483fb056e0f140ae8aa0a87b38a469b91e71b91509e5d78cbea4c7091443d880904ce498c8f15415946e12ec4f85409840e53f29ecc4231bdd4c160649534a4bf108c98f51f98b02451e02387270c1618542fc81290a46018c84dc6a705561b42786c00505f53b3e2ba8085247e18ac0dd91f8985706e448d48b98e4e22e25e4c40d05752ebeabc925f175e426c44e8bc918552f9e018914697930144a4c4baf80a252646ec925f113a2f245d7930516b52ebe92f889d17ce01442c794cb1e1a2ebc1938185060e3b3a9e3c1b321b1497e92f808500a24f1c9e8c4f900623f629e3c89d18454f1698088e6a76314d4a2251c3874a470a9bbc0310a6a483c03c535f93ae098c4ed534b83320e9c072531f848a2e5288fc3a704d93ad60d183a71d6a02421a2c3172a950a7e0428345053d2276982889c9fdf3fbc0b5489d913a01445a8c2dd1e65227688f889d005e2d445a7925ea62f2e9c5d183f8a4bb163c92e511fa23e4c1616e9552a4bf0b7429f925f00fd447e16e889d0b1e3c341a0834504aa13fc29f911f00fe2dc490752d3805e55da917c3051ced48b629f86d0911322248f152198e92094a43ccf2710f1483616e924ea3b312ec03f51b7831637aa858c19f236d403e80781a52161364e3c3860e9b1b36340c881a91b2546d60e791b49f5b06140cb8d949da70c1c5f94c7b9f5a4b3a44ec53f11392a1e05e9316945f1c342cf489d85ba3b4c63d84ff113a0d041a2807f223e483c1cc87450ea22fcc3528a87145e098c52e489d80a22272767c0911d9e478a3e5c7c30f95463e9b98a4498f7149416e807f1da613fc84d8c7b06820d1488f920f0e8a1d4475186a50e4e1b3288fc7850e7a1d24a494c7b98f6139416e94dea1c3065c84cc19f1b8d422e982808c98f714947698c7b0e4e0b74044958898f7149416e909b06821c9c63ad571122105c663d817118e9401e1de87089f730ef4a6a470980721c220b7c16b02de001479ec54b05f13b6e76d81910352380a76dcded032639e24bbc9771bda06746eb4d5f8082468a60ac15f0012076405c800120e53046184943c97eb4ec46d0819d1b692c262b68b091042231c84c4929a41a0a12166c2cd05820fe20f9c1f3085624a2565cc81032e325a53fc3091c2920ee0f18fb927a1208e411819d035238b2411ce15033e39e23e8ce77033a38a2384c5050a061a342e28a7e8913325c0cf8cc2876745044668f270b9a40ac05e81df21c10cfe1d38aca839b15ec977405f84ce000402f80e482e331ec0d18c8e81b715ec9ca857b11d2239c475854111923e9488e81cd0a0a140c40e87650b8e1b5a034c0db298601a406d817105ba0cfc1d984890fa238a40cb95812325122603480db02e20cfc1d984f3091238a40cb86811f163a5c2e287090f2f0c2473b47099f8a20843128e8f235e4cac70081bd2115122603480db02e20cfc1d984f30d021c242448e2d032e3f147c591931042150476088d311d24d1caba8e928e130b742bc88250a82232c4748505268e1a34aa045799f8a4dfc70a448980d2036c0b8833f07660b7424485792b2e464a2bcc2dd02e20ecc2448181032e062c6eb862b0af2231c4658ec111a623ac9a394a72a2a175c2f2883b2aca198492b8ecd1c621a9c0ef8327176e05ec79e87088af314fcac544898afe1c3438e934711d2239c2a088c91d823f1404585051c62062c3468dd7294e54cc19e921887670b746d08dc92ace372c24488e90766463a244d3470e1a14fc36886d31b861a9c346911f0cc10ece16e88e911ce15044648ec1011614140ce81850d1a36d46ca83071b5254cc0ef92571b850cfe6ec80da82e335140b894c31afd05c66ec8d5b032e0b747e28541232623a4346853f27b21b4a06dc06909e612243cb80db1902325c0cb8fc523263e2c41085411d82234c4748171197e1ca419f4171a68e55d465c40db80d212243cb84f306b6010406d83b3104602349a08821104a3b044698fa51196019c282840b0eca30545d081711b850ece394804109e60d6c1d991e70d022f545ec8e2d0a724f1476d857903024764a4843b39b422fd40cf83b31b952fd65d28ba12326513404582610a82509c2c18dc2876701040c28d950c560ecc032821d0a722a121d9c56d05c7401c40b40db808201a41ad80db05c6479c6088e2885c72e846e48ba50765036e02084f306b62fd48f38e291db615fc02091e717b22f5427991d90a06038406d91a505c64d8a5facda1174237245d28bf50afe56d40458255245d1e5e6a28c731ab6479c0238d7889133fb403484890f2e13cc1ad808d268220844128fa5119614143b28d5f197e372441180412672102c60a4d5f84220d6c41e8cb9182302349a08825119614143b28fa5104213cc41180412672102c6088c15a1d60302608cba1174a4eba3cbc797091301a42448c111e5230546e486811d2d305602084f306b615fc6af91931f16022ca2692b7182a15041308ba5284d357e6af84e3201e1a04858c1a31cf1) (q (ReplayFast.packedGroup 6 0x38a4105c4b9175e082c63543418e4e4ecc1c3825986823c42105c4b904b2082c3334a87a59e1b6c47488e711d6229c4648f8c8ccf12e468245798c62081c94044b984b22ebc0b884b91902160429383b718f60b445d784f5032e3f147c991931f16208441288270e1a1a342e28ebf11a621144368cc314da163c31286cb195a1a9c28f851b000217e430786670252077c10380e50446322421d8a868973149c02384b918f6479c95c85411192022c9e785c51b963eb4a8a8bf48973368416885270b021a04a5e859f0e1a38b45368bf50af2464c410868d11a612e436554bd91d223ac2a088c91f4a022c9e780e12955033e0679048a7730b44943425984b205c47948d28a50f14cca824c9191d625b212cc17104b2324494352dd8ce24f92943cbaf1e5232ca648c52b251232445778dba992314ac9448581258e372a12cc171175e09646488f2985a233663938aa284b305c46d082d11c362bbc71681a5250e0962577c6a127912a8e35085330da5096697e882111a6386ca5486a10d4e53b20b8c17104b234445d78e0b1942220c6d4425982e213fc5d78259040a2ce45e88b9d11062d9212ccaa304b22bbc0b84b0d8e4e29b2577cbaf18d6082e02385270b022dd45b88ce5025e4c8c8d192cd1a7620547d2868d11a623aca5494e312da1a9c2fc870d0b1e189433386cb041a082c1644acb808e149c47488e711d623244698fa50a0a52a496e80669547341412cc17104b20c1c31d8527175e160437394e71f621c347948c81159629b4a498cad074e0c8c5588afd03a6081c96f8aef0c0e0864551463b98f6149c27a804725124ae42a088c9011a44749e78505102a1a4412e88d30ffa538c286c11323ad09660b88259076f2ebc64b4259860e149c1db4171a77205c47238baf194214ac023825919b233ec097850d00c909662958e0b251236a20b8d3b902e20964a6f863b060e341231dd4df0c763412483c3a7161918ee29580470b0213d40468fa729ce2084412854110560aac15b870d11a63e9442288e92952538c032859d0d4e1dfc35486e9021e23942db85fb120a240c47f885712c6245c09b878d0cea18ec30d8639297a238c1d589070d1a53b629986cca9bf537c18394eca9bf537ca76c52b008e14348d18ce48a1b14ac2c08fa511d64a4c69d85330ae2178c9e485110d3a1a5c0088b7516e21432a6fc52b0b024b1c04692890a663c242f18dcaa9ab060407551f98dde478a12cc2591c51438605e913c84b3096469b450d897a195c3df90490ea509666e493b902e247e47bd812f21c2011c2c084f50dce0244410882511a63e9442291a300c614941558259017213e45d780850e4e55c436986d112221a9c1fa83e300b20a84291815d005217e42868610a3f315c42f194d51cee47e45ce8b9b0a664f2434b8511002252928fccf7b032e011c04888251f4a468c29285e3012220947d2882111a647e2a6ac5e30b020c448088821104a234c7d28533228d524e1e68773292552de0089048a9270f341e284130d961d041f186b482e34ee4a138baf292631ac2c08baf02e2320464b8acb19863f1433888270a824f9477b88e90e1a4a4c29284e51d5a17148d5864e9d5b13945d78b41168a1fec7df86150c1604742fe8ead0d2e1f02566c7c10ff505c62c08baf03ba05c46408c97195a330c7e283a70ce2150447492930a4a52dc56684bb0c2952de2f483cd159952968f990490f95524e5d785710bc62d145a084198a664f248f9869d0d2e182c3df8418a0f741ec05b543d83be4b7aa08cc1d04094ee670d8baf19663a0c6dd8d2925f314ac94448838a524a22102ce831106081492f8033068a39dc86dc58109ea3a5c36d83052912436c700525f9c520814a1385291b923a5c097819b0b9a21ac8a08e01119a3c9c48d80eb03724be2102c2051c51411605e84231002223498f4205a84e011c29484f5040923d6404865f860a497a102d0a31cee15d481e8c471892312c6e4812f03320e9c122830507f63bcc05c80bd0d221a3c700862b03763c94102817d095a223449288450cbe1714075488f8302428c0dd8e77190e0c141d380bd08464c7c446888f108a217c82294112695220e741943d292623d44418d36a45f16e447ec80511fa17ea41cce771a6a3404069858109ea48bc36d93b9102a231c41c90db8c3a108c4728893263d20e65b18b5f055b14a428185c70a0a1a3c34882450db6011c2c084f500ca019c099812d055e20e444688db263e186c15648398a52140c2e386db008e160427a88d71002494440290db067620e29dcc6db245e39dc69a858109ea3be44539301263e185c679937d883e081ca7892709887044c2454ac19886011c294858109ea1b9cad986db048a4d0404688291042209440488d3114e1ff47d288cb29da4c7c9e194e30b66044c032850506760cdc3cf86a902661a445604883808e14a42c084f51c52311c6258e972582067c8c98f8b1042209434788d31f4a232ca718065103a04b444148f5975e32546348cbd033e23d42c084f50db60c1c048882910422024453931f0c2e187420f9305190d23d65d78c69192a32f40cf8e7726fa20a441088090622160427a86db11ea4c7c4538c87083e185c9dc5493a87a509c0238d3702d3160427a8f7b011a1b6c1228829104220243fe88a7263e05a420f894b1c01) (ReplayFast.packedGroup 6 0x22cc46388e7295614149ca82210d1a557c22b42238a5202342a092b8816b00e404280c9203a252c0db84ad073610c43a3873f0bce02d477081072a56154402c83c682e339dc17e804d01a605c46f486db0a52160427a8d37188e312c700901116523e2c8c9882104961d94100c0ad114d05c653d804c817f2d845b28039019240740db82010bce3b84083854f0772367ca95404d975e013464b804d1b4205c4543804d1c1602fc7858e1b07ea05c4026852b0b0213d436d8223214630ac6eb90f51c59088e0268a871c16088c1828e14844701345438e0b04460e9c70a422384460fd40b88a87009a14ac70580bf1c5a4504467872724c5088e0b883f5150e01347058245008e02fc29584f50aea026c0dd8223060a373c05e87fd101644b446388d90b8a1414a5494e30d1a1a9c2fc8ba08447088c70a43a5918e460a111c4f5111e375a05fc04709ea0bf418b8e15111e375c18b80850b1e246c04991f4809b2a1c1fa81710446013405f8baf074a3c2c65943a5975e0c5c63f8cb2817f1604023852b017e36a46e5929311d2239c47588d31f4a538c032812d04d713d412291810ffe187491740bf8a56011c2c084f5025e468c40b88151f4a210c43a88d311d652a4a7192930efe1aac3548e490db609142cd87ff0dde0cec1cb80bf01764f8c2fd8901120a248c45683a5056e099c13582fd0d261d94a6a809a8b37222c12282f505fa3c2c743404d975e24ec640893b07ea149c543858117122e2c0cd86710b9a166c4879307033645044668f272966186430b854b118e234c46788090b9a091402682fb083e2ebca628c88809b160419b86ef0676147c28d8001009a1e0407491c30bf52e2e111893b175e330a5c4cbaf194124ee1fa852704462a1c49d8b89171625b49fd88e911ce23ac44588c911a63e9428294a904c21dfc6e585810db62ec440e4b8b87ea2a1c111893b1712011c29385811b964a4c47488e711d6222c46488d31f4a1414a5480670dd21bbc12d826105e92e2629385811b4e2e245c592930db62aee47488e7157623aa49dc0470a4e160449d91a3102e20547d288c911a623ac9e794a929a217443bf86a90dd21bbc724888b09ea09148c082fb0ffa0e4c3cf82d4957723247d2881c84470fd40b8822324222ebc372c5270a5632ca111cbaf04461b9464048898d221a3c056481ba42232ca372c22302e2428c2ba858109ea2ebc3728097002232b40cc881b191202f4211912f1406185c791865c903718ac55d8f248dcb088c0b88a87175e06ec3728ca121462ebc3938cad074e428c373949314c11b9685185750dce2ebc38694931942322465683a7132a02142c78625084615a41d18a58844705c411181bb1235088e0b882230dca1d3e9088dba8dcb05c4543822321461d3c37288e88e9f0fd40b88a870446011c851896d0e9e205c46a806729520aac35386ef1b6a36a418288890d1a54823a7d0a30dcb222c6da8d950cbe36a2344c2ab2a41088e1fa804702e22a1c3738085025e468c40b881510363e9442188c911a621b447594a929c625b435385f90e1a2e9427c90d9006e06040dd858f0c4a49747ff92df0cca4bb40ef820d0f521b94111874f0ea21a2425b80d1059250941c54ba5808e428c2ba8085174a163c8fa8e3f1cd623846f94ba5825e4b349e7868d0b8a2e865d7925d0c1e548416d815c950f05c418a803505a255dc5438bdb06812a1e5d78dd31902374c0b889490aea52d41fa858109ea36ec6e58ba517422a1a6e9c17107ea0c544a48575006a0b44abb8dd3175e2d141a0459b8ce2166a2e4c2d10b91374e2c080470a56468c7d288eb252621ae62c834087eb21ac1fa817109ea2ebc6ce8c951c122f4402382051e160bf418b8e77111e48746e9488f848a4112435c3f502e221ac5ce8da5040a3c744478e3d8a4a51fa63fce3d21b1223e0b8886b173a0fd46d282051e160c5c73b82fd21b200dc2b98baf18fe2e6c0dd8d9108464c7c44688d729c617e431280850b1e4bb433287a923e121ae1fa8171111e21ac4888f1da1b23c2c18b8e3da43a075a550c5c51815223e1fa8171175e428c435891121b22a844478c9e954306ec73b84f5008e04bc7238e01048a02f41fd4911a82238f2435c3f502e2391c626925e87eb37247148171062a00d41689577296a0fd44888315006a0b44abb8baf0a522ce41a043f5975e32fc1688171129215d48888181296a0c5401a812f1d2e3a0c1fa886b07423804142801b2995244660e8341a4ba0b441a045c9810a420c8be85c91e0a3a8ca9043f59d2e5244741420ba95a140a0b8c20b175e0fd46348ce1008e3404097817112222bbc693852915421a349b64bf58b1e532c103801925fd2a860b8891107ea082c5778d27175e31a42948aa11a012a0e20a8a8295430b445d78c6919c204bc02395210d4e3c74a00491184160fd46708baf18d2340469a89112452349a488cf2902e1199e103866a87eb082c5d78cbf07ea082c55044b99042209446988a71f4a232c92843f582e2082c5d783f51e5232ba1fac17105a2082c333852507ea36dc350950487eb05c410586670972149402382d10b021b9c5d78fc51042234c5fa86a1183a1c9c36889110d4e0fd41f1852302ba3eb62fc86129f1b17f42fb4bf58a4a0b44a82466782e20b44105866719b236da333d2890973)))) (q (q (ReplayFast.packedGroup 6 0x4c7c9be8c8888433f1c66140bf804602d402680bf0b022ebc92581691986122442843c78a4e32ca011c023016a509c5d78cb3175e05a463d8cc282d32ebc63540ad9192401a011c0bf016a01345d78c6b1966008c65083070a4e2d0c59f863701a6160427a94e72682023441088251056234c4658a7b0a0a3224348868f015a2394374951a80472ebc0b48309004632b20b4c2d1175e32cc2938581011a179c410882511a6232c30f8a7b0a0a32b4644868d2a421a9c8a28b28817f509c05ac0bf009a496c05f804d00660d1481e80b50b0205a429594891cd637cc7438171a78a4a4a0b4c0b51d0502fe0b483c7017e01340b88421040a14ac2c092c707ea1a5c25c88e90a82570404644b9a58e315462c859f0e1a13941948acc884317ac299852b10463c2404543c7809a05a405f8171078e08142c0852b0842239c46994e311d63e94474804701a613d48c08d111a76091430e8065100204b491744578d420fd2210d2931a750f1e06983f50d42344469182450a56011c2c084f51a7619c494983c711d2239c03287ff11a64c04096922f29c50fd601d85eb0a6614520b8c171017d0f1e36d852b102e20547d2888b11a623aca5485a30dde344419dc30521ed02fe02680b502d234a42c0852b258e034c1ad8c211d0e02fc2f3861f1cd50ab62fc85c282d31b6c05a8047009a160427a8169055a244469b8f7b1c8e492c74b92c1033e20a4410913d1012229c05c931f0c2e187420f95351c010ab61028e828047073c1de83130072179c168810700464faa135c3bd0072011c7718065055604a479f93ea840b0b44350930282d302d40268e7702d2244469b835b01a60c24808882910124cb405f8525104a3e9441088d30b0217ac8a340bf861240444128fa51042234c4148809008e160427a80bf29c6147c7718065048a478c98f87810d560adc09687fd0676108c2dc928a82e3492c02641699cee02d4026835b04aa34dc05f852529763a0a05fc6db008e1604184901110522084412880911a63e9458f93c300ca1dfc355812d202e0cec21082f6816b013405a80bf028300cc1a240bf816a013405f86db028205a40b88c7b0c7639220b4c6db0b0213d40b488c7114e185c7f84169a79e171430f414182d20c4c10281411a75081629480472572232414f416984aa16041ad83c682830c4c02381cf1f721a34a9e40bf816a1b6c27f804d0b0202fc0b48205028105a602680b5017e011c0268d3702d2391a05fc0bf04d50a7e1de85050a06401c34685c50302459446e426b86261b6c294804701a6160427a8e9705a24fac98182410d1a141446388d3114e1ff4a7186190c3a044c47e420589ea34dc6238c4b09724b0205fc5292ac6234440f8529008e019409488b6816b1b6c2948047009a034c2c084f5016a40f405f8205053e39e494988e911ce23ac46488ab11a63e94a5494e329561dfc096925104d62f8a14fc6db0a52011c069858109ea0a7c94988e911ce23ac46488ab11a63e94a5494e329561dfc096925104d62fc214fc52901a6160427a8e4918a6315c1d49548840b40f418a82550db616041ad83c718aa21aa05fc0b5009a39dc05f804d207a39dc86d8e46828339146228204817f44444a483150366154405f85290b0231246268e012602231c282925d0d1a0b4414f40bf862a40f46228c41068102d6026835b016a05041fa80bf18f618ec11183091c7102fe36d85290b0202fc6908b5316aa2aec94940bf81a61b6c2948581017e4a4c1e388e911ce23ac182888b1192234c9808fa5176252a43bf82ac817f14a4069858109ea343c5b58b67075202fc67a43a9860a1b6c1d443f58db614a4023858109ea39dc1fa879729e6404495b8821104a234c4538fa511964f0c3bf9251158239121fac8391a19050605a814102e231ec11183091cf10f1e294804709ea4a4c47488e711d623244698fa5279e1414a5494ab00ce172c3bf8133103a38443b441718db614a42c08d3b252623a447388eb11923e945b78b731039050612a80b50db614a4023804d01a6160427a8e77028253cc95b8f8b0116464c41088250eca234c7d288cb2786538c3bf86a9103a05c20a0ce77009a00e405a86db0a52160427a8d35017e33cc30e93010a9a2054463885f182902fe2c782070c623f24a7e40b5809a18dc05a80bf02820f1c6088222878f013405f80b50282348c36d852901a6160427a8d1116de2dcc1828a7b19ee0ea6211931f111a202446588a9279e222428241418c6e1b6c29480d30b0213d412a81412572150446488ab01164f3c28281850eca16cc2e988f311ee248c34a87330c45092e16895768283011c2948039010a2dc45ba82d10bce163c31281410652092c2a8829f0d1a141496688c70252234c89c94e2853f163c01c94f50512420c8be824d053e4822125c2d116ea2dc437386570f8a0ea41448699101902fe31b8529008e013406984f51cee02fc125819d1f16022c8c98821104a1d947ef424b809a1f4468640bf84aa39dc31b8529009a034c2c084f5017e37a469b8f8b0116464c410876511a64f0ca7186a902e3476c9d040bf9cee14a427a901d129606dc2568925017e067498e8f8a816b01340b883230c6e0bf411185290b0202d467b8d23030e108c2f3824b1d7e3be44698b9529c600142fc943d02d5092e2948047102a) (q (ReplayFast.packedGroup 6 0x3c2c86c88b7063a1f3432992ae916f0e6c1cc8a5b14ca110c540488f865a289a1a2c5eb222503765fe80dd17ae0d145bf4841810613e401b8fd8903b17ac6054345868a21040c288b7103a223c045481d85fa207245bc3451082061404781e310423b0492b8c38911f21040f18345030a2084760925728a62cd2420c88f1872012c1a2857f116e210441048b7977e023c0c088889167149c034488f98720d1417e83a9168220763498ed2875315fc29594e5103a1674ac6808a868b0d141d488b70afe210676080a303be20464478bbe875322cc5b88345102a210443388e7121620441d48889177d0ea60c083a9177a2cec0d981b900822e7c60691a3025e14942968c1f1816407c2e28bef12230e9c07543a9977e51ec292867103020e6c1cf81b3037223f460585c50c92193c30b817f03be089411483a9165a04bc5c848fd87d60fa41ef83ed262e308c4258b409023239c4598b71068a23f44448181036606e44088c5518724b3c61148118a6a3c2c17e94b510e63a9c605868d0b8a0b7403f812910222e7c6068bef120b091488f48119216239c433857f07360e643388ed1044a193c518822d14be29ac54b81e9087e204247ecbbd17664b3c5d688f78ae63c2c86c911911e70c5c0eb48b396e20d142ea8bbe868b22cc5b883e907da057c10781e318aa23cc5d180330e9a1d141cd8399143e28741a28c130f9a110c51148f38afe02f48e788b7809630e2459c3e907da057c10781e307362dc450f84232146304a125c315006a092a454c245252d223e1cd839f0b6d222631894da90d70c240b34859874e0c1457e48518b1a41a241cc39d0732421240ec57f104220942a08ec11f4a23a4ad847d1905220248c24693859e4b4a31dc5411192207c88e40dd81ba2f5a311c821104a234c7d28533084b147c84d806681bb2ff406e84250c4618ec2958c388c47188c31dcbaf1681188e311863b09f2021401d8fd9007e1e5c1cc839f0bd6041409480650b26008c5bb857b102a3e9446988eb25261a4c5b4479780760e641cf85eb020a041c3bcc1290302456231dc4f9010a00ec7ec803f07362d74a048bb3030a022c4128fa500ca04a438446239872188c2c98023008e18ec5a48b7723460d2440a8fa511a623aca54896d0d4e550a31dc57b0b26008c1cd9289258e2ea45cf83490ae2178c31291f30cb253acaa24623975e164c58e8b210c462cd40cb857b1f5e19c459d88c50ae2178c3128ff9040e55148f9442581ba2ff45d784250ed21de431d8797168118ee1cd839f16ba2e5c3408c350c4a480c31d4797975e0fb41ef815d0af6011c3cb8b492346205c40a88c911a64f3c930851c8f2f0fac1f483df07da4a2498b47798ed22cbc5ac8b93251230623b4c769165e14ac60c47698a5a3d02212c0dd17fa0e6c212894b0ed22d645d68625030a022c41088d318322ebc5978593004615ec023852b0a3a4b0c6144769873610944a5863b16e11a4e023857b0c4a4b1231dcbaf0c6e30e45a08bbf0a4e061473892b8884b2dc45d78425165e307c33892c10a8223a460c857b0a561672212cc5518f630e206ecbfd073618ec85090a703be003406e84250b920fac1f483df07da4c5c81e834518262efc62a8c391846061c21192cf26b242f2212c42517fa3c2c18b857320d61a4a384c399073e499a349d0d92422075a212c39b0b9103765fe8baf07be0fb41cd80d302ba0374a5a85731e160c5c2e4839b0732109409789f513ee1a4c1d3842317551a4e2c98c0701ae14ac4fc442587360e645938b2b165a0bbe1d3842314b103765d783ed07be034c0ae863b214e00fc1a4839b0b922d041cd812f130227dc4f980dd175a306405e852b05de109206ec39b025e27dc4c0839913ea14b49b388171192140c06e82ef0ffd18ee2c986930b2618ec61f4693804630e231dc02318b9188e5d78b4700462cd22eac1bb0859172631894c48b7301449e845b78c6205fa2d9c76328dd166e1cd83991406280421d8a04897302f48e744898c6206e4a6d442d8c56536a210c1d10aea513a1d4c39b073210fc2268b0a868303242169534853f204c47985d4840b3f14413886d032e48820b4c859261902d605c9114809b2ebc0118c9702d2013492d80b50a5605a40268033068a008c069858109ea386c70a8bd917aa081470594890752375a102c169009a00cc0118e1b207a38b41a28e150b021b9c8888949062a06cc2a78dd70b924c041d24169975e008c64b829f0046013406984b9016a05a453f8205294d0a7e05a8023009a122421083411a0a386c17e852b008e160427a8bd917aa38b4a5382d1053e1b6c06d9303118e1a34453863d232512e60118d04891302d42958023009a034c2108d0502d20bf4a5381cf077a09ac70d90950e11108605a8023084201320b4c52b008e160427a816888430d0453f8d04868314ac02380d30b0213d468281699f4e0234a738821104a234c7d294a929c60194374810f0816229c09b85b7017f1de442640b59c52008e011804d016a00cc1a2903d0b0213d45d78cad19862d145a081a1017e0bf41828341194102fe0198baf0db640f46618345195a5224644861d084623948978893000a2e52011c0b5009a008c05f8525175e05a421083f50d423284183906b0aa617ac7e38581175e0234414882110121c9c7568cad2602) (ReplayFast.packedGroup 6 0x2344128fa5119614141258c1309c60bbc0c9848718a90bbe1c7839b073228045018a0504c6109c1fe8067098a4e9c45f424b87320644500859b13fa098c1bf89fa82c303741cd816117fa092c5f9839d16fe40fc5df84890d26304c17784231746280c81e819518a91a4e1cd8399062e27ba244c3eb07d20f7c1f681bf038a4c5c1778c12873b03740b08bfd002e308c2bf8041073a231c4688ec1103e028c9b381df21ad0e7606e8017184614b41f583e907be0fb49e785c5073a06fc0e39317228231521cec3eb07d20f7c1f69113262e450462a857519d1058600b8c230a5a164c1ce839906b6013c5bf857f00820cb4052882f106223247d2850526721a3415582b515662fca00bc3eb07da122404f857f002e2ff4196816116820104052882f0a8206bc1a2cbfd16e2242c046416182c21c245d141618912005c5fe832d013e03740b08c55068a2d043498b7125fa1d364108ec126651a4e2b991a1075a07149998bbf182620bc05e885b00110d160b08c550912005c5fe832d0afe027c1f583ed00ba0104052882f0a824bf45b881af80b621020b0c489002e2ff4196857f013e0d141f583ed0ae205845a08041014a20bc2f1854100b643f432c88410302022c5b841618912005c5fe832d013e03747e78b7122f64cca00bc489013e0d1427c80dd07d60e741f68399073e005c4c9802900b605845df83ad16e206bc500842d18aa069477a8ba2835f0e641cd8a590e9a1d140d781b118261f34531843f09de296a1d6c57302cb06b48d04161868a0e6400b839b14b203740b28b7127ee05820b2c3990736005c52c83eb07da122404f834509f20e741cf89930052016c1d68bf31872012c27a857f02ca208488441659d82028c0b1816522790eb6349831302c3108c6094017891230e402584f50afe027c1a284f901ba0fac1ce83ed07360e7c00b802900b60eb417e881127ee0c4c5b88bf3048a02344108ec10ffa028c0ef8839177e02f40b2816117460704501483987360e7c4c0481198260d141f583e907be0fb43849317074e2fcc16788388e130d1406e81490e110eb624480dd0e9a1d141cd8399073e3c2c3498b7117e60eb41838c1314720e9c2218ba314924da43e643ad809613d41f583e907be0fb41cd839909c612140c081c1035e4c5c8708bbe802f122461c804b09ea0d6c04f80dd04220e6c0418087132e2dc45df8423084e304c271899b07fa131400b898d05ca0eb41749333017a2b2200bc08316e2005c244804b05fa27d4a4c8b40891320445bf834509f20e741cf8085005200fc2dc80dd07d60fa41ef83ed07322d0461c8bfd0a5612245f982e1056a019c40b854123362dc42b990d914523c5c0e29317074e304a244c34509f20e741cf8085005230e42dc8b41007e122417e89f529162dc2244c39d07321222408c34509f20e741cc839f16fe02145d78029007e2d0461c881117e652d45b889f505fa0b441424811868a13e41ce839f010a00a461c8baf168200fc06e83eb07d20f7c1f6881105fa27d45b893f7207e15cc6098bbf1e2e0bbc98b49f58af614ac04689f3904220944698fa50a3a019429985f90252184a408cbaf1682095461c852b1e162dc4769853314790d161a2881116fd27be2718484902300c44f78b4100820fac1f683e907be00ec98b803d17e615fc1838245011a208476080a303be30e427a87fd017a20424f7c03716e1017e001805e930306bc0bb48fda0760dc2177c39b07320bba3cbc1f102ed0d1600692b501bb164c1f583e907be0fb406e835b11fa02140278bd7184613e42dc8b41068a3f6401e803b17e60b8498b815d056a26021a2c8fd01ba0d6c2c9804f184616e45a08bd7068a00fc61c852b25121e5c5d145b9810a16e21a2c34516e123f65bf80dd065a0d1406e88fd12170c0c5b848fd81ba0d6c1a283eb07d20d3c1cc8a4d146a0c8421c831f04aa3d6452b407180e201b401448e38e021b42454c57f1a79223e33893230b9a150c98343d58af64c921a2c59301ba0d6c1a2888f07aa22a41f483df17e6238c2788c3918462dfc2938e2b1d82239c9c7903518b9238e015839d07320c647ce48a98056020c1ef839b073201447ed8fd9234202642ac8999132a404caae899d0876013c5f28a77180516d629f8a5287ab0d1461180dd05fe09141ad8593071e13cc0278b1b18722dfc02585271c560cb44178831111623243ff88d721ee140c28285b5270a1b7c36e876511c6044c1ea488f968222a45f98345115203741ef83eb06b60b8461182b506b6164c1f583e9009e0d3c4478b7e916f0cb476148a981ba0d6c1f483df115213c41a2874d0e8a0e6c47e8bc71806130453288b70f9a17542118bac91fb03741ad859307d60fa4027834f115203741ad8593009e0fa41ef84f111fa0cb45bf48fd87360e645268a4f14a210ec60948a99db20d141158bd711fa31521a2c39d073200dc485834506321226350828c868b03741ad890b0ae621041f583e907da0d14028834f0912083ca5188a917862dec5d5832d03c6286a454c90b10820d14028848917ae0fac1f483df07da4c5c61c8b7f11522efa1a2cbd701ba0d6c5f983df07d60b845a080dd07da0f7c485834502ba0ad45d18981825e27ba1a2c1cb068924ee29591a29217304c06e8bd706b60fa41ef84f1006e15cc3a687450982))) (q (q (ReplayFast.packedGroup 6 0x35b4296884b1b6a2a1481e8e790312282c1ad8c17182639cc06b804d0a9e024c58d8e7a96e3078c5c5484b95fe164c41d8cad16d60d6c296884b1cf215d406b8a8495ff27e46f68593107632b45b586711cf215d45c489491c7527e641d8cad0a5a27e470a8aff0ce239e481e92db1b6a171409785031ce6234440f94aa95ff2bfc41d8cad13f238542968181037606cc73c888f1b692bfe41d8cad0a5a2bfc9c0891b1ad92bfe41d8cad13f238542c98b6b0a5a305c60988e911d623247d293cf0b8a2dc46b68aff1b6a468c0238e7295ff00cc064908928422bfc080854f082a534a5b8c8eb1f4a20ec656852d00822e2c8d181df1aa236d24fcc83b195a40fc6b680410afe06b4296904711924f3c2e292db1cf217346da814d00661a8a41dc83b1c2a055c4fc8ded03ea2dc40d6823696e339cc5c985930496348c0348b9493f320ec70a89f91b6a39cc5c98593049635b42bf8b711a4601a40c58b9e96e320ec70a89f91b6a02f42c9824b1ada39cc0258b930afe13cc7e78b911cf2231c30e818f21ea3afc3fe82f1205d20ee7398b930b26092c6b6857f107636d49918ba1172e37b44c98ec111ce16742cf8b7117122dfc71d4ba1907636d42c9824b1ada39cc5c9857f1a464e7c0348b9f96e23e4a5cbcb930b26092c6b6857f107636d499193f31cf120ee2c9824b1ada39cc0258b930afe2e7c73c956728f6348c47488e710b63b0441d8b96973f40f431f8d23235e37b25cbcded24aa028a5c8cb9313f23f3c6da91411cf127e65c989f91a462e446ec8e5093f32e5c73c85930496022403489f91ca12e5e2c9824b1f9e2e4c69180691ce62e565b88b5d16a52dc67288593049635b4386870f16e239ea4fcc9f91727149c73949f99a46164c1258d6d0afe45cc6f692f713f2150436a88e917252e46449855517222e4e2c9824b1ada15fc2cf938f0e1a39ec5bb8e72972306fc0a488e71d82410c2c9824b1ada495c7394b8b8afe01049529394971339e481e8db51ce602f42798527171232b45d78d6d048a44025c4c0bd008e468c919881696f700d48048e79222206045bd4b7fa22225240c085751cf219c470a8b7b837e06b42778db5076637b25b8ce510afe2dc474f92ee96e32dc4293857f16ef012c3ef858d02131c1c38183270d4e04225b8c527009613d4373857f0daa33244178831119222ac46b85030c724e142fc928e96d7394473b804f1ada15fc2968b710b3e4e3c3868e7b1ce62daca5492fb0d4e17e43ef910b0b1a434a5b8c0410afe508c4734b6b8082236446b881f106e23ac033936506c625b25b4c07f14c6463413c80fe96cf13b48ba41ed8b1a07b25aec3031ca12d568b98de6907b149c41e4b538a4e0a3a5a3c157168714fc1c84b418a6e407a50ec8e9143a239a59fcbaf29292cee7889030966b0ad4033422390c6088a597c49d1ed92cb676382b505fe1494932928496570ad499c4b298b3e4a448d24b278a661b42590c6e323e12c7e0df91109637429c02b83490e3a0a0cab04b0b9f4a232c88d933895fb15fc02080a51ff64ce2566c0670d4e0aaca764ac98af614ac95f4ac1833e44fa55dc52923112ace8aa92c0946300ec5184a978b0a4912543d12b23492a06018914894ff14f49dd4a63802243e252dc39908263f0a52ccf87270911f623e828894af004400c807a8027006c009807a94a70c347244a4f917e0d42526c4a5096208f251ad1230a0d28c629785eb1b350d0631a8340945319ec8994a27832e3d3c7e248f99e5a070c2438c2d11f1288e387920a943f1c3c76088e71da1287642d8ec11075286e02894ca93f313cc30e89f893ef20bc46a88e913ed27e6453882125ed27deab2934693eb072c78945c9a996081c2e480592a5233fa4f7c62522161f7c2fe86210fe5266e387857d0b41265e0dc88ec815f0144057499383c6495a062c5f10189260617f915a82371dfc33c92e08233046408d80b082e7348466d818f19d903c608f817301e2443a485c4f90ae239d245fcf05096202c244ec02f239a01f2449c1bf23410ea629583a905fa54fa431c52b0af64b1a2e0c56f28f104862e0812101a1210601a8c08907306ec315857520121974a60938a9023218c449908c8f2f35aca54475183be25523a6c5330c29121e0e1814d090d05b642d816c8e1315cc78b4693848a108c05e800724263e3a344cebb23c5166e38794e6898b15fc8304489805a3bd2243c5e70205121644e8068885b1a9c552442787320e7c01990ee873b14b49c792a121a9059e1818166871f174443741b1836210b21a2c89b0c990bbe2e2816182ae434200bc01701ba164c1cc839f184605845a0824b16fe0bbc5b88fcf0056315461c8527068a2ff41969333105e23248a08ba3037e3bd21a2c1611682376406e42ef82c22d0406e8dd9002e308c044859302c22d041258b7f17fa0cb4177874d01190bbe4858bfc84972ebc027416182c22dc400b8c2305de0374296806903fa05845b8801718460bbc29680690496060404588251f4a464c346875107d6428435a8c390d123b8a177c59317fa013c1a28b7f104215fc6a3424b82c22dc400b8c230a5a03741cd839f00d2092c3cb8bbe849705845b880dd0736092c5f982ef1826064481142ef87360e6427183130909092e00b8c2302c22dc4296835b1636037410882551da6) (ReplayFast.packedGroup 6 0x3cc0ee4bd399ee061c68248a397a6228c66a819519c5228e0c688a297a7068c6c6474387921d0c0684bc985420a9c6e94bc58c8e19145454b5797921d5c5ab4925882a128c70a84f1095e249439387f296db1d6c3984b579ebe1e225a6cbc5169a2db40d08b56978b2f14607819d17a52f160cf81a91789385611882331c2a128c72890ab1e4139462ad8c298abe30a2218c4a3086138ee02c93789c731e9c8334e15882a128c1e4873f086138466f68a0b0c8228226f6ca13151a190c54c4de98dde21ba55fcab9157e190455b4de784ee4daa6e9c0f729190a5e14d8296954314945504dcf904a3e944108ec1275936d699588149833064c60c4db382ae42ba6d3c157249d2da60418c068fb301fc53187d916d135b629f8d6c9b471b8c2b446858ae61a126b6ce2117dd35ae71093309aa30c743364c298aa630a269ec583270a2ddc2fc85632215348e2c393c0961318945844ced8dd24f0a084c04b0b060422656d2c1033e417263fc02b013131762c88051016601e403d88bf023250fa625c719206a184ca8b8da2901709e45e74297852e00a2378c6f1093e1e2c7b387d68f330b5ca0545db8bd6494a1abc29906ad0ece1ca839710150b660c783b2858f055c86f82d9058e1e640ff85da8f33437c0ab9167047a413c26b80790f323cd2624c7e3096219aa61fc55525a130e63ae92392446256a61ac6db21fd1a1678a8c0a84a71a14129474b81ae108c6eb44ab8e7e1d2c352445b9e4212ac22d4c299e4210c4064863515f9308e2b7956e983f15fc50e947a983315ec23692f6982f495c95081cc982b445c3304c1391924b92608cba311d10bae40082eb0a990bc61788f8e981b0e9c52e4c098ad614bc9c84c07806e300e59085730b1a2f8a564c0471591242e65d890a97e74cac5f8c563231116962c385a485c70b8c032446da972464c7c9846d10412fbe03f807b00aa483a5f2c04b21812f8e27c925923e12c862aa8b2097b30d3475446338c6a18cc83245bd8b7e16f40be4bd78f2a1ee45ead34507c92f3e2099458978f0e6420983f88997133c1e784ca97871d747c09238977f3c640274b8789ea011c2958b86977b15cc8d04bb3856a3b8a5d6c19f032e36ca5aec30916b916ce22185b29073428c41c40238422008a5d5c2c51e551dde34f8776877700e41dd4ba9845e55725d2c1b321c52e8e27a918097430bfca1a4b9f819248925cbc56d272113de36e84f6972b07fc8fd4b938b1a47f25c8c53d28652e2e2069460971303745e74b6b802e312259fc58320992cb62c690c495fb021c8fb43bfaaae0efa50fcc7b2571035e50f80d70a7239da50fc0d7277639da4f9c8210115212e2e5886e8a2b38ac7768b2c850f00c435082d70a2a0a1ca368fe6907732ec3ed870283b30bfca8e40d781ae39ac0ec8d2310762d044258b3f1ad9212e06b8e6b1ce60764691883b0ae644646e890f11cf2212c70a8671110614d475386970bb217a401b84f9182e304c8e48e7b1136394416e807f00f6181402a86b5151d226e2bd8a1f1f81220e0eb90d890972d046ec94949077035c73581d91a4600dc41d8e151096402473c484b995a035c73581d91a4615cc8358db50a66407c71d8c0b0b8a20ec70a8e73008e15ec27a90d9030206b46f682450c3a02f4005880b11ca3bdc36d864d113639ea41dce73195a011c29580d71cd6076469185730af620ec94988eb1f4a468c441483b81ae39ac0ec8d23242239e20ecce7301ae39ac41d884b1c2a0764656852b2512218c6da924b1cf1076670a857b03b236d47e28821104e3b0477b8afd1bda2dac6b6804b0146077c318895513e52dae7e288271dee035c7358dd11cf215ec57e8ded25ba2ebc728870f20fe39ea57ec57b01ae39ac6e88e7925ba19c48d794ef1ada1ecc5d78e510e1e400c73d41d981ae39ac70a85351ba200c404485eb02a23ef457e81d90202040c00c877300fa48048ca4afd81ae39ac2f58fbd02a2374473c8535006215ec06481050ee62bf479d86110826022c2fc8f391042150401f88d311d2148c76886a723d52bf606b8e6b0bd628be3508fbc93e748dc73d484b907639cc06b8e6b109632b45f38d6d1bb244fc728484b8af6035c735852b008e27cc045483b9076385406b8e6b109637b476d818b0ae2220e8358db490970604847900f007605342f586a29077060406b8e6b042225dc847882281af164c41d8cad0a5a2dac06b8d2300d2212c70a8e73110631ec95c8db51cf215040458a7b12ed212e2c9883b195a2dac29680d71a46212c03449f980821ce619e936481af1ce42be80d71c2a20ec656852d13f235b45c488cb15fa23ac5174b898b2620ec6568b6b0a5a4f3c2e28b711cf245046da8b7f89de2dee0a6914c96e3189497549f9907632b406b8e150b262dac425cc1309d11ce62c9883b195a2dac06b8e15182e304c73d884b0e7235b2425c57f107632b4296884b0b3e1c3457e93cf0b8a27e257ec83b195a164c5b580d71c2a14b446388d11d82207c2778afc93f320ec65680410a5a035c70a859316d62dec71d89f91bda13cc9e785051ce62bfc40a91a5267204a412d8b710ffe20bc46a893496e302e405e8db5006649b257fcec111a624d2425c83b195a14b447488e711923b0446993cf0a0a24d473940d78b2620ec6568b6b042227e46f68aff16e2)) (q (ReplayFast.packedGroup 6 0x28523a1d46312b11d065ae8d1a85031d6c3b08ae884f33e6ca2542778466515a014d46d005215d413b8bcb23e509de014903d1505075e206937480530e6414083f31fba00a407b8093094e39e40eb82a3012d09d673b8cab0a56399a037c35925e500a620a809307320a041f98fdd03ae09dc25d815d0e86154413c8035010601bc0148275012909e625d841507921dcc3a08035012a09e49b08eec8e8712ec2dbc035012d075e07981d681270a04253801f124a16dc2a9817b02fe3eec079880d0ee612ec04983210e851d1e06b83011a35024e049874385ae45f22dbc281094e2494a36874304662f2c079880d097600bc3a38c0f114614fc2db48a384f202622dbca570b6d1d1e31586568e87249414084a70f4918d63c483599ece512a0b9c1810502129c492835902e651cc31a8bd301ad1a6634c80d7034206546eb472d8e5a190c3228b128e5b2c443238b148d33035c71681871c0518d614084a702e639e415181811e2505ce1ac8281094e39e4492817287270cb444a437d8ab2157c3354173897610540ae802f03022a0c3d282a3012e05ca1acc4db05010d460c08bc51bd90b9657b864715f50a8e2a785530cd50a0620a801f09e2394453940ab869e47841a8401f803e18d413b85510aae10541408de7054602ac25d80f717920a5ca9042a39da6181c4928b4d0c6a09dc1518273123d0a9e34386b48547007c140854f1e0a007c2a88557082a18d413b82811bce0df41bd8e730d950a067698607003e154c2a7828100b239e4332411186120442140c01f0aaa153c14084a506fa0a8c1c9933b06b10a065a682a704aa0b94140835b28da3be2153c2e5082a0e649b58f3b0e7a3c441539520872712941518a7285cb3b4c00f8b4d28da0dfc34c82d1185a196c29985390aed09de20a80ed0e8509ce1188e7a803f02ac7698607082a3cec39e83991e2213649b588a3169a3c74140835b28da0b24a90801f1792271c4e683931372098419189ba815709545a6828106b651b417280ab05a20e4a055c2771146053449280ed169a39ec04280ab082a0e646e98de704e60934788872726a109de05588a31da6181c172825501da2d34140835b28da0b441c98277136e374c126891e84ef0df473986cb130a09da055c2d104aa2d34140835b28da02ac3a390828157228c0a680ed01ee2d344928415249a1cb41be82a32b42459c0558e7a8e5b51b41408b4d04aa1cb248fce79085d1cb61ad8ef8872726e44e283930eb639cc398829313910e4e4df89b916da2712172c8a3169a0a04492946d082a2b5c56889bd1cf22bac1c9872d0eca1d845708ae9249a09fc55e8aad05ca29cc3f8878528962b9c572897b0dda0a4c3cdc9310d590b9656884a505ca2b1a1c9cb4d05023b4c3038adb137a39e4575892515a251b456b8393094e2a9c09d890312fa512a1c9c281124a2d347698ad1137a39e4575879b15be181c56d839328da2b5c2d88781139a272c0a680ed01a61054539878528962b944bc897b1ed6247c47f93a10cf204ec3208ae1154e2ba49268de704fe39ec05587f1070d26f61408925169a3b4c56889cd139651b456b860715b62b7c0a680ed01a609346e980591cf62a9c08a813b120625f4a258aeb0fda2ba43b0864123ad26de4e189cb136e2db44de4b4d8c6a08cc07981d703a612ec4a5c5751291203620a8e6a8c6b021c49284150732228c07680f328e6252c0be8231094e39ec2af8635101a3c4416480591792379ca90480d8e4e1cf43c1880c91473b4c20a84ef1b3d1d1e1bc8ef885031c9c1404699a222025407b84ba8b87093414442818502228c3b985c30e8e1e0c34c880d8f9a1fca34cc4150502228c3b983c90b8624944a5903d09de25dc5ba45c38732105414088a326d61a643b98b4d097a0f240768ed3030251b4303865b0b8620325e9c97717a52d3620a828111461dcc1e4936b01da0604492814d1d510a061408181124a51b420a839905a22f3c25d8f3b01ee1cf432d80951ce20b22451c6cb1d5a0a0627782808d1705340b9c8a302e636340d291b682e7228c0b9428183023b4c492946d082a1a2c2a98b4d02fa03b425d8f6902ba4444140853b1f7a196c2bb4b4d8d1615542a8854f07020dfc78a8181082a0e645a68b85222212ec9b58f3b26a21d043658bc92b261ad25a6c68b0aa2153c1c0837906fe3c540c08ed328da105432d8a8328b203dc14082751ba601bc3658bc92aaa016c2538cfe8d1706043458b4d1e3a3c645c24f1da2223c4c25d4f198d160604a36865a969b0604a36950b1da610545a68d9f8a7e05725a6c181124a10541cc80ed1e2639c45a68d9f14e51a2e0c089250ede3da4076868b129605f431a87cc8d17060420a9459222209d41408f690ede0e041bf8f1528da0e645c293510cb230fc2af84bd0d162f247884f158aca155c0438083030251b432c84ef17093c2614887309df327ec50489ff14222db61488b6c992701346494ef58f0a1b3a776c6b50d9d3b4e3938ed29b3f51cc0be82311b3e39ea769ced30ee61cf41cc86d309b20b22769c4151e760b4436986d105023ab673983869d5344447544d9f8ab6367a754d275170939ee253820e9cf31e0c2548a729ce712943c282a514e5083e93a820e9ce3129c26b9473170939ae11980f302b9394639e814d079138567de815c981f) (ReplayFast.packedGroup 6 0x28565c8804e91fb23f45d046478e1e191a509c041267220b47774a0d91d2222c5d04a098ad6259a4e6c82910122e824e5c7190fbe350c81a49c9a3da04124e3c5371b611ce602088e71d821ce24e1c591163526fe97d80650bf204a42f1860e91e73c2c47990d8859b4c6c05842839e0a015c1c38283059926f61de803916311cd625895308e5718bc33245d38e561cd42e949bb82ea3eaa092c12526a511be237926a93730c1498f49b786023d320a1c14300aa014c859414380f201ec1658142930b14a4034497d8a524f0a2c0c6db0b0223924bcc0f502b925c619e83071df925765b5872519f114c62988b6a924b178c2b881c919d1247e9de8b6a915f485c55091ba84e7010413945318a6215ac39285a48f772e8440488351f811c963928b6a891314b49fe439f87320e7c24446478096160c19992f08be719143dd45bf9d764d922abc88b21ed141e12585b918350b0e0e290d884e73b049b240fb893a043445240f7808215fc046953f1b9e3e9a039c52d0ef900a602092cc803f007c272801f08e211cc0148415115e057407b8095077a03ec139845f08ea0b140398a3f13fa292451c8a470eb63bec48f42738052007c2398475082a196c07d82c2805309cc4a98028893336ec69481971c3509ce20a801f09aa11cc22f839900320144810827322cd111627c84fd0d490f2e7cb8506805300a420a81511e8d0a5e3d8905e850318c498240ed971610347b24073852e0c0c1838e34804300841e58cf519c6060c681406d8b1e0a02014c02901f6007c20a82c3003e11c401487750c1201ca014c01f08e616fc01480f7003e03b4036847108e6025469d43cb87963d4466b43cb8336062466a4075831e33aa014c0ed005201b400f847108e6117c23a83cb0462126422285571a76025404d80110aa605f403a449981da00a4036801f08e611d46058498888b138c239847509320b9c16284448b87398417f8e4689330b1469d43cb81da01b400f847108e6117c23a841502ba38542b28d051a7634a467283cb0931159601580948933341469d8d2919ca17340cd8ab6888b4b8c73143cb8b9a066c1e58ad487cb42c42f94173860636b2057c4a7094a02ba076c01f08e211cc22f8475087205cc2ab80ec82e7007c2398475058a05ca1e5cad9159e2b5c2228f5325e50b9616783ce82e700a403681731d0e19a4ae04173805201b400f8473141a05cc118806d003e38b40cb86471b9505ce239845f05ca51cc6e5819702e50b96701818502e7139c71641639b0a380a03aca3d148628e44fe8a3f143214040b18df080e710540a883e5079500a600f84e50c0e01d473c8029046210ba014c01f087211d422f847108e60b1403a8e7902e600a4036841500e602544ae856482e728e424c8a4b04f225aa03ac01f08ea11cc162802900da11c422f8439115e01cc04a80750aca03b65218a49148e12643af8efa80eb01cc00f8471082a0ef42e1807502b900a64578073003e11d4036847108e610544b88e37124a01740ae80ed1cc6155c0b9826105ca0b84014809d1e6d25c6457801f082a25761de8d9e80e7105407b807302b9249629f82c5194922de2b7809c915f139c00f477d8afe2ca2396c04f1cad191e1de95c08b7f11d416241738e5a05ca2abcabf0b7e155c58345bf8c8e191458042e58b7e0b943228641155116fe57c8afb0c862aba2b2ca531a750b961728aaa8aaf190c5814499949228e4523875728dd10a601580f8877f0c0c79b406d803e11cc23a84150cb603ec03682c389ce0572036c01f08e611d432d8bf908e200bc03682c30b8501b600f847308ea196c5fc802f01f611c42eb8609085215942af862b0c52034403683be8853007c23984750cb6181473c865d0a9e19921dfcef5077d01b6017806d2331048609080d10b7e182a1f2c2d7079f420c7654351a1323672162c3511c210a5e68c82ff1a1d0a0602c80b082e72b8c56a864115b900a62ab8551052d007e00f841500520fbc2788173029a0b1425d4173882a007c01483ef09e205cc0a68f6883af26b44c88363131505ce4928281079e29c44928a6f02e62494515892514d6007c20a802907de13c41088647101a075a1e7c281082a007c01483ef09e205cc118877d0c8e1d842238795123e25c44b5895d115e0f941e7801f082a00a41f784f1046228821f2c49908510f3e0eb9375079e0f940b18a168efb2a640b98281003e105401483ef09e2053400f841500520fbc278821107921d543be48b18096149c45b477d8c86228c54e4281a8da2a3420a801f00520fbc278823328da196c5458173082a007c01483ef09e208cc118892528da19141408af1161e12640b184470f2a0f946f588b128e625cc1e48755123d0a060b98645082a007c01483ef09e208c4492946d0eae25e414044a189421df24bcc6450eae519c4ad891514d2247e223946e85032bb457a849902c6111c3ca8bd528dd05ce20a801f00520fbc278823328da282420a801f00520fbc278823302e6282c3d982810422190450888a38f122036816867482e7007c014892502e509de3ad863482e710541f784f1046651b450987ed123e228a049d02d0ced00a6049802904ee05cca36880d123f28243ad8a10901b024c014827702e639e4492891f101a280a48fc173012600a413b8a109147280c508880d8c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10343bd891f0ac2009c4d5870505521bbc62d80fb19fe26225b6c2550e4e262c27e84f906f21c044c786cb04be2db43524d1989fa0a4414989910e0226aa471c9af13160d6c2928f6111c60a444c84d0f93621c9c3fd84ef09d6009c0128015003a26944c589ad135e2e2c4ad8f6b12b2319c3ab8cfd1a06267c2cc8b8b12c2045c1ad87169a07182430389a11346190409d93a11312034c99749e789fa13e43aa875f0eae1a944f34cff8fe61e0c27e84fb0246183c80187dd0d6a1d4c3b886ca99fb005400e8f32898f123c21f84c6943f14a450f429789520a5a50ac301229d176e5d78a148b0313d42c042a78a6a176a150c2a1054d33d6019950697570d2c5d545438a86494206dc52701b524be16f892e96ef160c5bb414b82964c4a16ac39705a933ae2a994f6886f3afc21b4bf58c622fd256ac3111d69278627992b693ab15ec7c942878a6e0a1a447c19b111d274e2ea94fe836306c483e48e389fa238a06fc439132a263c56a847701be261a132c9e113aa274c13289d099d326a44cf85011341338e0138015003a00944d242978ac2157c1f984a3052d336e23584ae99af3fd472b428b804e00543b5828a99ab15842ac8cab894a5642616c0970641304e69483071c7d303e3b685f697f34f6473b49e1a6be097c13089e08f7b1ef419e832f1ac92fc600b8c1a97ab1e0c3d0905e97a705340824bc98606461a5e2c42302dd2efe3b889a0976b3b044699564853b0a7435a46ed93561bb44d9428b8ede0a2a5d6c82f182620c25cbc77507992db63b98994969b10f421d89d6965303cc4ca4b1b8aa2005404c8477012d2c6633885a0962b26744d8844d13292c4e38794d09623495c14880fb10fa0aea236c5270b0611b40454b0f8a563b1a583d2bd08392c0e0ab853f264d2bee12282b5170d2a760c68a9c95f314947744af78b1e02143178da295eb00b40d9809495db0cf49a4491d99e633840c78d34826b247409a4ac783ea1e924e6cfc125424e3a491caed158e06740d0819919c51ef672c832d1ae907b61a381ec8e6700c429a8bee8ba7106c4e6416392b624547b5896112461c343fd87bd0f6e104421c87330ba61a540698af480eb058c03a8d188be71d5c3c885f295eb09541e24af1894e08bc27844cd86da0aec1eb84cc95db36645638cd7034e340a575c7a70f992b1e5758bad158e3482575cd9919f92ba604380532ab112b625384a519fd11be14a8de885c30dec170417582ea12b4237480b88fe202a4ddc46b13751f6601687d895cf08cc82a4ae5882e0dfc2784ae38922131a570c41108e213c256fc4a508f20de42784add881213347b191b095b714d47f348c1a6ae023a397c40f021e2304426885718ce25942fd872f0f152b668ef80b695af215409b4ad58802517a09ec10d27b9007e09e801e95a31e1415283f887c30f84a7d4acf8e060a943834ac78336068466d4abf862202322d0c57f143a1682202c491052210148e54abd8e3a1f7c81a950103d92ade2b989f494df20b499c494d8982067477f487790ee2e821dfc3bf129a344252dc7870c25169e2ad85530b4d273614c87348c3f179c30f492589ce1fea3a6c14d0bd61d323bec57f211503860c580e11912058c0cb818b1bae068c0c080d70f92139c0ab853f0c26549c7bb4383939a466a070c0e10316380429c8b9702c706940b140e1834a03840b1c08902c503860d180d7032e062c6eb892501c1094683293c881c3062c55b82510316065c6eb83830302296c6f1818b1be6353c33493cf01c21df41af936294b70e0c046854114de353a1c1c593009e37ca128c1970316375c0c0825105fa02344128fa5156e15240948065008e37ea128c7c909c61fec2718e130e1a2adc1288abd0692429c850838300b20aac52d93fb17692af60348df284a337cc703857d22e2094255bc52d1be52abe25e85dd19764bb23d7c70f0f5d23b60e588ec955713e46a98d550aa215645554aad88062f0a555c5271f52355a554c76f07912a9e15a8a12953b02f430e85cd2282231c4668ebf1e4e3bdc9874a998af614ac9494a8d83720c5c3364a8b8aea02723c9c2950dee09ea079c0f309751cee3af87930cf61cea541c57f01464a84a3d4a71919623ac468881f118e3b04adb4a6f8afe523a535c2dd281529a62e28b7094af18c40bc4a538a6a0b1a521c58d1ffd0b9616782e5002601fc14287731f7528ae2c688c717e2041a510c52b22c122dea20938e8d130cf49b28a210d1119a6020857f0a5a520a09fc52d11a604fa170c41705320b822efc6a10a6619a2174c2e90602035a0b6c16d105d0ba61818d0505fa0bfc705803505d2375c0dc809485d30c0c68282ff1c160d6c17e82e91ab62efca458e1a85d30bf41818d0505fe382c17485df192e22dc6cb8e1b0a52388a45bcc971c5214b47858e1a8bbf3ae47148a2b0a4e388a174c32d05fa0c0c68282ff1c160ba42ef8c97116e28ae5a08e1a916f22dc7158e22916f3b64716882f119245046d0815105ae12322efce291db238b402093651e1608ac4178e1b26423682174c2fd0606341417f8e0b1db238b401a8eb9116e325c0e580411b420ba46cb8e1a85d302f42799141118e3afc3fe82e91f1d041e293932b118d032e0658039039e0ef42ef8106944314b40208b0b10624d9250cd0e52671285e9c7886f2951) (q (ReplayFast.packedGroup 6 0x10e421f84af133101d64d789b10eae09f44c5840d0f1625647cd802102c6009c00a801d004a1fbc4d989a509422624a25899900ea263c06f8455087211444c38af10822265206fc7910eae10343c5895b122a3d6c75985f3132a2684699898680eb154400a807481570d844ce87ef136626bc24f840d0eae1d0c3c5407588c226ec616401f936209f44c58021004e005400e8025135e10343c6895912b625947cd891511861cc45ab89a500ea1fbc4d984a11312007ca258998803f26c401087ef1366007c06b85f30935007e12a827d02c613e421c801f0d8e114c2558432803f129c00a802508223cec1e284f115e21dd400f810080eb009c0128015003a269412a827d131626bc20689b102c626743fb8ea51312131c4cc80ab162a113c03a898e8157095406b84cb043e261c1708469131e097c4ca40758aa200543d684670866025c19240218ff60084055845f004a157c239817d163601d40b184e7130e383c68d81851bc502ae055802108220e6413e816309fa13c41f7829719aa1dcc8f240ab815601d40b18551002a02643a0898e815709f406f807502c602ac192898b1362264412a829116ae26ba055c02101be104403a85511e2e0f141e480ab04aa1d544c88f09135d037e010841100ea008413e84fd131626c43f989af1a321c045ab86cb04aa4daa055c27d131501d613e898b1362008413e86730822058c2af8551002a00744d681d706d212944c78ae108e249344d4807501ae1d7c4cc84470f2a261c6718d3317522b9c4d0898900ee260c32b86410816330c3db8c57056204f44b940758aa200547908321035a025a010c07513621af413e86730abe00944c589ad135e2654a33836912b6263c48a80ab155a034c06f8b1b09ce11dc230898702fa266401086370b65037e4d789b1132a02ac1ab84af13661e4461c40ab80ea09f44c589ad06d2263c33981d7094a26544d881630ac200742ac843908a6110c4cc84af137602c40558acf06a501d613e81630f0609544c589b1135e265412f80df130601d421c8453162a110c57384a3133101d63c18255135e26c435e827d1316265412f80df13062e2c4b288c3131e33f4206816309fa035c55680ed0da201d43fa899d0e022b8c4c840758abe15440128b1b08ee11844c3817d289e01d2076c27d131626c44d78b8b12b63dac4ac8c67004e005400e80250ff6269427084e71a05037e13e898b13622e2c4ac8f9b0e6203b44b288c312b636244c7840d132a1e4c06b8aad01be04bc267899c8f27058c21c831c8f0709f44c589b1135e265491c89591f361cc45ab47178eba1e4a229c9b1132a114c4c346c79316265413189a88ce7262c4d6836d1339174e4eb8f5913b916b600e85590d8d0f462478bd684fb09f445f42e18aa200542358097063d09f6339816304fa0b821abcc390f2a2662170c41705c2129400e835716362c0c2784357863e1dea13ec9b104aa0d5c13e827f135e263c38b899486af26c4339835709fa174c1e885ad0e021fd2388c70f0e5916b612a8983133a26a44d584070ebe3a84484895b236226ba1e8c35713ca19cc14c816309f20f442d6804f1cae3a2caa88e8287a319cc12a89b106ae13f44d483d10e021fca2e9c9e506ae2dac33981630e2212942e943d18ebe1b9c4d58ea1135e21bc48483d112b61e322e9c2990ac200742ac80ab1bf24cec2e9471193ca0d5c5b586730532058c00e87f50f0612cc38849e586ae16aa388c5d3015519ce1ab87f306ae26c42d58783003a009c00a8025132226b44d289af0eae1c4414e89ab0fba1bbc3c4895912c624b448c946b135219cc2cc86c5133d19ce27e84fb189e19cc3a98641177d1c463ab89ad0ac2156437387050d7e1e244cf89610b32045c388429d89fa0a7245fc3570ff51f4e26a83208f27100c95946f78abe15640fa866a8d7b1d8c3ab89e2859b0b34782449b88c6261a248c027002a0074012899d134a08844c1435789220d5c3f789b286af12444d887190936128c36186bd02c61e4445f8357135626a44c887930dee40343e948bf82c622fa24dc4910d861fbc4d9849b13d627a403789e489371b0c24887ef13661e444d789a91332126ca2892f2917f00742ac8f05117e1c646fc477b877e263a363ca4f06a5124638c8163003a15642488f05117e37e2248c99d0ef61c6436186c70d7a058c0138015003a00945b689b11356267c4d789a913ce10243c58959125a0d4c4c88295092209ec9ed83330a32268c4d295271312086c2648aab0872113411d8b2904792db6363899f02c639744ce86bd13561dec28c89b1135e268c4f384092a4e1e2c4c4896511863a944d348e38fc61fda3bdc2550d861af44d889ab135e26a44ce8757081219e43c593970d291c5e2288f5882c70d6c4d88727135e1d5c3c48961022e058c4cf89ad0e2e16644d3416382c626c44d787570f1225644968727135a1b1435f89a9135651ac4c8837b0ff51cc627e83d705220a4c68c8991135626cc75186e721e51ae612a825f04c226549b589a882c726c44c58727135a26bc5c5875706b6009c00a801d004a26943fd87f309ca13ac687898311c6267c68c873104aa1dec35c89a904c6265479d8775134219040b1477b93621c9c3fd87f3135e1d5c1ad898b1a321cc45b689910ab20074687898309b213ac4d68b8b12b2) (ReplayFast.packedGroup 6 0x45e2bd8acb0b3903f647394cc81eb0a4c35640ed95960732071cc891986325c60f8c7281573a4c3388e228127005c5f5406f86664642013c7870c15009601285290a4e32fa012ccb90a5a3a3a010ce210da5007e1f1841318e9007656592ce802b00844ce8015003e009432989a109fa13ec3e287bf003a26541fe8027087626641cd81750ea626243c389a311f626ba013c01f002a1f2406b4025802a007c4c387c9003a265422580d6803b007c00a87bf0f8a1f2427e84fb07321d4c1f38aa9003a179c6c9401d8abe15445e58f6e802b007c00a855100de025c2af8559003a1fac076806f003a007c2a88015012e02643f589b30042267424189af0ede2f2c07e87cd130626843c7816328c900760138025002a00744d28021003e024c4ca83990ede2f543fc409380422674049801f002a154404c8097090603d421d80d680df01bc0138025002a00744d2802106b6007c049899507321dbc5ea9092812700844ce89af0812007c91c896511863a944a18989133205d44c3821f0896132a037c021133a024c00f80ab0906035c04980ab00de045c10880e301ea007c24189990f4e05d44ba89891352124c56e89ae81eb007c4cc89ad22d20d944c840e38876038c037801f012602ac24187cd0f4226b400f80930156120c19282550876045c10889b3132a512c5e5880b12f625fc4c1898b1102230c20384cc81570084037927d003e13f427d891f0f8202ac3b78aeb023902ae03781170422024c09e84fb004249f400f84fd123e1f0406b8b4d004e00543fc8bd50ed60a34055934d13b603d42498adc81eb27640ba89ce8157278c22489dc80df045c049801f0fd602ac037801f0abe1564076c23102ea19aa037c021003e12045e58bcf047a09fc0ba89af1366266403789a88157075c055801f0126009c00a80ed0ede12045e580fd01ea0a24360861481eb007c3b787eb0e4a13f427d8f3b088a0f9c3a983bf0f1e27744e889df13b6058ca3440ed83ae007c27e84f9004e005414280ed0d5e0992076c1d701da009c00a828508720efc2e940ed8126045c0eb80ed01ea007c3f586f703b503d608b8015004a2f4a076c01f00421db407680f501a6070420e89af131e26544c586b90e2d075e00f809309060c8207ec0fd01d9058e24a9450822f045c4d7413d931e0dac4d6411d81ae263c21e8998822f007c08e8117027a13f427d8bdb0f8104f608e813d0642263a09ec2e91c1d047600f80930042124407a8bcb134e267400f8409043626844ca937513121d6c4ad81751b12266421d83b12196034c12a81dd09061dea071c01f0ede2652049c021003e00540128093092208fc08e876d0f8e1dbc8cb8923136a27144e080e31b4104760108093092208fc08b801f0abe15644c38fff09fa13ec3e0813d0ea5045e39285ab171102ae010899c8127024c05587250b562daa055c01f0abe13f427d85591ffe1f02049c01f0abe009492180930d16261a049cb85130d0086055801f004e005400e8025134200841088163022e51b47b4898301a626bc3f8840f135a269439789a30c06267c2cc80930f19045e0138025002a007400f80ab134204743b6802103ae269431b89950422203408b4163803e058c2a88015023a025c21c847508f226544c783bf04aa3d644d741d789f2005427d80251ee617da010c01f015626843b6811d130e154400a809702c6008423a8995087213e427d87c9135e17dc20180d31785008627e84fb027a075c3a983df0041075e1f383f309e1058e2a88015023a025c055801f0abe13f427d855909de139448f89a1130e1db409e8fff0ea504f62af80250f4e1efc0be8b84823b04f408e801f03ae34cc3b680ed02c626bc0698983132a26644c7840f08822f0a0b1c01f08f64eaa09ec01f015604f208ec01f0156047409ec9a101eb03d409e411d803e1fc411980ab023a0de44d08983135a26bc4c88d33081e1bc43ae8994823b007c23d811d02c6097c11984fd09f61f4c2788ae107ce0f7c192828b0ea61e9c107425f88f60dfc3e98ae48467007c3f689b282c7007c23d855102c650840eb8d330fda38e4118c9b3041f26544cc8359022d075e05589a082c702ac00f89a1027b1db4076411d845e08cc108801f015626844c189891a661db4076810d132a034c200813710ae259408bd239135d03b627c84fb0ca617da06fc3d922d502ae055801f0fe21fb44d689b3135e10343ad86f10c6a26444cc84a5110d02ae2e2801f1316105c05587ed053a037c4d686ed0b5626bc3ad878912b225844968f9b022e03b44d4876b0d8a007c0138025002a00744d287ed0dda13f427c84fb133e16646288c4f0e2a3a1430586150f821d4c1ad837d023a013c3d384a704622bc410740ed853a26ac00f87ed136609ec1eb87d681bf1fc400f40ab803e1fc44c584170b8a15842af855109f2009c00a801d0ab200944d68cd501561c0c35d86bf0b5233a44cf89a50b32306c75786fd0c2902ae3f6801e80eb0c2406b402187d213c200fc27d19fa09f44c589b1004e005400e8025135e10343ab878b12c6246403a899d003e261c4d2821f0c8a19d200fc9a704fa262c00f8021136202ac4c88075133a0d9c4c789af0eae10343c5895b122a058c7e987f701be336c4ce89af13321e542478eb3099216b41f889a1042212441f1897881bf))) (q (ReplayFast.packedGroup 6 0x108c408858086f7011c27a88e7051a239c20488d30efe52a21b5c78528550d86853800d0b221c744e180990aaa4cea07cc31701f10966410882511a63e944df413791aa18ec46c40bf84b204dc05f8e230a5603746828bdb06d6386c1bd8e310e3a0d846ad8abd206a2ddc44f86ff164d0dee2c9804d22ae356a12cc25924220dea12cc37b026e02fc71183dd0e3a2f6c12c40c191d2239c47588c91f4a1414281806704b603021eec0470b2638c40268d5b07ba104e1bf8edc87bb164c718804d1ab6386c023857b0a5613d46d083dd0b3e2ed440a88c700ce0194282850305561a3412d80d92a42103e3ff86a711aa52a2206c30506a90f76023857b0a5613d447488e711d6232476088d3051a3e94766925729524bec0338295093a04543bf82b707ba22b44818937081a1bd496c440d9c3a253c28243b18af613d447488e711d6232476088d31f4a3b34a5485430dea229a1bdc08301ba0dec1eb83b08813011c2bd852b09ea23a447388eb1d82234c7d28ecd24ae52a497d8067052a127408a82b7107e22b443289370d5a19fc455861d03d50ec61bd80370ae6388c05f813707621c34023852b01ba164c5ed8e31009a356c5da881510e6019c15591f120d64a1c3ee8da10d1a1fe427280d708030c14482437b9c4602fc09b83b10e1a0d6c29580dd08021b9c70d8bdb08121a341b08d5b206a2ddc55e837b0dfe0caa1b0cbdb06c11026023857b0a56141496688c711a2234c40f94a925f6393c03344019c4602fc09b83b10e1a011c2bd852b09ea164c2008e1b1c6201346ad8bb5022e205446380670a0a140c155868d0c721b2c35394a911aa236445588370dd63b32203c84d2901100670c85931c5e01346ac80470a5610041aa8b0b10610ec6023852b0f2e25b49fd86a711d2239c47582ab056e23247d28065080e1c7459386e70a5615ec46992fb021e0ec4716440792da239c7608593080738c402692371ab51006717804d246e35621fec563197617f43324137826e382c79480be87e30c24ac280d68737011c76088d326ca1bcca5441379c3604dc1cd43ef8ace15544f743e9a40e2b621cdc0bf1c460dae295859306d601340348d0486d702fc711852b01ba2f6c6828e3106b201a209bc137017e252c70542e18c4a290c4f742598aea020c1f741379c36388c05f81370e1a382c01a83150a56164c12c86e7009a356c1cd82a084b3388c05f8e0b05a204dc38683150a5609641b583e905a203745bc82e087d30b44801903516ee433427286e30f990dae1a4838684b30b443868035062a0d6c023852b01ba2f845ee8bdf04b23574150868d259a141450c840b118e3b04588936485430b4414482a10d95096618a858f24ba0a0c12c838c826f382c18a835b05a2386c295857b12da239c46992fb11d63e943cb8035008e13d45c7915d27524fec346840b021e0a4c14482bb0482221442a80c1026d028e2bd852b246e028c417836b27290f662bd852b171e4574a66879727f619e43b288eb05263e9443f840b275102fe70780bf1c46011c295859307d20ba41f88d0514423e9c0468e0b06c62084760936515de0f621f8c0bf0aea020c1f48bdb075e1c341f7c0dd13dd0fa671194871c4650b405f83e907de2bbc67d43ef9c4602fc90883e99c360f9e2bd852b1e5d0a3e2958307051d0f7e5c7894722b902fe71180bf07be0f9c707420f9f4e539c10782ab0e1a1a9c59343e7944234121efce0f008e15ec29585931a0a382c1748fa729ce023415583630e1a2084760936515460f666ad82b9809e386a05fce23017e0ae41ec8e0e86af020c1ab43d98106037415a93fb075e0f5e5ed8c068573388c05f948b1c1502fe05f82b91c1d0f263868a2a857314ac2c9825f056a205c40a93fb11921c3c70d804f0a0a140c57f8d5a817f383c71680bf0dce011c29580dd0b260ae43868bdb1c36382c0278d5b0cd214148a085030d1a36842e28aff102a2ddc194900311ba1dbc65d42b98dce011c2bd852b27f625b43cb82b911d2239c47588c911a63e9497d8065021e0ec670d8f31171d02fe1d780bf1c590ebe3878e30817f14ac2bd896d11ce234c97d804711d63e94032810f11d223249fd82b91c364574a4085c7017d0ac61588a1687371a341cac505176a231a1bfc2fd06a90df677382b50cd2205450c837995fe140a1b5c8c91a4a2e8a1b3c57b0a5653349fd8b8f22ba1e5c47388eb0eca173433c88d31f4a1a5497d93a91256043c205885286cb15ec29594cd171e45743cb88e711d61d9433c829311a63e9434a886f29c64ea4490810f22d50d8606e835986922af219ac015006e2c842b980830692164419a856886af03746034355867a16fc863433983be081c9868dd6866b15cc01b853323e23a9c3d586b6850b1854142861285c3163481a87df20062af427284eb219a55a43e686010e55028e020857f11ce23ac7608fa5014a028c99c91a506720cd40868ed6855318746eb429d975e324c64c4297865e0ad417f88fc852312bc3fc428d872a0e5c3fe428b88fe5162142c771141d09fe30e8f9084fb0e9ca8f911e84cb1a94298857120ca12f42ee865884bf14ac5d9423da41e184a119c055055108c6233946c843f11341d7420fa952549404641d7892e22920bac52b06a9058e2bd932b26b504f63ee87f2823b15ec0e692830a3d) (q (ReplayFast.packedGroup 6 0x24d49e744fd8b52330a235c5270be615ec06984fd299a073420e846b0c074dc415a8e6288d708642358597275117ce2c9804f1b05177600892768ba7149c59992ce8b7f04a448845b3825e4f822d6c04b081916ae76088d3176a3b340248661270a0a5497445a9808e149c2bd88e911ce23ac46488d31f4a4f3c28292fb2956468c348954c8b2f2ed440a4569906621b49f645679c9638d415c8d608ac304bc564455f8c0a2a3a14fc61d24f6544c32586d90ec216c414f455995324a4412f45518e1e521a2a1d2050c21143628285030eca171c51444fd8a4e15ec47488e711923b0446985050a0601249c2869123ad13c60158c5c88f318745d1427ba59e239c4698ec10a4e012c5418ecd0cc209ec9c2446b83be078c9658e0488c7149c0238ac92952019c0998679052621bc387887e86cb0d949fd441d998a1c3c65243af8a1a1ff219dc0471dce468c6d5400b8016388a174c8b9233d02fe23c918e8163163c02880dd05be0b2c90380b080170ebc05f871d05d2107429b82dd09e2002a0bfc58d011a2fcc410400b875e02fc174841d0676002c7058baf1ab6012c6e8871d0a6e0b74ab884f501ba529c122808d1052208443d8ec10ffa495c76680b903be0c9c27d8da1017a375c267863302f205fc0ee846b08c60e1227dc03107ea17ac0a8868d139113e629b84f18d421b4a267c53705ba0a7638e86d2817f0ba420e83af05ba33641d780bf0b260a746ad804b1c620cec70594a706a90ebe1d78e0e899b077c1938b2c899300c4299906b0bd60fd40a893b12816153c2aa8a6300a6015436186bb020a4cec7b88bc6875f0cec18183af011a20847608e2b1ab5049629a805100621644042911902a217ac1fa895f1e72155416586c30d764cec7b8861107f2094c0924479a00640d423c8324875f383c17480bf06760ebc64b80510062164406e8bdb0992382c2ef82d7176e2eac7f49127293a18143f3872a899303740188bdb164214d402883030b22466c26484cb8e1a25a4a8b920f293a0acc71044c990523f444e54015802a2ba2263c01515ed049600a812480e3005403844ab802a3f62250c0150f45127e00a8e74892f005457e447f802a47221e7c0151dd509c600a8568849b005413840ef802a14dc01882d700fa1a849ef80ef049a093c77643af86760ba405f8c97079e15ec7078e31075e14d435082d70b2e1b3a1e7ce0f1c620e0c70542318a6e1a845db82d7092e0e446b793df079e4e4c2a9855528da08c420a847f2042449c3f387b0893714dc35093ee892f14dc7654495859e00bc4a98a6b241a006c4949082892700b4ab644338af610ca174c2e91c3512468bd8fc085d302fc2c9833b05d2325c12588b285d3164c0278e0f1ab60ba441e448f864e0442240c051128911c618290c6803f007c1e24467a7e2476222ac04b06a90f5e29384848677002c68242a985ba14dc342807e801702fc19d800b1ba2325a005c33b07ae0aa405f8e23214615d44a4903d192e00ac9f991a10132375c0c082fd09ea386c6ad80d71b42382c293804b048a0d541d380bd00163bcc3ff8f27105e235449a80e887af0cec1eb8dd10839111e387847087af388c19d8575083a46840e8802b01320aa41eb8d5b1c36383c233831c87af111c707433b883a0f5c22a833a88a30e9c22844559e160c5ca5a80d71c1623dc9e3844b1b41114629a90f10813102452e444b874e43640c08f0b05fa15cc16e85371ade01fc605868d02521714482843d90f203aa1ebc33b087a0f5c22a8e0e887b0cec785843d08390cee711841d00561204228833b062e050404c854f0aa6123c716433b9c3610742288481067638b4293802b0922112c465845311d61c34a6644918a4e13d42bf8dd70d3218743908b770daa15543a588e501320bf4408433b883a12042288e23005638b419d8317028202642a78553091f386c2938da10807041c8a0433b9c3638b424785270b26035c71884030db60cf4417888b11920cec8a08e0b1b420c5457a448f9c5a375c29380d7153a29ac6d044818902388a241c6312b3512067078451083a38b470d8e2b1062235c41788c90a4e45049c28da10bf205449a144778e1a2dda23ad15d0e1a114a15cc57f057111ce6ea8ceb0f7e3dd432c447186663b0a234c3cd01e6179430a446784aa119c5ed8bb713a5119e29382e90dce22c438684530e960cb4715882f1062222c46b82f30cc2092428189470a09111e223845088c31a9ca97445f8a4e243a13dc13b06623d2c13d445588be388c228857308aa375c0dc89970cda0bf40258e3106aa382a22ace2d08a2187422a8e3088bf11447118447875e111a22acfc1174620ba229c5271455112e8a0850308963682223c4470a4e386a228c2a91ab5113e01581b3019205444af918c889717140a88cf4889323a447388431d8203a40008eee87af037404183d6888f15ec222d4171c550ede88290bc85733f049508b12855302fc1db82a9083a16449238051057202cc06e8bdb26ed10fea3a8cba8573164c15c443d96820c7221dc3a714c10aa621d803721b20aa491f81d11bae374405f8c8d1932323c50a8e3d116d0aa6711841d087638947188e0f168213d486c8f0b1c5a382c18e898103720aa221dc0bf0b26325c1258e1a88672e84a208b12883b02fc64b44098bd20f321eec6db0c3a) (ReplayFast.packedGroup 6 0x18c429f8955200640d4104910d20aa24ba319c04b0ce215ec6dd85f31be615a406b824519920bfc196882f11160bcc20f82808ad319cc0ef856924ad17ce0258671005615ec4c981e3239e20bc41980b9207221b40a8951327da1714a1780d684f7226c29385d3259e23a413d92728b7b19c4745852707aa305c60f855f9b9a077c9658e068a8715ec74f8ed0866b19c471f852707aa305c60f81df0d0909f6166801d01ba150c35f800b0ce20cd413e8d67055243646a285f311e509f60058671066a2e0c04180dd04fa1c3c6038d86866b14dc60585731ade00ac028889100f21aec2af427d8a6e302c2e285731ade1a7434686710af63b4419a88e911e22e0c81c884310ea222c43895131a9e18cc13e80d70372091417f8ba11b0e1b046a2819b0c92152c17c847f083e16f2360c5e10682419213ed3ed04fa077c9648d448d7f15cc6b18bf70a6e35bc5d78c0b09e238dc19a870f1c99150e166801d0b260cec00585930a861abc12583d50d7b359c35cca6b1a891abe6b98baf1cad150e00580dd0d7a1abc38685431ae6309c91a45438af6164c293824b0ba60f54967868d1a8a23a447381511192234c29f86c90a061a9c2e285428d5f002c35e80dd0a7e1ae46b985910d5d1ae62bd8ed111e221c44778fd111d240e4338805d09ea164c293824b0ba60f547d986910d1e2df45c08d450b8a171c0a88cf51a9e062430e927b0c961b7c39d881310ae25ac35c87b88d7b164c230870f0b2611842bd8a0d1da11ae69e9952323fe04e2357c02b1ae6309c9e644619b0e092c745433b9ac6092c71f42cd803a002c16680dd1c920cec2b985371ade118473182a921b223cc6e585f38372146622580d684fb0c2c13e44618d1a3164025857b09ea091466482ff065a20bc43a888b05e6107c40e8dcb252e24143ff8e0301ae02e431981b902f90cee0158e870a4e0cec73182dd09b223a447388c911a61414330868d08c1136616e852718b215ec2cf870d0a7e2fbc26c8f9886773a1c15c8e9d0096149c2bd8cc905fe0cb44178ec11116239c87b859f0daa11da166c2cd00390cd60158051112201e435d86c30c0a2a6c544851915210b3601580dd0b2631646c1805104963a1c29b858f0599084e18b8f0a81c72ddc2b1910b0be6255200ec00b003a0cec19a821301c50d5e0dc90d881c7002c650804b1966038c1ab8cc71136329c34aca8d0d17103406b40e38096027c2bd8c8901c612e4292881d19010d5e5a283568427012c2958a9925324a8c47581df1f4a468c34281e99532239c7608ecd11a652a414a877f0a5615ec97d88eb1f4a23a481c929903ce07a4025867109ea4ce48d2828d056e084c8e946859b524b2c6ef46739b764b2c6f9451b86920daa21bc77f0f02146a19ac00b003a0cec21b80dd0b2632cc6508c73168a19cc653804d066a331a339c00b0ce2037431c8cc70ccb28344cd4639968a2da224bc1b301922e7c24b46118b8a544a21bc0470a562a644758fa5234623c443886710b2610dc2ac8067055612fc30885730ca6013431c90d90e3a0d248508181280a0e2a329d06b1a8918e68358dcc8c2335cc21a8dbb009a3a2c0a083492142035c1c581df0342500a25fcdad24b6395a21bca99008e14ac4758fa5234638fc92d8da886770074005833b1c9210dc25f8cc284fb066413e45f38bf2077c97d8f8724ad13f62c6933d1ffd12fe06e8e870ae600dc25f8e9d18b20d5a25fc52b0e4e3164025853320d647c46e5873f0fba1fe48d184e51eba205406b8bb5120d10de661852b1d8e398a19dc01d1c920cec06e859318b2360c30183351d0d0cee06e8cc31cc63a1c12f881711162e8474e8c5916d104e62608a74803b15ec005852709fa19c41ea92cf11d2239c4648ec111a6007404f804b15063b340248661270a077c0f482950efe17cc089cc812596038a00ec00b09fa4b3c478887111ce234c47488c907aa19c419d85270af613d406e86110a06171c31c801d190231cc1b08591214e42840a082fd007e077c12280d70a3a1ff40d08437022608a41128805097e213c09c401d8e3a007400546398b2618e4322cc730c8301346634639a59e23a446485270a0615ec2e9868f11d63e9447388d307aa19c42c98047159252a497d8067025204b4157877f0b8a13d43ea890112661ab40268b7d1a8a122c67a86d924f6353a308d2cf0c72184231dc527008e2b24a5480670ece141231cc71d15963282308c5931ac6013472644fd80160cec1ad861109fa3922014cf95043200a227ec527009613f40e694cd0af6330c2d58815118e468ca5585030a0a04b410c86910c6b495c8eb883111ae49fa308c0dd0c22360c1a48c59157918462c986039d3a01346c1433b8a4e15ec19d867107aa4b3c47488e711923b04469841d0ace012c60f8a831d9a0124330938503be07a414a877f0be631dc9658c828be713d456493cf051a04ee8e2813a8acf164c0278d62883b4b3c47388d31d8223a44648593009e149c2bd84f50ba61a3c281841d00963b340248661270a0a343ea877f052a122c480861b126622ac235c6d90d59107663985591acd0cee19d8e4909fa533438685f30dce149c5158cc31cc64f3c282825f15fe205219dc593009e159c29385f3009615ec23584fd299a073420e833b0c06205c40a821911923b044698bb5259a)))) (q (q (ReplayFast.packedGroup 6 0x206c015837f013102d6025857b0a56104c3a79217234604bc40b88151f4a441c4218bb511d6077c2d18215087606ec31292db016a05e221dd2111be510869088e3e803f0744005801f0096133c21090a30d151086005863703a2007c26784fb0572149c653853f0c4a40f46d684210a861c3421d45438a4e15ec8ae94cd0b8a239c96d8ec11326378a27dc3950d22149c02585a9039a53345da8815118e468ca5593cf025a086431a44cf857215d471b903d1b521134650802b27e6428c04c8ddf01ae0bf491b86db067a108cac7444d8572149c02591a30b2e0f6200fc5270c4a393481e81e71b9a10a4386842101ae0e9c2268cc70a7e007a226c527009615ec8d183fb0b56205221dc0d7074e007e00f8a5c8853149c2bd915d299a4c4457f88e687f7149c0258029234619a440a8aff279d0e5629383952621079e293804b182e073408e81e711d2239c4648ec111a6140c2828ecd270a1a3c14a87d51e961ab2112c04d009d07462ba800b0b26113411283fb099e11ec02684fb0e1e10a440d8dd1207a10d48d08dbb0a7e074444880d727e210ea27dd2111cad107659a8819083911ee9088e8a87f7149c2c9844d07f611a46c38c730a7e10cc6b3920d062e29ac25d80d7181a3512234c24b08f50fee1fd82d5207a35121fdc04709ea164c027903d2146013406b8dcd048a04bc1fd80bd17ea381a112c593089a15d411284cf18fe11a440d44cfa42235ca234c593085201347858e8a885348442c98e8b1cae1c4414b42d58a4e011c8d18817108623249e785c52a224b6c06b88e11a9d08962938edd0b2611342ba8225099e3514639802b0a7e10a4545846910b2035a112c00b0b2611342938edd0c6e15ec27a80470b5253343868225170235146c391a3025e1c3c12286db102e3e949668d6711b61ffc44586910d1e29b416a80d70f3e26e2112cedd009e428c02680d7044a3732267cc7f08f71904027444d9ac63934908804d009e38fa20ec70f056a4f4a040cd650f7a35a40408d4a859b18942c78270844f16a40e64225860a0e9c097941483d3011c295857b039a047456488e911ce04bc46488d3279e141428e876523b902063878894803b020400e800b1a7634441138d29059a089468d81e900150bb6893841d1f7907a66888d3b03d231ac2bd82ed19ee2dd406e8343899e00c4590871d0a6e0f3c285841d068e0d0ca8c441d8b1a1c1435b86b30fd254620dac151019206d47f242ed848a012c27a81891326078c25c91cf105e0edc67280b910ea49ec17684fa859b002c69d82251a3634fc68881e918d60b74025857b06aa48dc20682fd01ae3b044738ed10e1a2c9491695030d2e3a8a112c00b044a34ea13ec35b269a0c9413e427b88f6282a112c35b0ce20c7c1df8a4083b30c7c55c41278b22014406e8631040e427c802812681db41ac2a99304810300740058cd11a7634440408d2903b234fc69d800b1a2203b4635803104f6089213ec0d703ba13041d38ab5156210441e2427b80a22dd406e8207213e049e5ec834b293a483c7108601019a049a112cd11001634ec0768c6b175e0c7c67b83bf031219c406e812503aa2ae20eccd3b1a22020469480ed18d62ebc68d86710cc903b63388593153215644738d1b1592234c026812f295234fc67286a729c241aa040c6710b26092c20e8c6b009a34fc38e80ec809315cc5d78bbd2a1231fa00ec2cd003a002c13e804904f60764005844d0a8614dc60585c50ae619c4015857b01ba0204112819b246e20bc76090391086239c3278ed10f661c3428c82dd151a01fc2df80d68a33300409e91f0844b13fc0258695097d020622685430a6e15cc338802b01ba173c0cd85190c62155c0ef9257106621b411281290102020c6008c068b9f15cc04180dd0ba637341548e648aaf03741e7858d0dc640148f845199cca2a3428c454391ee378a0ecc1d90a8511ae17f832d0aae20ba226c671183e2a8423541d981ba14dc2b98d6f089a302c2e2889b0b9e066c34686711c5620bc41a90390c92152c0ec45cf8ae635bc29b8c0b06b6020c2e785d3a2322e9c60345cf98c237340d986c11aa111363388c0b0b8a11ac44d844c88d7264c90d9512889b020c1e8ce071782301a13dc04904fa002c1668671003a020c2bd80dd17ee14dc60585c504f638dc16e94990552436403f805511e636a40c081b90252035c19a8ed10e1a301c63a433591d223c481c884310e2193c075844d045909ee5fb80831136301c726422787a209ea024c00b059a09f419a804b003a15ec113804907a2395c20284b91be611ac2d0c31703721592235c0d30ce2035c1d3920d0976297a202ca6b1b750f6e60f8a8303be19ca1e8c04b0ce2149c2e992cf182e047447488e703ce232476088d30a063b349c283db28d50126338805d0af63b442d088e711e23b0443892571d9a01240ef827b086a30846128e570ce60b740cd8a33080a08b4179c129241909ee2bd8ed111ce3b040248ecd11a6012c33884f50a4e174c08e8fb3270a1a3c146877f052a1f5424589010c3624cc235929a844f002c19a804b0ce215ec27a889b0a861c342de827b0c66066c25c8df30d0a10e40dc824519920bfc196882f106640e444587ff10da0bd417980b90a96107c324864b02ee173c06c81df07a2089a342c57b009612e46f9835b01ba) (q (ReplayFast.packedGroup 6 0x2ddc592876b07f9053e0258e870a4e3164373825503d202d41b280291b961c34346832914561f7c5bb93cf073632ec2e2881507862372086d48b06c2002c06e83db0ce21b9c12a8d7307aa4b3c6a288e92072107463982d7029e035c08686bc829f072c1de81d12a1e50a43088d4e821b0b5c96788f110e2239c46988e920720f546a2852717062e045be86710af613d40d08ccd0982077c1168129021a14fc4a285dd007e014c02a811d0a3a053c6a7927b0c3a544c33f864b0f6a122a0a7c1b329f2053c56984a307f1107696788eb1f4a239c46988e91192149c33880470c764f3ca54850500ce172c7ab4361a916037400583db0b2203742c98361009e107461393ca86c30c541b0441d8b26013c72b8cb3008e2a644758fa5127636ec20e822b01ad10760238a9911d63e9449d852b0af6239c469851f0a3a23c443888e91842309433884f5060213049f681df0ce622d481c927b2a26410433f86df0b621d8422c43db9b06522c1ed44139cde46e21edc59318b20f3418a89c2879b013c74342a1862a104a0e8c1b30632124a09cc139003a0744150857b00161a8469f8d3b19a2226c68d82d1246e3b044738a991da2550463542a1803a04e40e8800b1a7e34ec6688d2924764b3a0e8d48b05420f34005857b07b6044c0e88d730096226c72b8315080a12e46f984138b4212520e8c2d707aa4b3c4738ec103a248dc35c41d187aa149c33881d11136305c60f8de324aa36b20e8d2cf07aa15ec6a28d670e1e23bc7e888e9111613d436d832f17463ac493d861701ae353c53c81d12a1d044e3388c731966305c29383d503be044a1edc5bd1b0d0f36150803501ba3a746c18e8719860ae4731923b09b10a8612a800b0a56011c150801f8ce22a6400f88eb1f4a24ec1ed8d7285430f3401a82550016360c74382b9003e0d9473180290e1a0c5434682a0879b09540058e9d0ce2007c7454097812e34a210fc52b0af64fec14983de83cb013c74540ef810a01440774139803a04e469d81e5079a00f40058671010a09542c986a11a7e31ac026853700a20b5c68d93df00fa03bc4cd85c50252339447488f1033640e44218871045a192432780eb0c36087a1e6c1e50016007409c8d3b1532011c4758fa512761a8414fc3f519c90796005801d027234ec0f28d290b2611a20f2c67104aa15ec27a8593008e2a6447488ef11d63f447d2893b003e34ac66e804d053e079468e429f9a261c3c75841e5a7d233bc0f0c6db24f50746120953a8273074409c413b8ae63a1a09cc00b027219c4a458e86827304e42c7948b01ba309c9e58cb2827315ec27a800b0b2614ac02381390ae616746108c251d163a1c47488e711d60134388903911a63e943cb92fb12761aa46dd94891be6062414f4139a916011c295857b0016164c6108c251d163a1c02692931cae1c4447488e711d623c43cb903911a63e9443886ab25f624ec6dd88ed29121a6406b8df3199a04e4a8981e103ca04ea16acdf50e1e37820e8c59300160744338809f0c06013a0e8c59304aa002c234801f839a23ac7d288e711a623a4464852703d20d949e785050b96118a00ec00b003a007c0e882d486ff15c42f185332792144434e8011001e0de6824890a83cf388488641d183ce03740e8857b1a5233442b88dd120d631ac672852b025e3c6c88341d18b2202142bd8b751a5215c42f18dd10a6641ac9e48c6b0a22339434b869d0a56011c008893b097a205497688d303a232ea0f3c5270dce18dc06e85931a22079c312858d1ffe089c668810708524cac28285030e1a2054346869106f231ac29f9035118a4a34253860100410de629380b5234a08640969257067f475c52c42278b2218947ff8359009d079e68886e70c6e164c0f3822718d6092c66842d5867e0b5400f801d001634fc69485711ba241ac6358ce50a5616ca19fc2d5003e007400586371a7e344427d82b9072a31acac18d1a85ab002c00e801f1a220b54668833f1ba234a219fc6250b1e3ffc06e85931a7e31ac694804d0a56011c2b885e30a664f2468d85110d2e107400894a501ad0b562c98cd1012f089469f401f803a025c00f42ad88d638aa105c6af1965074615692fa81bf216c445816e812f002c06e8097207a037c3a784212422309c2ba8083093e1b843718f75048a4b6c94b8df281bf15d404180dd0a4e18942c6932b11ce533438682e0812f025c06e92110aea020c05dc43505c1025e00580df09ea0374293903d012e02ec2c9871d03a231cc015853f05ba48fc851845b1a9e035c2118a6683a3092c2c890a72142428c6408ecf007e077c06b82451912066405e8423224102ee2ba808301ba164c0278b830e3227ba04bc5270dce18dc2bd85a9299a0b541ad8713127e23fc0e880470aea429c1a490a3001a035c04b8181067e468c09783a7102e2054105884311a64d2c97d80bb0fa90cfe5d38abc85ab164c02781d185aa351206fc4212422164c81e80df0676328206fc5270dce15ec02380df07b21c4c6d4893f234604bc45e8817102a4b3446488d3279e147c2e88ea081bf149c2bd80471b52468c0978817102a3e9496688c911a623ac9e7851f0a3a17447508a1701be248205ac04b0a4e468c0978817102a4b344648378803f007400581d1003e02d423d421581ae0f340cc833e816b012c2ba8421016a) (ReplayFast.packedGroup 6 0x362c6a491410b9a231c8ae8bb50e1a28ac6f2445b88522a7416c84e701ad10a607f8dac846b164c027823518e6360c6a7815701fe35148158a9d085108d611a8e03057203fc2bd8d951c0e10742e68474846b08d422d8463017a0e3e15c804b09ea38ac417883111921ffc46b85030a0a0914124838f0cc1118e07f8dca88b748f40ab802b002e03fc5d38b030a7e014c02a8459828611560ff9050846b330c07f82348853077c06b81c5046d10766ca91411c05103e6f98423142a3fac74586d5093d05be0f18423030e05ba1cbc6691c564f3c28288311d821d947d288d711ce0ac499c40ffa07a03fa1c8c08900390b160d6918a85171c3c9fd82b506cd08d67158235105e4c8463b4235848a012c27a8e2b055a20bc41886dd0dbe23243ff88d72282140c1cb93851646310a0a5c30b01ad045e30b827081ff00cc044801f037e005c0a587090292159408b85250a4e1f647fb839100fe298c6138435179a014c71080ff0516134c3fd41178112007c0a588930aaa1c2400b8117046a309c162841d1ae50b1621a8b76846b022400f814b112615542a78149022e06fc0198593049608d40fdcb83002e08fc11b84a703f508d60a48017046a239ca66870d2676042411f84a903f714fc0a1414b8112007c5bf81170dce022400f81bf0422052c025842903f63c5c2a78555081e11541bd94cd0e1a04248c48815118e4d9c9e781290b8a08fc3f682c488ab3c5c2aa8ca71d3e11dca6644298a4e14ac214437b91d2239c1bd88c91d82234c1b393cf0a0a3b3433085cb08dd103e0fd814b022e1b9c044801f1986398c207821e83f707ec0a54429a4b632ca0fdd25b03f50ec67638e3e83f710d408b80890762007a0a5c017022e1b9c044801f037e164c0a58f170a9e154c2aa804f03f653343868fe116ce442c3ef9443159e048a0fdcd6718e6087c3868aca8297005c08b8089003e06fc01984290b221c240fd80b3184e052c8984429a4b635ca210cd6718e6097c6b1423582923b04469918924ae3b34330943103be0c9c353801900a6015411a870b1cf203fa20ed01905be333a209c1292551052e0fe814a881f1c341d8cb770aaa3c5a1b0c5270a5632c209dc58d06c1045e044801f0b2604ec08b870908c23a2c293809f1bb239941a9832d0b69045e09d8117198d04ee08b8089003e06fc019813b163e050404a80d705fa37646618ca107ba322481f85ad18e504ee044801f037e496c20981490aca0bf409d85250a4e516c03f8e57076235ca09dc089003e104c44981bf0276496c207841d08420d4c91b833d105e3b044ff8ba311ce18f40e644219ace0d4c19785b4883b395c4e68d72881f40fc2074413a4b6045c2c98cb3194e013c15c8c728277496c08b8089003e164c09d8e63079a0ae46c1413b8276224c65843b18556191a08bc52b0112007c00b925b022e0ec481f8f1709d2103a1eec19507b9103e2c983cd009e1c446f993e30c3a30421d8c089003e06fc1088033080a0ec40a692a88763011c29584f51cc6395c5ff8bfb1ace0ec4a66870d176a205446394ab20e6019c9e7850501720aac20585cb0d1a1b2c875840e880b14ac387938f11ce23ac7608fa51f82097c6b983671b05045e92d80170112007c2c98e8b1d3a045c6c384e9009d045e0a681bf0066045c9548e64822f15ec0a68c5f18b614ac27a821f0cd21c349e785050b8a1a8c080860f022e381c05c85f915fe190c97d881511aa097c42d927b224a1e7428643fd99361154637421f8f2e4fec15a821e87ab164c04b8d3f1a52346c15c8cd0816b484405a42878b1e511a09cc047025e104c49d40b58aea252412a800b027240f405a8e571cca329c2268dac816b027c1a980b50f7a10d4745870f14a902d615c8dcd016a331a09cc255001604e46b38c731ae6361c118c70f06c904e609c85930e5904e62c9804f1db2035c65981e502720cbc0238711113222547d28df3127646a43a7413981ae13042c980d703ca1c44673401f803a04e414f801f01ba0b5c35085371dea08c20e8c321050d007e14f800b03a2007409c801f07aa4b3c69443d587aa239c760925703be15ec50e83fd0a4e42dc67743fd8ce214fc54243d599a2176c694429f803a04e400f83d50016074412a83fd18d61a840258a9911d63e9414f43fd98d61b9c20e8d2887ab002c0e8801d0272007c1ea8a9918d50f6e35094ec87ab007409c801f19a223ac7d288e711a6002c0e8801d0272007c373825501ba0f546358b75008e52a449d841d0d4e33946948ffd00722c821eac8eb1f4a002c00e8139003e0f543508c6b008e0a7e49d829e87ab007409c801f0b26013c6944387a45a1bfc55e42a1aafe12ba0e8c01d0272007c69d414f8a7e2fba086c70d0211007ea45800b021a053c02582550af6007c0e88527070e36ec25c8df307aa0a8472b43d583a2149c21a82d7009615ec715883111ae48b43538523078717e41cdc63122150e1e16b867101a6054420284bf091a17cc2b480d683a30b5c025857b25262a0c60f88e703be3b044698ecd0cc20c9c3538387022607441cd83d528750e6e7158dac870f0b5c18a871d070d074696481d129f2156c2b184af0e15044e7158de2803f1b94025809f003e044a0a7c0dd2916053a1b0c62f0dc609c20a7cc591d0e149c2c6814f19860b5c38c87df2006))) (q (q (ReplayFast.packedGroup 6 0x299a175c3b106b603fc6a280ff0b260baa1d8c2310016264c417888b10b608d4044801d1db2035c173c30102dd08c611a823105ce13fc21d42e78462005c11a81c71f9e0d6c2ba8593191237cc5e0804f1a9e0ae47038473176e3b1c1cb8dda846308d49088235038e15d404183b1006a3b648058a8b01ae0bf41188d731c563aec207423185ce08d40e383b1006a402c2ba8255017a3f3c1e483d1046210261c78d8687a3005c1c78b83176e11ca1d8c2e7017a08d47e7835b0b260ec4027847687630b9c05e82351f9e0f4465983b11ae50f461e48afb072e358a1e4c38f18e50b9e11a8fcf01fe0b9c12a803520163204178c3c91b750b9e1ad80ff0b260b9c175c04f1b750b9e07f8d45046a3f3c07f8c811d8e36a211ac089003e030611a80c101ea0b9c5a08e4885cf0bac060823521b2071407a80ff04aa0b9c2288dea85cf0bac06082351e160bf486c81c501ea13d405e82f1175e035c6c182450846012c17342f184aa091c06042eb81ea118a11ac0c1006e03d407f84f5046a4fdc78594b501ae380c6618dcb05fa392402380bd08460914173c475052b201c2a593f8846b03d470180c101ea118c05e8cc31cc62beca458e48822b011c05e84f5048a201c06b8809084611d41828f3c8183030474380f58112007c08a8295006e4fdca5a80f501fe365406b84091bbd03d66ec803727ee035c78582fd07ba108c30e891f06b615ec27a8235017a3e3c178885f102e2354474854d0b3e1b74389893f12620b9c02394a901ea019a173c639198d08d601b93f701ae3c2c17e83dd123e03fc0418234822b022400f80c11be60a5406082eb05ce0c541ad80ff1b76045416786af017a15ec178882f11d23b3476a859e822b03fc6dd8cb305d60c542bd84f5008e0452175c2eb06b61abc175802b27ee11bc30e84f500960f42175ccb309ea15ec2378047083a04560c780bd0c3a04540e282eb13f90456178881711d2019c2cf82ab02290bae8738f8f10ba217c175441d88de011c30e84f5062e0f4671f847501ad0bc642d841c852b0f4414a80c10112007c178948b1cad0bc6178948b1be50bc65a3948b017a164c1788cb31ae60b9c06b830100120f7442e81e511ae10b4a5442f1817a15ec27a804b199220bc42d927b05e21ffa249c6710ac1122e338800a87a30304044801f07a2091c72b4409874e102223dcfad27090f46044801f01820f441238df287a30f44044801f052a0304123847a881314cc2048c0a88f711ec8548d7288f702f423bccb315f638fa1e8c0c108ee37cc02584470106005c1e844778112007c1238295017a012c06084f51c5638fc919882e883b002406b4295883a0a52237c0ff1b75107607f80c1291636ea14ac089003e030407f8dbb048f0b0ca4a4235974e301c6e641eb86c64ce2060c0890182007a098cc810496351208ac70d254d03f692b8ecd0cc24e1424e8295022a07ac96a8864818303fc00b80c101fa08d418a89491c06372c2a78553083a330c1238047017a0d6c27a8a71279e14142e8932b102a4d9c033813125ce116a20ec9490aa6153c01a83150b26092c1678d83020e141434690831e89090e12a8396846b03f407f85931b96380c0278e63017a0e3c6c140fd818200d400b8235062a4fdc06b80fd0486450454e8a7109d2353a121c21104aa03f41b3870d1292154c2a78315002e03fc5d382431a8a53a41414243808e4cac953881522fd03f64a485530a9e00d49fb80d70b2603f48a08a9d118e3224125932b1a9d03f64a485530a9e0c5407f85931902092c1678d45254e4cac38680fc846b030412a821101fe15ec2c984f5046a011c1b3804f083a450446388d111a6207c97d94a926ce019c3c0810f02620a4c1458d4f031e090a20ec593009e36b41e4c3971a890a2e46388d32952011c468881f00ce0a4c9b3857b25f6043c3348bb525d1090e8a088cd1dee3c9c4638ebf0b9a187405e902b153a43d47c7864d01d24f743ce8763114108d606080ff0af6164c02782351bc6365420e8d4f0b9a0ae48ae83c91c0d08d630e82352282173405e818f153a231c46680d71d7e3c9c77b81c506323e3c07493d50c9908d607f8b47190103061458e0301820a2c11a801701fe372c05e8243048f13a46c1424389ea011c724824314e211ba121c4f5008e03fc6e582fd062e035c12283a7225a1ffc22d8ef281830a2c7018235008e0a2c231821109ea02f47318e4901820734023857b1dce0ad49c78815170e19d446982470486245c3cd851e88eb063405e82450846200442e902e88df4f3c282923308b50a2e11a80470af60a2c1ad846f2282173446788c711a2457440488d3103e1c3428f851d26ce019c08782ab05264ba423586e90dde4a9c17e90f71bbd11be00b80ff08de13a46a2446f808e13bc3938acb206a1fe4a668dcd176a20544639367279e04a42e2902888b720bc46a88e92aea5332145c2350516164c22d914111a2207c0278ddf1a9e2cac6f1445b81fe3652145c57b09ea0a2c8a085cd017a43d4463912d1d7e0bc2145c21101fe164c6d6804f1a8a36a4145837c846b08d422d8dd91985116e11a80170af6116c8a085cd118e4574760846b09d211bc0ab8d4f2ae6433a237c70d118e31b45da8a2b191511ae27782d888b708d46ec80ff190108d607f857b046a329c7838e6308b6) (ReplayFast.packedGroup 6 0x2341bd83692b4d050e295857b27f625b4a7388e706ba4cd2089c0771a362c3c07fc0771a2103d64aa856310a102ee89386148103523c0054077817615d40408949011201dc05d8089038e007203bc01d010202ec2ba91a101ea03fc2c990a3107201dc2958c9d0a4e09d4642811318f903d604080bb006e03d418a85471c7a01da07ac0bb1e1e0e42040c0f50a4e02040af8e56810303d42938525017615d4044816502be07bc7e7800b003a3b640a191a1037602020a1c0bb01ea02240f78fcf003a3b64005815f02ca149c07f809f028606ec3de8e2b105e20d442d888b1fa207ec38782d505ce39b20fdcfcf00163b640fd8eb101ad07ee73688951be9050e1a987bd1d1610d40a1870f15890206aad80811ae907be07a852b078e057e0af80f482cb03d429280bb011205947e7801d2ab602ec07a81651f9e002c044801d1ba23b642938d731c56035c5db882f10b6222c0f782e71be507be61389d282cb03d40af8769017615d4041871905c1057e292947f0175050e9cd80d681eb02ec03b81bb0aea16dc07a41398baa041e0dd862b0aea19642eb85e508fd03d605d8077037618ac2ba865d0f920c74a06924281770224083815f046a04e405d40c1879a360a05dc14301ea057c11a80c1020e00d4044801f035a07ec0b28e631d0e153c2a98555057207bc05d8e9c83f740fc6c140f582be08d4060810704aa022400f903f01ea360c7318cc329160e5c743415f8182041c044801f168e149480f83608273007c07ac1ad22210306044801f020e2d1c0a1808901ea0a7c0839111035a1b9406040f581120a7c0a186e5027208440a1859301ea40fc1188c73080a409c6c3413982861b9408380f502be08440a1825501fe07ec14d8bff1cae2fec6539141014604e214dc15f0096111c178804b088e3a2c715883111ae0f0c9c241fb842236ec6408dad0572409c17540d581aa1ffa0a1c107203e14941e24107820e149c0a18e8702860224083801f0a56330c6ec81fa82870224083801f0a4e14ac29280ff02860a6c1d6cdd919650a6e1d88f0b1d4e0b0c17e868d075a035c6ec8ca1191202f448293550011050e0fd8089020e007c37285270056005c2928c271606369c0a181570536014c22a41fb8112091c00f4107820e01dc044801f207e360c0fd83c5020e022400f8dd900ee06b481f80ff1ae631cc6a2914111a2207c20994aa83f7041c03b8089003e40fc0d683c90056055c0fd43c980ee022400f903f078a041c07f8d730842489c6a243c580ee022400f83b1835a4362083c089020e007a175c57b05d637321d6cdd91901041e0838077071f06b495542f1a28204e61bd88c6820f0bc403b81ad0096041c09c866d05fa0e3c71b83551cc90e3e108807702be012c2238e4d04be20541bdcec111a603f209cc10701fe15ec09c8e571b5a398c2e6914105164572130c06704c20d5209cc10705e2084404f84051c9a0df4745410785e201dc0d6809f020e0eb433682fd02720ff465441398096111c663410780ee03fc0838ca702ca153c2a98138820f0bc4025807701fe111c6638dcd1d3a3a2c0b291410a9e154c08342f1a04e01da175c37b22820a2c2cf41399b5a398c2018e56817715ec22280170e1a4cec08487e11ad902d62c885ef176e1a84557851680ef08d42ba8077129202d405d8235011200742618d4e816b0bc4175813900ba08d405a8235017601dc2ba801701062f040b742f187220bae03b8139008e02ec11a857501fe15ec27a81c71e1e0924420809b1bbe36546f983a705fa09142068ef3291e2324919850315fe036440a93a8827301dc11a8575129208d405d8139072101de03b80bb1bc504e67e78c88822706341d38a0109760f14208823e817702ec1088089003a044ca5a811301760844044801d006a01dc11a857501fe36b45a086a10762145c2e28138822708d405d8211011200742ba8949022505be38e89ee822701dc2c98231046a02ec1088089003a3b6406b8575132620bc42d888b006a026417e816e817708d4908800b017608d40e38fcf00ee15d412a80351082402c6538e571ace0f645b885c50516140a05dc00b046a02ec1248113017a08d47e78077194e38dc72b824514d244b2089c2350226092685180d6822701dc21440bb8016044c05d42318e5a359a089c18d087208d40e38fcf00ee108c0898a031f5652fc79041138872329c08a8e368177002c11a80ff0176130c6a240bb81fe36ec07f8235001602ec0e3857b16e217149e788c9291d02ee7e78c8080ef01dc908823480ef08d41758ed904aa01dc118800b0c6e03fc06b80bb022636546f98d4f089a0fec0f440bb80ee0bac11a805d046203741ad85750106164c02780bb0169044e12a8047001613d408980bd025e04e449d871f102e20547d28d730ffe234c47592cd0ba2092450b411384aa03fc1784077846a01dc0898dd11911044e11a82eb1db201dc1ad857501fe020c6448d951be6035c2ed8d4f0572381c24f86d502260cb4180838f105e00149ae4077846a01dc6e883b189fe206a175c231072101de11a823107223b6401a800b06b615d42c982eb009e035c65984c1084601448d082d700ee189c9248ae71f562992175c23504620ec417583911db202f40058d7318e6035c211853f0792288c20443c99db215d4041849f0746)) (q (ReplayFast.packedGroup 6 0x3fe0da811301fd06d600a8113036a076429380770b2631ac1be812283b3076438681b50226007400a852700ee164c69f812308a60bbc28141d9836a00540898077043e31ac00a8113003a15ec29382ef22b906d621980148247013c6684115811a150447488251f4a208446985272682200c3b282b11dc9044e0918113002a04540da883d024e0d7c1b48ecd10623e947728ca0836b04542b38014822b048c00a919b061a209441e8fa50229048e1818015024606d427f8593107a0cea0dac527061a20f48cd854111d24d042e284ff0b26030496781610015048e00a812309fe164c5e4833a824f149c2bd94cd11ce3b044698ecd0cc20cc41ef4123822615ec00a8527061a539c41e88030e1a1a3400b84ff0b2611845929035251a231416f82cb094e048a08ac593009e1082089c57b002a149c3d7401582260054058c0771a35005608980b11cca044c0938015022a06d40058ca710c6398a0dac533194e398c0da874d1b5906d6023852b0af6069497e896f1042209438688d31f4a109200ac1131c6e04540938113016206d40058535006201dc2bd8e632582067c3388827282621b477b870d054e0054107934f03b1083e34b8c0117fa083c30a860b025217f411687c1096e1fea107c69718022ff42ec850b0f8214620ecc1dd064a2ae200acc010a6a00c45fe93df164a1b242e282cb2a26193c35a8de30f661a1c3fd87f3002a12a471041b5822a049c0898be71cc6359c3e881b4824f044c71b8127022a044c0ec800b2496329c97c8dac83b304540938113290a13d49258ca71b5a378c02380e121c1049e6e88114824b229c4698cec822b395c089c113022a0e0c0588e8b022604541c18113022a02c451081251ba2331a092c12703b20a9c2bd919b1d3a0c34005949b0e1a19c40cf8c6101ba14dc018882710da208476080771b9a09f47158d8700a204947df858f063e2bcc16f82cb1bf20fa20ecc5370062466c4108ec11ef238ac6c341279442331a08ace3f022602c472681150af637440938ca0822b1c3c2bd81150016076472441ef8ce2067ca094115822a2f9c650857b024f14ac3d741159ac639247e0882f0a824bf43a68da8822703fc00e80b1022601dc695870f290e319478380770f76332a089c11301fe00740588077017e1c3ca438be718d5044e07f801d016201dc08981150f7634fa089c0770226334c2a88c62822701dc02580bf088e14ac63540bf80ee34fa058c0bf03de044c72b8d73041e049c38c84fd0a7e1c6480180b12219083e2c981270a7e055c52d8bf105d50766181949a824f0b5471f412585560db4a07807c817f07bc08980bf249637440938dad194e049497c800a824f14cc2b885e30a22003c00693c90d2e1a746e88077002e049c2c88f0506060c7c193808d1052202451e852b19422d1425e90f70daa09c2093cc731442358a092c0170a6615c42f18511001a4f2434b869d1ba2009c25e8ff90302022c4128fa508421644782834b069a4af430a40bf83de044c00b80bf1cc607640188c011ace2c84042859117ce04940058dad024e2f8c6f185530ea209fa0ecc0770af6329c2958047077e083a05fc11303de005c29980bf006207646c18c5918b907662bd825f05e201dc005819f0ce20c34018801703b213246a29035200609ec13e42f1802e14cc5f38b830535097e01880170a6639246b18bf717ce01440928b21001636a433884cb27c902fe08981ef0a6601dc2bd825f05e228841868379001602fca4d4379802e31cc5a2867c85e30bc4005886319410bc600b8d6317ee19f212fce491442330a0ecc125024e07540ec40bf8e1a02fa0f7c01d022601dc2bd825f199634245ac8d1316b60bac0f78c6485d7406416f8da684bf01dc68d801d00ee045468880770af631ac66881ef8a56097c0fe9135102904565f38cd0822704540898dd105d6395c6e881ef1c7d0bb63e4900285d7044c08a8dd1057301dc69442758f92249208ac113022a09d472b8bfd00ee012c92593c90a661a7434b8ca7180236b429584bd23ce002ca428ff901c207249db934d064a4dca13ac27505720b565108cb2857338fc13ac5710bc64f24299869d0a220044007801704ea28845a2837884eb178c5fb8378822b044c00e80771a5201dc47c85710bc64f2429994850a22009c34e8011001e18948248ff9121607245a78b49163a04545a54113822609d473181ef1c91044e15c827502260b5472b42e78e3203d2170c7070e0a1f9435882ec836b06d497b8de285ab2ff40188c01164215ec26487df1b5a08d441092fc836b4bf455f8dad036a035a15cc27503de044c13a8e3f05722b0400542b9802e055c29b8a5b05350a7e2f594c88537055c62542758226007400b80771a5200c45ba858d206a1f7c0ab8b210e3213b426d87070e060acc568423580963b0446980a5099a495a0fdc325148904ae2a9862d20ca35ba089c113194e04ac0898ca103df454c8cd415f864a463a095c11300ee31aa089c04b0dce15ec27a852b0226057c0c0808b289a30544b791ad104220942a0877f1d820a347d288e9014a01942ce836304322cfc1bd90e10255057e08986e702be398c5108e4882cb0d8c8a5415f8a56012c2bd88630016523c2a092f701160dec0d4881501ae019427383d28287218c005852b0af6050ca47854125ee) (ReplayFast.packedGroup 6 0x46945da840b118e4f3c282845b0eca43ac3ff80b901b2339401c87588147002c0b6891f09d201dc66880771a7608f46948b7316de00541ad800b04aa37640518c6a847b3ca400a416d82da002a0bac59302e905b60b6827b0a4a14ac2938077002a15ec00b8b751a3633446948c6b00963f0435082d71ade055c418854f0aa63fa446b80552a5e510c861823c84f705b403b8cd10096346c2238cd084c32bbc00a416d80ee164c02780151a3634a40b68c6b04bb14dc84e416d8e1e15ec295896d11d223bc473893d11a64bec2fc858f03fa05b2111d321105d0046008938882db1b6c1978ba30df6185c3e7866e826f231494681df0bf2296492b40ff998e39941eb8e8a81ef22cc10540239ace2f9c653401d82da495a00ac02300ee344400a8023003a03dc09b80fe831b02f40c680e8826f01dc09b80770a56011c48f84e919a20e5410e826081ff03fc011801d002a01dc09bd0ed1a7d03fe09b80f7002a008c00e80470a560ae410e853300ca04a452d872709de1fe43ee80fe843b14ac40a8fa5176a324209bc0150046007403b891f09d2334207fc533123e01940338129055618548f7928681ef008c00e801500ee37646354023802a0d6c2bd859301ee149c03481370446011c1ec8259011603fc9608023143e07a4464821d0a0614143899367127e205445e88d31d564f0a12cc5270af6208441288d31f4a232c9e18ee52956140c2828293081619e43b2887e844704dc00a80f70a4e1214650413781ee149c2bd84f501fe31ec12c8047044604dc50f92f90a3a150446485030a0a4474348825d075e205212cc0ff221200542c980f70a4e01a42a088e9299a1c34108891f04f611a207fc0ff0015087e0c080470a4e03840f894c70c5608dc2a7812905c503fe07b8527002a049403440f781ee03fc71f821f10c64be4724924b1b5104ce023852b0af62084412854111a63e9447493c325f60194033859f021e04cc14982bb25d221f40898c6725ad087e00a80f701fe38fc12c821f19420b74724827d054e36a213ec19f0096084406e857b1f8a4b748d688210e1a077c469828e843f03dc00a8ca1175e358a107c71d04f503fe07b80ff043e005448f800b04fa083c2bd801506b614ac1588e4925ee4bf46ef91731b510ac602584f510421504469828d27861dfc59f427d9bb2328212ccdd11941087e00a891f001603dc2748d62841f14ac10f40ff81ee38fa07ec4e9001503de00a80ff01ee0c1c107801501fe03f413e82590af6526c386808d10423b047668327002a14c4158826d00960d5466342b185ba15eca4d870d011a2084760925703be234c298804b051f2c9c86185332ae22c9434b842f0c161f748934259811a20847608ecd064e20a4404853104b22cf455e91851989096604688211d82495c0ef8ecd064e14c4147871d17260962147cb171d3909f607f820f002a002c6ec808d10423b0476683270a62012c1aa8cc704cb1c74136425fa93e1c12107c0ff002a083c07bc52b07520c1c07b42578a5615ec27a89f70a82022c31e88ab0dd61ba47668f872785083e00a80ff01fa083a116c6312afd083e743804b0af632cc6ec800b25822084469822c81ff083c07f828f0e1a4424023852b0af6188a07fc20f01fa095c00a80ff042214c42bd825f033e19c4a09870d04ca09ee1a4826d89fa2af2132c593175e191212fc593002a08440268baf0a622cf41ac8cc484af005407e820f01fe15ec6c1819f258219c4414882b2826095c639857b033e19c4a09870d041e14cc00a853105ba00c4ab88d87164207b212cc58d00622c8429982e083db0b740f64257848a0c1c404887b06b62ec42c091e323f231cc5c0861b0c320cdc16e92870d1a0a9c27b928504da35141ff83ab11be0afa0f6c1ed17dd03fe005853109d203fa107c0fd002a095c10788631d0d095e00a83070016095c023852b06b615ec0468fa729ce20a44108825055e20244698fa527864bec032810f23f24ba212bcdd9123e13a463840fd860e03f20ecce8b009a35ca07ec01500ee03f42998727231e29b419140fd811a208446980fd001600542bd81d900960ea4659822d8a7e0b743938b25245a1a0c3538771276a148a0ecc08d104a3e9441088d301fa002c00a835b0af60764a73820f008e4be47d393c325f6019415785f9025204b411686e725d108b62c98d73009a3f546de420f86b6082a0ecc35b0a56082a0c5c359196903f60ec80fd002a14cc11640fd802a0764107821100ee095c6598c1301ef012c2bd84f5011a539c4108bb51d82234c14686610efe03dc07e818b21c1095e00a82dd04ae0bf41888435171a035a12bc01505ba01dc2bd808d29ce20843868ec11d9a0c9c864420f8a4a083c116c91f00ee4f242f1869d0d2e009c25e8ff90302072404588211d823b3419384ef0e4e08b2107c52b0759076610781d8845b0c8c1c4421f808e15ec9e485e30a661a7434b8027097a3fe40c082590115076600a8dd903b2087c63980470e1a13bc4a0927d26de1efc6b993c90bc614cc34b82650ef2185210fc57b09ea4cfca7380ff11d223ac02393fb12de3e946b9825700ca15c406a8652841f049400a41d98a56005409280fe836b06c40704125923e13a207fcdd918e5005607f80150161044e27a8124802b005407f84ff00ee164c11883bf1079))))) (q (q (q (ReplayFast.packedGroup 6 0x271c05f8017003e01dc0aa8c271b76126407081a30562035a05fc0230162005402e801f04aa15ec4e3822701fe395a011c015017e1a841fa8015017e02c400f8023024e04dc005825d0922093a011c015017e1a8416b853700ba007c2bd8dad1cc64bf441088d3164a54bc38686a725ba002c0ab802317ca184a127cd45034a360a05fc0b100ba007c00a82550af602fc72b80a301fd02fe00a80b1003e089c0aa80bf1cc5089e00f859313aa11b43878230841714948d94127824e02c2102c19f02c704b4005412780ba007c00a812384aa15ec07fc70f0db60c0c197808f10523f4449e880906e2507c37c86fb01df3d3415e827910f9031600f857b0f5d02c602e801f002a01dc077835b175e22cc09181630162031410280fe818b0b3c06285f10016049c0ce80d6840b06041678017184e10d40d5800b215a40dc00c805500a6425a0d5c211033a035c18980cb049e4faa058c181175e22cc1678017014602c40058149292e01fc2849303040902c6108819f10460f9462c80b082c7048c00f80ef175e22cc00a807702c637440bac2cf086a36ec24c81a32276035a0b1c01f01de048c09b800b002a0b3c5d788b31b66028a09bc19f032e372a051c0a31d0d048e00a80ef0246007c1ad805d01fe04dc22b8dcc826f03bc091801f06b6017407f8137003e03bc1ad805d01fe0054167857b0a6a4bd400592dd0e1a13e2093c31302c5048e0918dd1024603bc00f8baf11660d6c02e857b0416012c78d91ac8247048c0778015059e1a8429b829c82470054077801f175e005c45982cf00ee309c21a81270246002c81b90ad22760154029904f01ae501c0d5838b011e37cc1938a951041049e00f80ef175e005c4598e87086a309c02e835b04160054167802f1b764bf44108ec11d9a0c9c091800b28923d12091c01f01de2ebc00b88b31d0e15ec6138015059e00bc963852503d903be00f80150246049c0ba812701de399205fc1a5033e064c0d48dad001602fc6f142059db60a7c41141f38d420b5c7cf81d081df007c89f812701de361a0bac175138e3a720bac1a5033e064c0d48dcd001602fc70340ef824603bc09bcdd11d3903be0918015003e15ec35082d701de09746e6800b2a824b72093c12309360052091c015005e007c03b82d70246049c72b8e8b02ea35cc09b852503e6035c10281570bba1d646dd81a3227d08166b98e570016067489f41f39ae6395c00b81f2826f05d409b8d7283e708146138595051e36ec0f980e1227d08166b98bb71cae005c00580cb227d05d600a8bab002e0b5c017827a8197309c24c8185019637ca093c123003e081441e81271cca2d7400a8bb71802007c2368017044e002c0ba8dad01c20ac60f9828f85ae00bc29f81571fd24cc402a84df076a2c1a113cc01235e065c6f180cb1b59049e00f883d0a4e005416b8255024e1c341af8ecd105e20c446488d70a0a1984346959c840b164c1188155802a0b5c0aa870d0a4e007c181959882ab007c1818b528247007c00a81231cae3a1c74582270a4a05546b9913f014706a40cf81a50326035c0058dbb014637ca0aacc2705ae005c017815517560144240800b293a01f46dd867117b204a4102422782463a2c7438e57003e005403b857b044e35cc89f828b833e06940c9800b1b7645cc6f94227984e005c0aa800b252623a42a08cd7287104b60d481a503262d546d74123803e164c293804f0246398c6b3812d2ace002a091c01f0a4e005412a8123107a049c1af8ecd105e2324282868d044d048e2c9804f003e005c0608461170631ec0914227803e20f4293801505ae0954093870d06be3b3441888d72b3d07a6187819d118105d62ca8014825b007c2368527002a398c60c86810352378c6d680bf81ae028e0a48fd6812f0c3c4fe40299bc23f5c06b401f802a007c5778077044e05d405f8d29012e012c00f86370146005412a807718d607a4226821d06ca00a4032828b025a08649e792570eca0cfa113c015017e025c03b8227059e34a4293828f0e1a2ed41d28b24851f025c91d94cc844f089c051821100ee0f5205fc227017d09863df8656812f025c130801e84f7014429f807d02b618942c78fff240e2c14a4e4097844e028c10880770b26025c6684227803e098400f80a30422037400a80770c4a089c293827b02e907b638e838703d909ee16b802f16b6053c4a884a72069089e1138137003d090e1a4858d0e3a2eac16894dd09ba13441b583e88197032ca2e83412a6d089e00f80a30422037403b859319a2089c6944163a7d6073c1de9428803f028c108801e81634c0ca2e834123a1028e05880a321da002a091c27d001504362958243002902c6058810d024609ec295801504aa01dc1cb8d28821b048c13d8015007a1a8429985df0a2617642f4810c82131f6c084410d8aaa154c2a780a3002a2edc29580a300ee005c5ba87530fca04340b1427d8a7e0a6a13dc27b024601dc68d8077001631ac69481570a7e149c715883111ae11ea13dc0150d4214cc051807727de31aa091c07719a2028c005801500ee164c13d81231a5109ee00b8bb7007a1a8429985df0a262dd4893855302db1f9489440d98bd63df2051c0771a7e002c0b6891f09d2028c00a807719a22bbc694852700ee00545778d2900960d6c12a84f51bb231ac10e83d92672) (q (ReplayFast.packedGroup 6 0x1c3400b859304624e3c0f28591176e0cac307869f0bae20ec7ba40cb8102007c03b808d280e03dc056801f011a0bf404580810a5600a400a80770af635cc07f881511a64f0c353810d077a121c21a8d73002e164c00581d901961b8482c410d984e36ec0da849881ff020421a8181015a011c295801500ee019c13582ab2276126207bc01f011a020403b8cd6810302b4295801f01ee027c034801f01ee11b40c080ad0a5615ec07f8a1f010103fe00f8541011a2d7400f80ad0a56232428185c50a82023417e80f708da04340c08029002a401c6d6951501c103de056852b0052007c00a82550af603fc1ad817701ee205c46a8a1f1dca52ac97d93c30016102c1498069021e0aec10f811c81ef007c07b854100ea023207fc0f7015a007c2c981150a8203fc04641158a56007c00a82550af6205c46a8a1f1dca52ac97d93c3021e102c149811501ae096415d937f023b2b5c44241158af6007c29588e90b3e205c772801504aa0da408a40ff81ae0c3c11840f7803e02b400a825501ee0d6c1ec870d01fe2344464881f143e3b9400582ab227503fe07f80ad06b605dc0c0801f002a09541ec870d062600a445980170a561414ab1868d27460474271913b043e152411d838905822e9c39a411d8b26002c11292f91b9903fe00f88b3015a00541a480ff11a2232440f8a1f1dca002c1558fe281ff007c01488b306921644056835b02ee060400a825507b21c3418980170a56140c2e28c3f26760a0a07bc01f005202b4295801504aa164c11883e7022a0da40ba8ee503021f2440b906d0cb502b605681aa8183331c2238ca6815b007c056809f1166008c0608ca6815b007c0148023002a164c08e88b3123e2d14056864505a203dc5a9870d227606c406b84ef1912123c1c540f7803e0fc400a40ad803e22cc1a480ad16a61c3413640ad803e005445983090486035a014c0ad01ee00a4743810d003e027c4598e6281832f2400f402981ee14ac056801f002a15ec96380db0302064c0938029062604b41358815043a0dea014c0ad01ee036c0c080c10a5615ec00f92c70016012c00a812d01fe00a2096c0ad01ee036c0608226824f007c05680f701b60304295857b258e058a07fc4470285036e295801f011625bc089816528990306295857b003e012c27a846d02aa0304760828d1d9a14ac2bd801f258e005412a80db06ce0d7c09f40f7815a027c011801f01ee32c4459801f00462f2465240f7815a008c659809f003e22cc2bd801f0a4e11b40aa81a90d02008c07f81268183149c46388e70a06190c0e640ad815a3a1c00f80f70a5602b4060835b002a15ec963800b022606a40c981a5025a35a46a581f71a8104b600f80c106b603dc089852b0af64b1c00580ad030204b427192b08227007c023852b002a09542bd808b12de208441288d31f4a4bec9e1806700ca0a4c205810f057621f44968c670bf61cdc30c81130d5903de05680c1123e008c63884e900462cc42c9891f009a062a056c0c106b6007c00a825501ee0f643868177015a096404682d105fa4a9a056c1810a4e002c4118137143e0c4c0564177803e005412a8259011503de07b8023198503de060835b09ea03dc023813f039a036c1d988f0827f007c2bd813f002a095463d83670a4e18f43218503118e23444698113103e4bec9e18ee52956043c14992e881ef03dc06040ff8416035a07bc01f18f6002c1ad891f09d203da060c023003e15ec07f80c104ba06041028e551ae239a41b0830f034606740c8859b1b72002c6f88e89019207c48b7814d166e16346148176840b030400f80ff040a09760608e87003e0974295857b0116208446993c30d4e25bc06092c7001609e46b98aa51d1509e6295857b11a64bec2fc870f022641dc6b2425d8356030612e80ff003e164c06081a901ad04762c9811c84bb164c06080230b2604fc08ec04f18e500a60a6802881ff03fc08e8e870516007a113ce87003e06946dd411d81fe164c08e80c10417007c2938181004600542bd8c7b0326055400582fd200e234440f826b191207de0a68fd6823b164c0608527003e164c340804f1a89036e023801f0a4e04743bf80da82ab4d043218fb081ff03fc743801f02aa002c0d5896f0b2608c46b9870f210207920d5c02319650556011801f10c632ca07fc01f002a149ca5c85c501fe002c80a859302aa03020bac01f011620947d289d50a4e005412a804700ce0da412c4155803e149c0118681190204fe2bd8527003e022c41088d3086e1504474882511963e948c994b9008e278409f4127860631e207fc59318f60302062c53f06ed00a60d48193005102fe1de81c1266d02c60ab86128047008c05f80a388ae0052011c0bf003e008c5d788b3002a0b3c00b80770162028c0d58dd9001502c600f8023175e22cc0588435017e005416786e7018a1494aca8944818b007c0118baf00ba0d6c07b80b113ee150404782fd003e008c5d788b3017e00541678077128a006c9f59406817f008c00a82cf19b2007c0118baf116600541ad80b100ba01dc07b817503ed008e0588015003e164c01180ff138e02fc0c080c51cae08c429389f7107a232417e900716b9031605f8181002a0b5c01180ff0416031405840ff8046005c00f8015017e03fc6d68c0101c2068c0cb80d70562002a07fc0150046) (ReplayFast.packedGroup 6 0x7dc7108126834f0b5c44e413583ea055c49340e39cc23c1c0718d371d36059c6bf40ff9d3620847608d7f1f823a3a071cf070b1a13f40718b6b0fbe3a5c5ca83ef01fd038e84080e2821f160c11a40f58ac610fa071d02701ea034c31b81db01ea16343ef9027021e0c8473b80d30c6e038c83184ed0fe62aa40d340f59b9218dc27e80f517fa09f207ac32909fa16340ab8f070fbe03d427381c11eee0e7c08681ff197603fa07ad173005a055c108805d005239dc19080f5026a0c3c3a340f589fa055c78380f5149a0d3c1f583e30532437207ac0f5045e418a09acab9153e04d433b410d87820432037c30d00dd02a641b80a8844b398410fc0151cb901de0e28076843b14b4a4741fba69a07ea105c4310521016e1f683eb00b612aa08fc15716ce08dc11f84db20424374126811f05a5008630985bb181e07dc87d8020840b054424641f78ff612a43f941f19682091a0f2c0151d25035606a83f483b3178c2b8817f004e09420e8ce45074e371a0e6c2b51d6d0486090825300e103de38280f71e9106d62e285de817f052405f41b186122f120d5c41f136d06a65d08d0a816318547c680b0834f2804501844113f906567488d391792360209bc5fd1f99048e091813701c23702087c3a3021d008e0c48022825718bc0954191968207420c5c1fd067105b6317816c82ff18a41304177828e0aca0bac5e714f905ce187894c82cb00bc17241638eb6228a0aac585186904fe1fb813e82874084765413f87e60d3c1b541378246064c0708d8e8267005c617412d8016387a093c4db09da055c998401180224cda091cd2f19be063c678411d81ae0c041848d14822b32ac07f4113949228dc2218a3881c7038c73b410f895e5154790410d8bda040a07fcacf069e1c1a014c0291ced03de25a84b10e0d038e0718d35034e3382071c1a90346371a014d3e7005234d202fc87b108a017a06cc30d048a0cb476240d58d1a3ada065c08d1f4e539c410836304e50306434886710b63b0499440b5861a1df2056c2ab2b2d028e33881e3122502061a384d7071101de0ab930a80eb0914211830508ea02f414a406783be0c9c12f40238b06012c0114029832a33ca011c1e3076d007e8ce930c802b0054014857b004614ac00f807501fe022c07b859d2b1a002c033808d061201da033c0ad0af6008c295801f00ea03fc04580f70b3a5634005808d0b3e043438682fd00ce011c00a8029007a095427a8c5718a6372c731900f09c61a841688b3f29ba0a24193824101aa4d8a03ac081002a00a4577801500521a8403a80672772398a03ac07500ce00a400a86a1016a03643878aef1d3901d600b8067004600a400f801501461a8403a92f90016036438680c1011602340c081a301c20bf406b80cb09c64e8c168838526a20d24ab48ef11b05036600f8023008e14ac00a8029007a15ec27a93fb12de167ca7382ab11d223ac17e82891f4a090408740cba90a398a051c01f014645dc060c70d002a00a43508023008e14ac2bd80c080eb2bbc6e54067803e008c295857b258e002c03a806701fe03dc97e92f70b3e167412b8dcd22e6381a033c0cb003e019c0d480230a5615ec963800b005201dc00a40cb803e019c0c981a50302351448d8d94816b028c3878dcc8147007ca16802280cf008c295857b003e011c0148015011625bc41088250e1a234c7d293c300ce1a9c15583da80eb01d4011852b0af603fc07b859f0e1a038a03ac0750103028c014407780ee035a03ac0230a5615ec00f8047005200543508075034a4bf44b78821104a1c3405a4075802a00a4350801f0046011c295857b00ea1c34040808b0183208441280b591a63e9456693c28103008c295857b003e4b1c0058193204e365203ac075004614ac2bd801f258e002c31b835b0226093c0d28193214207c46ca4075803e008c295857b12de539c0d281728047005401480750a4a008c00f86a11b620fd46618c8125fa20847608081198e48dc0408023002e164c63980b5194e13a432240b58046005401480750a4a1a841fa8c81003e36c46618081198e069409140818046005401480750a4a36c4661801f0d420fd464092fd104e3bdc41085df007a144c2aa85530a9e2d1400b857b176e449c3f28081046a31ca040c7e50b8a05b400586712a26199c6444075816a01d203bc14d01b101d605680770046012c060801f010201d4065933f0e1a05fc03b40818196008c0408cc28197239c7608077004638ac65340b5847a00a203bc029047a01da056c01515de00a203bc0770a8223a400a8029007a008c00b80b50ae202b205ac023198615ec03b854111d2167401186710016329c9c78379198d02b66398b45194e02149c780b5198d02062bd859d004619c40058ca7271e139c81a8cc680ef008c00f9177194d00a6040801f015a14ac01480770af6032c07f808b011a03dc2ce958d0016501c21a8274821f0354032410d86d20d7c771882d1d9903fe023852b002a09542bd84f5104220942a08ec111a60a347d288e91d9a10dc033859f06c62cfa07bc01f011a011c295801504aa15ec27a88e711d63b04469828d1f4a10dc82540cb810202b4023852b0052005412a857b01962084412854111a63e9447492fb2786019c032859f0bf21a9c15581291ae603dc1ad813320b6002a07bcc271ae6))) (q (ReplayFast.packedGroup 6 0x94208fc0b1023e001c48f81e5002a30f41bf411f8162001c48f811f03ca13a492585330bc61c9c0ec860b0c2a17fc0ae83e305b631d208fc00703ca076c00a815f1d2a2bbc00a91571c8503be29990650a1d001e10f800701db005465c40098db625c2003c0b10012001a05dc671025e289a03bc40d1c15002648f800900ee164c274804c80ef01dc29984e9001602ec0778d31296a20747538c0b1c86035c6e1868d0b8a04bc1d3843d080102ee1098d3080ef13a4005848b01da4b044138ef7104a21140cf857d28261c3400a8c3d01ae3ca472180771bf62384a778dc30f6604f405d40779e52390c06b8311258220a440480890c6e4c7c20f807681db4b044138ef7033e15f4a09870d002a13940768dfb235653ba076cf291c864b04413886d10522024add86db21ee4c7c193841f01da370c2c581df0b1e18c483d4009823e002400580150a6635e46988041291620747218dc3115e1a546fd4009802a35e469880411e160ec416194b50e120bf46fd800901ad047e091811f2581048e005874d002a370c97e811f90423b0400a89f91af1001e00380da81df06040d090d91a3d001e0038349019b247c13240bb865241941fa40078162036c003891f0e4213bc93e85330ff21f843ed80bb0d2e0a140a292bd05921acc59340bb8e4213bc3fc87db0fc214cc93e91a70d92051435880ba800f001c48f81db0016033406dc0151d29033633880410afe00540af80cd2582067c41091ad28263b040ef81e30e1a4184193836b1b8637ec01d83f50b1a18c4a7e8b2105421ada02fc71d200640d4136918f09d62b7a003c573006e03bc78583b11e2e4fdc17e831521b2060406b80070082036c6fd80099b861a4c72140079a9e35146b1861d017a002400383a710c2217402f847481df03bc005867103b615fc60f92150a4a20bc60590390c2103be48f80ef002a03fc6fe40ef823e2a3400a8e950ae630f40778dc2823f002c2498e9501ff30f45b440ef974a17842fa847e813718c424b4081835a16340fa8631200a1e947e481ad0e3a138c18b809b071a02042a9923080ef081c03b40cd8ce204bc65684b725fa150447488251f4a208476080410afe13140318ed1064e440a04ac17b02f210ac06681f6811f0c3c69b407d8946129ca7e40778c6251f2010c06f1ba2006e03780770586008400d815e8043006c0378077058634da00dc22500de14dc03b80210e4a006c16b86a11dea35bc095854f28860a3a00dc01b002a01bc03b82c300421c345168149026a1d34091808f1052390c4048f07006200540ab807d174235ea03ec01500fa3a5200dcf070042006c6bb81670e323a4200dc06f0a6e01dc01880210e4a055c52d809505ae3fa4350828f0036134c0ff847d1eed02567838d7f012a047c4108ec11f82052474d40958e9a01ba03bc07717ce01ba03bc225004201bc04a807701c7057c69b40958a6a3a9c3618db280ef01bc010870d0e4a01dc0a4853502ae296c9a180151ba20c0c018809505ae3fa43508127007e0154a9786b520de1fdc33182390302023c4108ec11d2a3bbc6bc4095802a00c474a8e4300fa35e203bc06f011207cc0378dd102921d3407f811e80df01dc037821e80ef3984037c07700de02547e7815e812b01bc7e78d3700ef0254028895300ed025603b825500421c3402e80950292038c00a8d7b0afa45e413483030db645dc197889712721bec4148371283e202407740e3812a01dc010870d05ae00bc196830324de023429288211d824d9401f8f42812b35fc0a4806f1f9e059c0ca4077804210d403b806f1f9e057c03b806f1f9e34da03bc04f00de008403b8719012901de03780210e3201da04ac015145a02344108ec101c607242738d791d2a025454b40e3802a28b40468e43104a21144108ec102c203142e281a91af23a5406b8eef074e068ca6740779f9e01dc07f808c80ef01dc69b406f82863c1c071815f00dd038e071806f03b700546bc40e380de008400a871901c506a600a8dc282bf0054698406f80de050e01087251606014c6d382cb0a7e055c0158a5b08b101de1868e4680df3a0c69b824b029205840ab93430b76171403781430d1a43ec51a917300ee3b6a0a1c0210a7e055c9a187870e4a00bc16b81271fd201540b085bb2a5e4e4c35a87750bee01dc1dc906f11c6050a037cd7f1d1e391c0378e9a82931c64010411fa336022c72281a51b4902fe474888b035101f6186926f0a4a01f2058c0151cfd02b67778e94812b077c7bb407782ae3fa400c80be804301dc0f880771f9e0254010407d86661c3c8cd8f0310420aac760807d007e3bba03bc077043e01dc0568b6b002a34c400a8f071af202c4071c1671d2902c661e8535053502b6071807701622dac00a8d31002a39fc00a8f071b863a4c61e8d7904ea14fc0b0829b01ae171474a830f03460f2c38780ad1e0102c631b80e30043055c29f8a5b01621d140ab853f02c205dc01040e381c6087c03b410d959e3f72071c2a701c605240e084e7047207fc0fc927d073e04341478e210a7e1a0a071c0d7029201dc00a8d31061e14fc5a1815e812b05240df823f09ce025203bc0e303e2038c03b80e3012a055c7e7802b0a7e05840bb8a5b01621d143b681da812b055c0158083084e3c5c0df9001012a047c18e41f785a645f20edc53f0ff6) (q (ReplayFast.packedGroup 6 0x1a004c009001501be29f81ec809306ec6a6401b805603e2004c0070002164c6ec806e8003164c0038009004203740008031002a30f4095903502ee25542538d6c8013001c29a859316d6000401882dd0e3a55c40f64001800e374400a8e93002a3a5400a800700022ebc00d80090afa164c010800b00920474a4d8d308093001c0008baf0012014478581910639002600a8001000e00245d7801b0afa164c01081ef0015006e3878e5c80130024698857314ee390a004c00104aa001c5d78051010a00c429b80090092224455b8ea700f2051c16581208013164c00380210916345405f899a80030794000800b0b26001c6ec801a8003005474a8015001219c4003857d1cba35e4387899b0666287447488ef11ce37ec2a088431fa23b0454b8eef03be00fc00092c11a624b2c6e1819b0a6a43c42e280e70252085c7f382ab06e9002606d800700120054785831701ae52d472182a90896370a004c57d002a34c46bc80091e52390a035c4dd2af901862ef8bb7224d010e03089ec800f03b402180151cfe01ac908800680d701dc0218015000e2bbc73f40078086005473f8073000e005474a8015002e03fa003c043000e005473f8077007a34c40398e951d2630f400b8bb70d4245dc4108ec100d614948f485130bd6153c2a991271b8602944548d78814b1f940b6800b253e02ea035c01522ee20947d288211d8220ac1818e9500d635e4052800b0916067c0da8fca814b00545db8c3d002e177c0b6912680ef010c00380151a6228b4046882910f6390c15a80731d2a39fc1ad831f048a3adc06c82670d1a35e41fa8dc3074e035c840800b025e02cc512903313e101ce0218007002a39fc039948b008601dc0034073802a34c4387857d00ee1a841819179065e01cc3d74077802a1c3c14b8e4280e709a42928897101d010e07680df008603f403980a500ee01042bf852d283a15d404180dd0b260d6c02780150e1a3a5409f89ee814b010c03980fd0a5a01042bf941d0a5a0054052836326723e9447580aa814b01042bf8015014a3b0447380ab81564e02039c04301fa01cc33493cf0b8a2dc403bc15f008215fc2968077019501ce02180fd01be084433493cf0a5a14143b285c50afe00542798e95186e30ec74985cd0b8e370c9d79173029a37ec97b8d31037e00cc0808103018e042c2cf8073016e23a2085c58d187a164c5b5870d0fbe40d48018fdd0ede03d456740fd8086164c1ad804f03b503ee00c803f2382295a06fc0151972010c2c9835b009e00541ce8d78816f49a493d40778a5a15fc03b93470912239c1ae95a880ef0d7c1b48a6f20c101ae93781eb0989000e21181e301be20bc94a800300023fbc17c405788461b6c19e8aed105e216c4458f0d02d5010e021821e808b1e1439e87490d4a1b2a021c91f00ae01dc021903d214615d44a480850986163c0058ecf002a18947ff804502de3a52022c01501ae370c6fd811f1c85010e03b8057000e03ec00a80fd1a62005461d8c3704aa14b405b8dc323ce3f14097819700060004022804310522094a5c919310123e9442287650d1a01aca5883a107fe4e9443f82bb05fa19ec43e82f503ae0be205bc0150b1e14b453d8dfb273206144148821104a15044048ebf1f4a232c474956301ae04440d8842306120c9c0ef8545016e4e5401f821926cd03f607d8015000e14b407e8dc31a62390c8f38fc5025e065c000882523263e9442294b104c601aa07ec0fb002a01dc02b80070a5a247c0698a7b1a6230dc61d8e431bf630f4add81852682464c34780fd06b23a5207ec52d030a464c3b29399104213cc2be86db040103ee03b891f01f901de0ed8015123e001c02b80fb021618942968077207a036c2c68fff020e002c0a28dc280ef0054020891f021614b40a48317062a035c03b903d0b66370a0a4c10b0a5a05242bf8817105e23a48d290a52702086400541499dba0054085852d1192140c2e2800b1b864b6c0a2d2171bf5042e0e38b712222171441c93cf119e2324404810b027a361c1248d4f0cbe358a09ec575038e35345b8876d0c4a020c2c6849f1ffe10fa085c57f0439015e09e8007123e00540858e93214e015c00680192142005461e80b3069214b489b820d040e002c24581451bf618740c493070b8a471c0828bc714e642ea085c10b027a001c48f80150a5a0794274800b02922fd406b8e952a9e05c46fd41498016223c00a84f3028230ac0a494d91b1e4a749494149802a002c4478dc4827b076c0f2813d0216001c296814902ae051600a814482af005448f852d0102370c2358dfa82932dfc00a852d0292002c60f8dfa829315fc29692cb03be4e748528129105e41b467a4143921e353a09ec1db000e042c0f2813d028614b4718888f183e157c94c4143800e042c0f2813d02850516005888f1b85050e296800b0e7251ea09ec0db0a5a04f418a8b1f14e245040d4413d827a0054721413d80821a22085c91f0216001c0af852d041e01a2085c0fb000e247c0af81e5002a3a5429680150afa4b1c2748e2281f7001c296806902bd01ce020852d09e6167c5c7848900e623a447382b7055e096c4648ec10ffe42949b2810b01f6101a003c21f000e03b208fc13d11c1001e08f8007016248440f2413d91ea212209ac033270d049e09d8fff0247178c2b891f1296e) (ReplayFast.packedGroup 6 0x5ae0008e4682cb00047474161800238a20afc0011b91055e0008e528297000472f4149800234d20a2c0011d2d050e0008c40827f0004657413180023a0a095c0011cf904860008e80823f000470b411d800236da089c001183904460008dc682170004670410780022e72081c0011b3904060008b9881fb000474240fb8002330207ac0011d3103ce0008e0c81db000471340e5800237ba06fc0011b2103760008e0081b700046ee40d980022ee2065c0011bfd03160008c86818300046fb40bf80023a4205dc0011b7d02d60008cb68167000472040b1800234b2056c0011d1902ae0008e5a814b000461940a3800232f2050c001192902660008ca2812b000471940778002327a039c0011c11017e0008e44809300046d2403f8002343200dc00117d9005e0008d26802b000468b400b80022d92004c0011af9001e6bf8001800e164c058824b002a35e4003800b002a005c004870f000200bc16b8c3d1d2a40d403b814e8003002c004800706b600040448015145a14fc0394009800215fc00481ef002a3a4c2bf8009000e002c0008015002e189400d802f05ae30f43cc8953029e370c01f8fc5032e46b441081df1d822544056401b8afe006c0048001001600547218a2d233602d441488211fa23b0417680bb1d29006e004800700160d6c000808901ae0c0c0fd8325033a13040b981e913fa28ec15585250fe201fc57380f30946044a000c0070b2602c412580151af20004004815f0036001c0058015002e0124386870f0a7e30f474a903502ee138426a951707f1012600d83191db2001c16b857f0162002c00a8017040a30f40f28dc316323b446fd88e911ce18c40dc88c91d8242d4196868d014e077c04a401b800e0b5c2c980b10496002c1ad8015002e006c386870f0a7e30f474a858d206a400c9b087df0ed602ca00dc049003615fc0038015128a079458c8ed11bf602ac47340498036035c003857f016200540f28dc30ce2068476885cd066a04a45a1401b8106002c00a80170aea006c386870f187a27bc74a401ba07a002c06b84c1000e164c058824b06b6005400b8c3d065a370c0cc801b1bf6041c0dd804906a629443f88ac48037035c1c9800a8003001c2c980b1049600546bc801b001200540af8dc30002001c0a8853f0016005461e857f002e40f40f2867100ae37ec0f18a1d0c3a0624060899b0452424474a4057839600ac96580c90c622e7c101915f1ad50006003800b002a054429f8c3d002e00040bb86150bda015c386870f0d063a54710858d206a03d46554057800e005402b81e50a7e15fc58c8ed11bf6239c0d980a5089d015e06280068037006c00385930162092c0ed401b8162002400385930496002c1ad8015002e057c61e801b03ca19c4051819b1bf618c402b81b9065a2b0c1a9858d189202fa02bc0b100160d6c00a801b03ca066c2e680a31bf618c43388e4301a6000406b814b074e015c74a900328ea0c746078b0080af002c224899a80374ab406b81990016005472183a70982052c61e801700360cb402b8dfb020e012474a87b30e1e117482b837280af15fc00581e324f21664050401b800e00542ba8e430a7e020c069801b03764b6c2f282148037002c00a80d71c86052c02b400b843e001c2c980b10496017c4598d79013215fc00385930162092c02f80690a4a22cc005808900360b3c00b8001187a370c0a889450bba00fc02a83bb019615dc0f2819f03de46b438681e3065237ec23f8c748197084431f91b512ee37ec0f191ac8133017c00385930162092c034852500360b3c0658b0d0162001c2c9824b00be22cc06b8c3d00d2149400d82cf005e005c43581ed1d29017e00d800b000e164c058824b00ba017c6689111062a252c6c18d790ce2149c3cc8495026206e40a1405f800e006c00a805f0f32370a02fc0070036002c00a805f1d2614fc05880a302be444405b81b91bf5017e00d894b02bd006e00a8e5d0036002c02f80070b2602c412580690a4a00546bc857f05ba02646e181511e72177401f91b503ca067c8d681df03c608b46fd4099800e164c058824b00d20b7429280cb161a017e05880070b26092c00a8d790afe02c406b819d0116208476080070b26092c0348525002a084400b8e4306220b7404c8dc31e7200fc02a92951bf618fc0f281ef0e1a017c63a40cb85d2079204cc0070b2602c41258069002a390c06b819d0116209442282f30195006e10f800b000e164c058824b01320364668801b01b616843388d4f08be35e206cc099002a03640af81411b85036600a80990162001c0af802b01f2168474980a31bf5026604c8007002a29ac6e14099813202c406980d70ce2001c447852508ce0054a1b8e428133026400a80d88133035c00385930162092c279800101320cec6688d83005648fc6a78075007e2d4204cc15f01ae0794003802b010615d491f809905fa015e00a857f033237ec0f1800300ae1b5424f8e9481b733440a08d448037334400d8d8281b307940af903d1b85032e1d380eb01ca14040028ad48017002c0038593018f008470740b1800202c205fc0070a7e00040bb871903ce400a05dc333152e086c1b94073863e4dca024c5750091002e039800a80d701ac1c640b7a2220c540b240b381ea0452055c1b3014b3b0407d4077894e129417340739bb2)))) (q (q (ReplayFast.packedGroup 6 0x22c41488bb206a400c25b87b3008a0004112404588ba1c5c11a4039976e1e6401c8329013e1f7c81a900309fa3e8402d87c0805b00740098089013e003431b85e7005a187c0f28325269e290451f9035148e090c0db819d02c500b62c686251ffe179c194809f00722edc01688c5206a129c1219055237900b60e781751eaa1f2a011c02500d100760988013001a027c0348a6b0049004e0098017813e3fb406640138026005c0988021044a00940b28e2b1062235c38c8d3c802f0034009858d029a247c07181bf026a3c5c7f09309047e155480081f92ad20e0407b4013802e01140098130802f341c009800d023e005c81e8121003a039401681fb004639fa016c141001900762c68bf102264b2c1018081019206cc5f8811300dd004e00e80131a0e00b402e800d00ae08940b58161056a00940b2858326e2077c0f192cb01b9015e006822b0b1a027c02b87df206a1c641f0895500fb158c08a4057845601f2016cd07001a40f42c684f300ae027406e814502ca05b40f48b6b02c2160c025853f041e1b5481a81770e3232ac016409d813e027406180a0813b40f404f809d04aa08b405a80c50462008c10081e4818740f404ec1510a7e0b5c2ee848d0776400c81a87cd07c218bc4aa4057801a18c406481b302fa2224019903d02da07a40a8853f232e015c575900280fb01f481a409ba2163e8c4aa402d82a200b4710933102a61a0a00ec00d00264ef404e809b02c2037481e93bd028a062430e81e3034607a4020805d123e0ca42c684f30dce1c7401281650212160c01189931f2a007409e9371041e20c4061816b0f3a235c348811b12f904f618a8bb705a21d4c866877681370034965820303be03240d993bd0066247c2c68139014a026a09cc0410a522eb492b409d801a4ef4535816c813701bc040c09b0aaa00ba037c71d00660c5c5e6809d2ad20702009cd0701c500360068dbb00de39fc69484350262004c41092fd22863a1a037c00d0262162421a91d480ab36d46af400d9a0e00340af805d013e0594012805501c601a45e4822480ab05942c1805d004a2dac02a822500de058409e815a80df07a49159217028a04e406e405580ba00945b5871d00aa058409e8081028a01bc06e405582ca04bc02a415b818e05120a7c58d0a52091a086c58d118a1f7c38c903503f20432066c9670aa61554120406b9d82207c03540c7a282351c463406f953a0b6427181e480d7495c76691a5165e4ce202ac58d0a524ea41238814801b0034659800d02da320465c806b18d601bc66181a500a901ae035816c80df15b457c8b0880ab1c6ca3c855300aa27ca035c56f12cd019e05e818303c60072009c8d3002634f202ac5892656004e2928012805f1f7c390858d159e5432006c00d005e04c4022c71b0b12027ca3c90350fbe095a017c00d008a04c2006ca7f0019004e2c485a50aa61554033400d82be00bc0068013011215dc04f80690a4a051438e82dd1bb2058410d919f0d1a0f3c36686ff0199003601780550019004e11e8224801b008400680c7179204b2006c53f0042027c7e2819710423b040068133014a163417687190fbe535c8019035204a545c3df855d0f8a188432a865104863d74104920f2705003629f8ecd24ae0c9c48f81df0b1a18948b3947112a238840a7807f002600347da920e80ab00bc38e809f00d2149416e9571123e483476f815b028e55a41c582331e2100be02a802e80cf012c2c18ec111a6495c0338ecc80ab1c6c67c40458e46162429d8ec90aaa257416e920d02b6051ca8b93d6805f00bc010804502be0514112816502c201540b58225033617341568e2b0a9620bc81c834480ab0594715882f1192450485a85250d1a4fba029c0bd03064e32022c0e3004208940b28161008a05ac12786d5055901162c1822503d23b640f2824f02721b5411b80dc805f00bc071802b123e1c7416e853f16a201145f7805500a62cea017c91f005e252418a854f0aaa0b3c38e8953092a4cec035402f80160b3c017891f00dd08ce359823284af155408a42519e160b0c17e869303c9093e0418575093d09062c687190fbe25541208850849b008404c410f821e2082123d32b0ac62aea0e0c55501ed00460e083bd137a00442e28129150d01f601980c900fa06cc48641b78c5606dc0648b9f13fa415457093370649090e1f088c484832b3c7bf423d9792059211cc573079e1b541568b4100bd08de180800280d70c4c03541098dc6042204dc58d013508d61908a46846308ac03b422fa27e04aa116d03d014508a60c4819f02e5089e6cb8144843f065c0fb421d8172295a10dc165042f46bc06e421583720792109c5a103c9029e75e80a6841f49ec4179294841b01a4292947681ef0dac07b41378c5a04da102cff320e1061e0b6815f115e0372001c1870005023e15a80728003000404741d180020742014c00100510806000908683ff000448e41fb80022fe20fbc00106a107d6000850683e700042e141f1800253ca0f7c0011d3507b60008b3883d700045dd41e9800231320f3c001188907960008e7683b700045b041d980022d7a0ebc0011a7107260008b62836b000461841b180022e6a0d4c001189d068e0008c46832b00045f4417b800231a20bcc0011a0105ce0008cf282e30004628416f80022f420b6c001197d) (q (ReplayFast.packedGroup 6 0x20bc46485050d1a20c47d2804100ca04a428185c5037e00448b681e505fa00e2033c049032a45cc36b927b01b5016e02d80bf0b0614a4063405ba1aa20bc4648025228100f698c8001007a3fb402d85391a3600a400080670a5234c2033d0d51062235c7d2882f11920104000850300ca1714094860d0bf249fc698405b8016000469f403d800229fc635402980b6302402d802900c215cca45906b0079018600080e2807b0ec401e405b800234a498c8130804706b498a82c48003018402d80010046027c033822502be05b4037924b026101be4c2816480c3059c03040679a46016e0338061277a016a033c0010046027c033806f1986372c5188e87130a3a4a037c14500cf01bc000806680df018403b8fed00de2acc0b0406f80c245cc03780dc80ef008c7f6815e800301dc0a8920d000101de04094c30001008619e80a90b0100060108013000201dc70780830c7e398c96088211d8248dc72e4083802600847078de3235e3972010c1670003008427f80011cca2f2474a40818046057a03bc021004636b40b384ff0002008c6e6402194fe008c0108081023a055c03b811e8103008c03ec2a702bd01de1178185033e039431f812080df455497b400f8b0e18947ff852f001d008e9de802280d31dfc3c085230369015e005907103dd008e01181611f8a2084760800b03de0cf476681648047015c030915700464ef4299806100ae08140b58db10289008e011806880b7059c1124023813e015c02e93bd004601842c28225004a0ccc02d4069a77a04c2030d3bd001607ba007d4a10e4a15b42c385e31b3647cc00784a10245016e8308fb7105e150446490530115015e030805b00ae376409f8069014615c42f181ed123e1062034c06100d2015c6ec806f27fe01da037c06100b6015c6ec8f29027d01a6030805b0016015c0d480fb14a603f2030ca7f00b63024659405b80c2016c033cfed02d9016e02d8061194d016e0b3805a80c33764009405b80b601846ec8a7f0499018602d84ff0002027c07d820d1951016e1ad84ff0002015c53f8cc680af00840b6404583de01340b2403d82da03740af816502d6011c128403983de03741ee8164805f20ac2c0402d834a064c06f40178b1e1722006c84311164904073400b800228240058001001a1d340af400d8002002c014816d001a038c00b80e101ba02f40b284f5008200b489e816a805b0004299800d01c62dac0b281e9007a36c4113806116424bf43f2810e801b0004005802902da010400b80dd1e1e0514006825102d50036000800b02ca00a40b694b5001900a60108b6b14a5005e813800a801b089428a948b02d5002e00b816102ca00b40b28161001a00bc0cf913f001a00bc0cf85830c6200a4005809d013100be5b5814500520034000806f012100a600680011ba200a4017812d015a03040f1827f054e02ea017c161005200b610b800c805300040188029014a04cc1cd8601090635b2014c161005200340cf804b0b0618c40404029805a0002006c001141200040148001001a00bc052813316d100be058800d805e003400080e3006e14cc01c402f810e027c005802f0002038c01b857306ae3c2c02d83cf02761b8418e8069224e033c34d402f800200bc09980ff016100be01780010a6a00c400680e30073000440e804b0b06011401c81b109720362022c1eb0972041a01cc0010106300a017c0e3000215cc0f48b6b00ad003600b8001001a00a60b78b8916d205e2006c0290072003400080670002027c31280451ff200bc0e983ed07d606ba01cc00d000201f40a481430ae627d401c407d8002178c022951103b600ba033c14903ce050c5b4400d8016163400085351ba202b40a481e70286052c041857321e2207411c85d90bd204440658cbb022e019a005c00b000200340b0400b80fa002c000800d043501f6000800d02ca002c000800d013601f40cf86310b0605b404ec7511f09026e000800d0a6207a41a140818ea246b203ec00b00020034298807d01020514048c1e5033a18c42c680010ae2178c8f98ee11ffe033c23f876b06124dec0488525104220949958fa5016a357c05d4081800200342988dd103ce0d0a03ec001001a0514037c631037a3fe2016cdd10289002e000800d001605e4006853102de2da2006c56b0a5e3b22005c001005a18dc00580e30ae600348358882801b000431b88f7156e061a005c00b001a01a63c3839a801b00042988b688017002c04380010a6200341e7813b0dc2449c06780ee801b00042988555001600341cd40578a6a00c404383cf0a2204ec90f402d800214c4014802d00720514022d03d01c500e6000802f0292032c05188af022100be2c680010ae218942f191f31ffe00bc041824f180a04ec370876b29ae1d4a017c6251ff215c42f191f303a61f0c091402d8a6a37440a4881d11e500a60008531005205240f38b68805318c4043858d000215c4093401d83be04e2000c7190001004e53f8020801b180401740019a0e04c40098089001a0074000802109fa00b48b990810052022c4108165029e05b2016c1c3090e179c1cc8c3f0219000600e8013011200340168577000200e4192934f131a04ec3ef90030416292c5238f1f147209dc51f40398b1a027c3ef903520063efc232828100fa026a000c08901a6095401c81e503e2) (ReplayFast.packedGroup 6 0x41d40108193007e1714000808b104220944698fa51196007c12a814d002200f40198003005a14e401a860d008e17e4017401f802200f4019802d20ea008400f9163006900fe019907529720082014c03d005a000c0088033005217340c780bd007e0084a0d852522822a7481588cd01ae077c79381c52036039a01fc02d0022000c01e800d806600a4000800d006900f6604802c80633fb401640038006348c01640038022000a016c011000d000653f80008023247c01e81fd22ce163c0088605277d00460088125006200b2008c13703fa459c2c780850a66185401f80ef0c5e0044894403f82b214cc09b81fd22ce163c2a982a328861f7495e8ad920ca0a6415286ce807b07f48b3858f277e07f421787e322ce4af402c92b4806307f48b3858f27ea4efc01e8c49096600c4217403d83fa459c71d858f217d00c630385a6805f14a4a7185211dc6140c2828293109500b60278130803b07fc070802d0221003629486808013023c0794005801a07940b68007001201440428005007a092c0e581b9026214d42ec948b295e2a0444882cb04a6051c0688070800b00c40b6800700a2002400282070c620a1c017801d175e163c0288adb0cd63e0c6fc402f8c0a15e2002c0e3006205b4003824b0262374400280090bd6057c0f7816501ba010430e802e806305b40048007049604c402481f501c614d4018808500a2522c8a88bbd112213c403c803f01e201c2024c04902da001c125807d026101260b68007049604c40048dd10b8a01044128827108a3bdc024814501ba46e495d821904fd012683f800680834bf40a2403f87ee4862006c16d000e0024006824b0bc604c2006c0150019006ea458130801b10e4003800d003601445d78041032204c200dc007175e0254260805f0092066c049801b0872084402581dd007e281404b8007175e02bc82a82fd15ca1ccc03f81310a4a42e2025c00708720844549803c80730214166400d82da00e412a8439042205b40038009175e00340a1814b000a079c185824b026217ac29a8b9703a20444278819903ba0c94558400d82da003400ac007001217ac00e400d82da10e4108804b002a0032025c007175e09540209495026101061258006807b001c5de801c801b00242e2800700a2042c50d8627074e05cc0ef800c802b05b40038baf002a00f412a84390082077418d89fc808300242e2800700a24ec4a2281310a4a3e2201ec19d0342052201cc0071ba2007200ac30706160052000c00118e500d60008d78806700046b9402b8002359a014c0011a8900960008d4e80430004668401f8002358a004c009000e00761258130802706940fb4009945e00c48788fbd0a6a14442a785550a6a001c5d783bf0012038c0b58007175e02344148225001f20245d081ee8017087c0cd810a801316e4018805118ba01ec361933a800f0004003400581ea001400493bd02950026000800b175e530c004400ba77a028a002c0011b060514661853d1722315462c85af1c9200ac1c18d3a8007360c000d3bd0002038c0058003000a05140f7800f105e222c5d0847104920892007c00f00ae05b2007c005028a3744098802b001607bc36d800302ca012c00781e501f20ab4112400f800a051481e815f000613cc122800b03de11c41828075111a055406e880103be06ec10e4003801e004c00e81610002038c00281451db2079400581ef0b0a00d419e80031dba151c0af80dd0846078c05380528007004c005800f03de1b6c00e81610002038c00281451db207942c2803505fa000c91f80dc803b004c007800101c600140a280352011004e98c80050002348c69d400f800234440b58587000a3924611903d0c4a003c6508da91c7e004c7058e430a520152009c56f272217040e38b711a9a1824a0c40118c5e1ea41384005a77a0012006c01f031900160308011001607bc0b0833d0db6059400e801301ba18c4010816d001a48dc098882f103a302c0af85c5033604bc00240138016004c0f74021803a059400581ef0db60cf4008816100c218c491b882f111600840b58025044a522c098802902be56f453c81ab03c900a616b88c91116210c0cd85cd216a00143468129034e3fa41d0908301d20bf492040258b4202da010c25508e2431c10981f2803b007429f816c803b059402584f5001607bc36d85850022058403085330262003410780dc801b48a40af8033259603240d9801c800b222c42180eb01ce003405c800505f6107c220821502f9004e30e81e3004100460058001007a00440eb8029004a05cc8b9810b0162012c01c8013002a05ec7778529044500e6008803d000200a4012817322e6042c05881d9039208446ec817b0a524504463806b11a10096000803d002200a4058804b001600040eb858509e60cf436d927b21d100460088025007a0892012c025071e00f406e4025804a00f42778b7b02bd0096014891f007a173401c81e5153a149416380248073063c05e81c509c608ec11f81df025205a2008c35b002600f4014800b02da13cc02d81ef0b0a435441780110a5202ec8b981e10181004602081ef0b0a435441888d700d220bc464888b066613cc5538a130a0a140c155868d0b96171c033801122e606b41628101158e45f436b841f05fa0bda008d0d5105e004405d847901bd004650982ab21aa))) (q (q (ReplayFast.packedGroup 4 0x844f6800d140900ce02e815c8053348c015402385fe21da009c63700250076108821e8033002400e40158012057a008c0090205003e0028160801b00f4019400980120034015812a801b0024000812d000a008c00680b107ea115c34681cd01650026005925b01c6002c008816b000200240028047004a0ad48cd88251f4a018c094882910f63f44186803b20d617ac1fa854f0d1a09bc1d08105003200a4193836f096e40d4007400b805604c2004c02b026200340bc801500160044039800901a90046015845702610036015925b0261001e00680108007000c0034009801a002201cc039000d01060c58006807f131c003403d895a001a01ac06d000d00ce0069054806341fc003402f8232001a016d25d000d00ae003800d009d00a67828006804b00341124023801a02aa010c58f000d0036000800c802f282c00b89ec801b003483c8729001b008438e80070046003400340238046247c1ac4023800e0294026851b02e100860228006803f281c02189fa802f08845024011802e001e9de8006801b0d244ab855512cd002e9de816c800718dc0008181045249c400540018062004401580110002007c0109173007a00b40068002803f00b42b78022800300440128011005a00f4019801f000214a401a401f802200f4001802d0052) (ReplayFast.packedGroup 3 0xfe42998417003d007600e8015825e005200ec0270012007400080890033001c0ea800d802e28140168001001200344f684e10065005e010801b004e00ac9de8005004a13040048211096e00b4003801903aa005c0198029082a27ec50091bf142100ae00093bd02c100a6017841b0065009e01580291812178c2b8817f0a66009c0008b89024500a601480310ada04c2018c847026100ae014801b1a4604c42f185710012084401c91f3187e1f240e980078062001a00dc01b2632008e000816080374c640158025000a04c401b857316d607a400d816b056a14cc8f885130d1a008c01f81ee803700ac00d400d8002)) (q (ReplayFast.packedGroup 1 0x2e01180150009001e000800f004e005c044800100420024016800b003a03b40088b8902de004c97e80071042075475f8a05001a010401e8129006a) (ReplayFast.packedGroup 0 0x4ef401380090002001c01180050016006c0a480030031)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44202 : (runProg 6 (evenMask 217) (s44202,get4 s44202 0) p44202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h38 h47 h52 h54 h72 h85 h99 h108 h111 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s44202 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z761,(R (R Z4755 u8 8) u72 72),Z761,Z761⟩,⟨(R u27 Z1397 27),(R (R Z6484 u54 54) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u111 (R u108 Z2203 108) 111),(R (R Z7374 u54 54) u118 118),(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩⟩,⟨⟨(R Z193 u72 72),Z3510,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z927,(R (R Z4857 u8 8) u72 72),Z927,Z927⟩,⟨Z1545,(R (R Z6761 u54 54) u118 118),Z1545,Z1545⟩,⟨Z2511,Z7742,Z2511,Z2511⟩⟩,⟨⟨Z507,Z3721,Z507,Z507⟩,⟨(R u21 Z1097 21),(R Z5474 u112 112),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1726,Z6938,Z1726,Z1726⟩,Z2850⟩,⟨⟨Z671,(R (R Z3975 u8 8) u72 72),Z671,Z671⟩,⟨Z1242,(R (R Z6159 u54 54) u118 118),Z1242,Z1242⟩,⟨(R u37 Z1970 37),Z7150,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z796,(R (R (R Z4781 u8 8) u72 72) u124 124),Z796,Z796⟩,⟨(R u21 Z1449 21),(R (R Z6557 u54 54) u118 118),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z2296 37),(R Z7455 u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3566,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z977 91),Z4939,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1572 27),(R (R Z6803 u54 54) u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u116 Z2583 116)⟩,⟨⟨(R u91 Z554 91),Z3775,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5962,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1789,Z6986,Z1789,Z1789⟩,(R u128 Z2894 128)⟩,⟨⟨Z687,(R (R Z4016 u8 8) u72 72),Z687,Z687⟩,⟨Z1307,(R (R Z6221 u54 54) u118 118),Z1307,Z1307⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7199 u54 54) u118 118),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z830,(R (R (R Z4806 u8 8) u72 72) u112 112),Z830,Z830⟩,⟨Z1505,Z6606,Z1505,Z1505⟩,⟨Z2341,(R Z7531 u99 99),Z2341,Z2341⟩⟩,⟨⟨(R u1 Z417 1),Z3616,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1016,Z5101,Z1016,Z1016⟩,⟨Z1620,Z6861,Z1620,Z1620⟩,(R u116 Z2685 116)⟩,⟨⟨(R u108 Z595 108),Z3829,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1180,(R (R Z6018 u54 54) u118 118),Z1180,Z1180⟩,⟨(R u37 Z1878 37),Z7043,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z709,Z4140,Z709,Z709⟩,⟨Z1352,(R (R Z6284 u54 54) u118 118),Z1352,Z1352⟩,⟨(R u121 Z2106 121),(R Z7259 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨Z161,Z3447,Z161,Z161⟩,⟨Z896,(R (R Z4834 u8 8) u72 72),Z896,Z896⟩,⟨Z1528,(R (R Z6704 u54 54) u118 118),Z1528,Z1528⟩,⟨(R Z2381 u112 112),(R (R Z7664 u54 54) u118 118),(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨Z472,Z3666,Z472,Z472⟩,⟨Z1036,(R Z5180 u124 124),Z1036,Z1036⟩,⟨(R u128 Z1645 128),Z6909,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u101 Z2738 101)⟩,⟨⟨Z619,Z3862,Z619,Z619⟩,⟨Z1206,Z6070,Z1206,Z1206⟩,⟨(R u101 Z1899 101),Z7089,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z725,Z4448,Z725,Z725⟩,⟨(R u91 Z1379 91),Z6344,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2152,Z7333,Z2152,Z2152⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3326,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u111 Z766 111),(R (R Z4759 u8 8) u72 72),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u27 Z1401 27),(R Z6500 u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2264 108),Z7403,(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩,⟨⟨Z247,Z3517,Z247,Z247⟩,⟨Z932,(R (R Z4864 u8 8) u72 72),Z932,Z932⟩,⟨Z1550,(R (R Z6776 u54 54) u118 118),Z1550,Z1550⟩,⟨(R u121 Z2532 121),Z7757,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z511,Z3739,Z511,Z511⟩,⟨(R u21 Z1103 21),(R Z5493 u112 112),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1752,Z6949,Z1752,Z1752⟩,Z2857⟩,⟨⟨Z675,(R (R Z3984 u8 8) u72 72),Z675,Z675⟩,⟨(R Z1251 u72 72),Z6177,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z1987 101),Z7173,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z801 u8 8),(R (R Z4786 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1470,Z6562,Z1470,Z1470⟩,⟨(R u101 Z2310 101),(R (R Z7465 u54 54) u118 118),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3575,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z985,Z5079,Z985,Z985⟩,⟨(R u91 Z1586 91),Z6827,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2606⟩,⟨⟨Z565,Z3782,Z565,Z565⟩,⟨(R u21 Z1149 21),Z5969,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1822,(R (R Z6998 u54 54) u118 118),Z1822,Z1822⟩,(R u116 Z2904 116)⟩,⟨⟨Z691,(R (R Z4028 u8 8) u72 72),Z691,Z691⟩,⟨Z1326,Z6226,Z1326,Z1326⟩,⟨(R Z2060 u72 72),(R (R Z7212 u54 54) u118 118),(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3418,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4811 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1511,(R (R Z6618 u54 54) u118 118),Z1511,Z1511⟩,⟨(R Z2351 u38 38),(R (R Z7554 u54 54) u118 118),(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3633,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u116 Z1022 116),Z5115,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1629 u64 64),Z6886,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨Z602,Z3835,Z602,Z602⟩,⟨Z1184,Z6034,Z1184,Z1184⟩,⟨(R u37 Z1883 37),Z7056,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2936 121)⟩,⟨⟨Z713,Z4172,Z713,Z713⟩,⟨Z1356,Z6312,Z1356,Z1356⟩,⟨Z2126,(R (R Z7269 u54 54) u118 118),Z2126,Z2126⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3470,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R Z906 u2 2),(R (R Z4840 u8 8) u72 72),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1532,Z6723,Z1532,Z1532⟩,⟨(R (R u111 Z2431 111) u112 112),Z7691,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩⟩,⟨⟨(R Z484 u2 2),Z3690,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u21 Z1047 21),(R Z5190 u124 124),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1649,Z6917,Z1649,Z1649⟩,Z2807⟩,⟨⟨Z637,Z3868,Z637,Z637⟩,⟨Z1214,Z6078,Z1214,Z1214⟩,⟨(R u101 Z1904 101),Z7118,(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2972⟩,⟨⟨Z732,Z4688,Z732,Z732⟩,⟨(R u91 Z1383 91),Z6369,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2157 108),(R Z7344 u99 99),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,(R (R (R Z4765 u8 8) u72 72) u124 124),Z777,Z777⟩,⟨(R u91 Z1421 91),(R (R Z6521 u54 54) u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u108 Z2273 108) u124 124),(R Z7435 u99 99),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3524,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u27 Z941 27),(R (R Z4879 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1558 27),Z6783,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2561,(R Z7774 u99 99),Z2561,Z2561⟩⟩,⟨⟨(R u27 Z524 27),Z3747,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1112,(R Z5796 u112 112),Z1112,Z1112⟩,⟨Z1760,(R (R Z6956 u54 54) u118 118),Z1760,Z1760⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨Z679,(R (R Z3996 u8 8) u72 72),Z679,Z679⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6190,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2000 101),Z7180,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z809,(R (R (R Z4792 u8 8) u72 72) u112 112),Z809,Z809⟩,⟨(R Z1495 u85 85),(R Z6571 u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u111 (R u101 Z2317 101) 111),(R (R Z7486 u54 54) u118 118),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩⟩,⟨⟨(R Z348 u72 72),Z3596,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z995,Z5089,Z995,Z995⟩,⟨(R u91 Z1596 91),Z6842,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2621 116)⟩,⟨⟨Z579,Z3787,Z579,Z579⟩,⟨Z1154,Z5992,Z1154,Z1154⟩,⟨(R u116 Z1856 116),(R (R (R Z7006 u54 54) u99 99) u118 118),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2918 57)⟩,⟨⟨Z701,(R (R Z4044 u8 8) u72 72),Z701,Z701⟩,⟨Z1330,(R Z6257 u99 99),Z1330,Z1330⟩,⟨(R u57 Z2067 57),(R Z7239 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u65 Z872 65),(R (R Z4815 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1518,Z6624,Z1518,Z1518⟩,⟨Z2372,(R (R Z7640 u54 54) u118 118),Z2372,Z2372⟩⟩,⟨⟨Z455,Z3641,Z455,Z455⟩,⟨(R u116 Z1028 116),(R Z5135 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1634,(R (R Z6898 u54 54) u118 118),Z1634,Z1634⟩,(R (R u116 Z2698 116) u124 124)⟩,⟨⟨(R u108 Z606 108),Z3841,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1196 u85 85),Z6048,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1890 101),Z7066,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z717,Z4256,Z717,Z717⟩,⟨(R u27 Z1364 27),Z6320,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2137,(R Z7298 u99 99),Z2137,Z2137⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨Z181,Z3475,Z181,Z181⟩,⟨Z910,(R (R Z4847 u8 8) u72 72),Z910,Z910⟩,⟨Z1537,Z6738,Z1537,Z1537⟩,⟨Z2450,(R Z7699 u99 99),Z2450,Z2450⟩⟩,⟨⟨Z492,Z3696,Z492,Z492⟩,⟨(R u21 Z1060 21),(R Z5282 u124 124),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1653,(R Z6923 u99 99),Z1653,Z1653⟩,Z2815⟩,⟨⟨(R Z643 u5 5),Z3876,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1224 u8 8),(R (R Z6090 u54 54) u118 118),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1936 101),Z7131,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z752,(R (R Z4736 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1388 91),(R (R Z6389 u54 54) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2161,Z7356,Z2161,Z2161⟩,(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z784,(R (R Z4769 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1426 91),(R Z6534 u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2281 37),Z7447,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨(R Z296 u72 72),Z3547,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z967 91),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1565 27),Z6791,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2571 116),Z7806,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3762,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1138,(R (R Z5942 u54 54) u118 118),Z1138,Z1138⟩,⟨Z1773,Z6976,Z1773,Z1773⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨Z683,(R (R Z4004 u8 8) u72 72),Z683,Z683⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6201,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2028,Z7191,Z2028,Z2028⟩,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3401,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z826 u112 112),(R (R Z4801 u8 8) u72 72),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1500,(R (R (R Z6590 u54 54) u99 99) u118 118),Z1500,Z1500⟩,⟨Z2330,Z7516,Z2330,Z2330⟩⟩,⟨⟨Z406,Z3602,Z406,Z406⟩,⟨Z1006,(R Z5095 u112 112),Z1006,Z1006⟩,⟨Z1608,(R (R (R Z6853 u54 54) u99 99) u118 118),Z1608,Z1608⟩,(R u116 Z2676 116)⟩,⟨⟨(R Z589 u44 44),Z3820,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1162 21),Z6000,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7014,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2928 57)⟩,⟨⟨Z705,Z4128,Z705,Z705⟩,⟨Z1347,Z6262,Z1347,Z1347⟩,⟨(R u57 Z2080 57),Z7251,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3441,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z885,(R (R Z4826 u8 8) u72 72),Z885,Z885⟩,⟨Z1524,(R (R Z6664 u54 54) u118 118),Z1524,Z1524⟩,⟨(R Z2377 u112 112),Z7650,(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨Z463,Z3651,Z463,Z463⟩,⟨Z1032,Z5163,Z1032,Z1032⟩,⟨(R u128 Z1641 128),Z6903,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u37 Z2714 37)⟩,⟨⟨(R u108 Z610 108),Z3858,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1200 u85 85),Z6062,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1894 101),Z7076,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z721,Z4324,Z721,Z721⟩,⟨(R u27 Z1374 27),(R (R Z6339 u54 54) u118 118),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2145 108),Z7305,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3493,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z920,(R (R Z4853 u8 8) u72 72),Z920,Z920⟩,⟨Z1541,Z6752,Z1541,Z1541⟩,⟨(R u57 Z2490 57),(R (R Z7720 u54 54) u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z500,Z3713,Z500,Z500⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5388,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6930,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2829⟩,⟨⟨Z666,Z3882,Z666,Z666⟩,⟨Z1229,Z6112,Z1229,Z1229⟩,⟨Z1958,(R (R (R Z7142 u54 54) u99 99) u118 118),Z1958,Z1958⟩,Z2999⟩,⟨⟨(R u111 Z757 111),(R (R Z4741 u8 8) u72 72),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u91 Z1393 91),(R Z6457 u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2170,(R Z7364 u99 99),Z2170,Z2170⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3322,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u111 Z763 111),(R (R Z4756 u8 8) u72 72),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u27 Z1398 27),Z6494,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2251 108),(R (R Z7385 u54 54) u118 118),(R u108 Z2251 108),(R u108 Z2251 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3512,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z929,(R (R Z4858 u8 8) u72 72),Z929,Z929⟩,⟨Z1546,Z6765,Z1546,Z1546⟩,⟨(R u121 Z2516 121),(R (R Z7745 u54 54) u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z508,Z3722,Z508,Z508⟩,⟨(R u21 Z1098 21),Z5479,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1734 u2 2) u38 38),Z6940,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,Z2853⟩,⟨⟨Z672,(R (R Z3976 u8 8) u72 72),Z672,Z672⟩,⟨(R Z1248 u72 72),(R (R Z6160 u54 54) u118 118),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1971 37),(R (R Z7160 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z798 u8 8),(R (R Z4782 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u21 Z1455 21),(R (R Z6558 u54 54) u118 118),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2299 u47 47),(R (R (R Z7458 u54 54) u99 99) u118 118),(R Z2299 u47 47),(R Z2299 u47 47)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3570,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z979 91),Z4953,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1580 91),Z6821,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2587⟩,⟨⟨(R u91 Z557 91),Z3776,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5963,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1791,(R (R Z6989 u54 54) u118 118),Z1791,Z1791⟩,Z2895⟩,⟨⟨Z688,(R (R Z4020 u8 8) u72 72),Z688,Z688⟩,⟨Z1318,(R (R Z6222 u54 54) u118 118),Z1318,Z1318⟩,⟨(R (R Z2037 u8 8) u38 38),Z7200,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3413,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u1 Z833 1),(R (R Z4807 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1507,Z6607,Z1507,Z1507⟩,⟨Z2342,(R (R (R Z7536 u54 54) u99 99) u118 118),Z2342,Z2342⟩⟩,⟨⟨(R u1 Z424 1),Z3619,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1018,(R Z5108 u112 112),Z1018,Z1018⟩,⟨Z1623,(R (R Z6871 u54 54) u118 118),Z1623,Z1623⟩,(R u116 Z2686 116)⟩,⟨⟨Z596,Z3830,Z596,Z596⟩,⟨Z1181,(R (R Z6019 u54 54) u118 118),Z1181,Z1181⟩,⟨(R u37 Z1879 37),(R Z7044 u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z710,Z4154,Z710,Z710⟩,⟨Z1353,Z6294,Z1353,Z1353⟩,⟨Z2112,(R (R (R Z7262 u54 54) u99 99) u118 118),Z2112,Z2112⟩,Z3194⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3449,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z898,(R (R Z4836 u8 8) u72 72),Z898,Z898⟩,⟨Z1529,Z6713,Z1529,Z1529⟩,⟨(R u111 Z2427 111),(R (R Z7675 u54 54) u118 118),(R u111 Z2427 111),(R u111 Z2427 111)⟩⟩,⟨⟨Z475,Z3668,Z475,Z475⟩,⟨(R u21 Z1043 21),Z5181,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1646,Z6911,Z1646,Z1646⟩,(R u101 Z2740 101)⟩,⟨⟨Z621,Z3863,Z621,Z621⟩,⟨Z1208,Z6071,Z1208,Z1208⟩,⟨(R u101 Z1901 101),(R (R Z7092 u54 54) u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z726,(R Z4460 u124 124),Z726,Z726⟩,⟨(R u91 Z1380 91),Z6357,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2154 108),(R (R Z7340 u54 54) u118 118),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3327,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u111 Z768 111),(R (R (R Z4761 u8 8) u72 72) u112 112),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u27 Z1402 27),Z6501,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R Z7408 u54 54) u118 118),(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3519,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z933,(R (R (R Z4869 u8 8) u72 72) u112 112),Z933,Z933⟩,⟨Z1551,Z6777,Z1551,Z1551⟩,⟨Z2537,(R (R Z7766 u54 54) u118 118),Z2537,Z2537⟩⟩,⟨⟨(R u27 Z515 27),Z3742,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1106,(R Z5591 u112 112),Z1106,Z1106⟩,⟨Z1755,(R Z6950 u99 99),Z1755,Z1755⟩,Z2858⟩,⟨⟨Z676,(R (R Z3988 u8 8) u72 72),Z676,Z676⟩,⟨(R Z1252 u72 72),Z6179,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1988 101),Z7176,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z802 u8 8),(R (R Z4787 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1476,Z6564,Z1476,Z1476⟩,⟨(R u101 Z2311 101),Z7466,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z343,Z3578,Z343,Z343⟩,⟨Z989,(R Z5081 u112 112),Z989,Z989⟩,⟨(R u91 Z1590 91),Z6829,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2613⟩,⟨⟨Z567,Z3783,Z567,Z567⟩,⟨(R u21 Z1150 21),Z5974,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z1825,Z6999,Z1825,Z1825⟩,(R u57 Z2915 57)⟩,⟨⟨Z698,(R (R Z4032 u8 8) u72 72),Z698,Z698⟩,⟨Z1327,Z6238,Z1327,Z1327⟩,⟨(R (R Z2061 u72 72) u112 112),Z7232,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3420,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4812 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1512,(R (R Z6619 u54 54) u118 118),Z1512,Z1512⟩,⟨(R Z2353 u38 38),Z7555,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3635,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u116 Z1025 116),Z5117,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1630 u64 64),Z6891,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨Z603,Z3837,Z603,Z603⟩,⟨Z1193,Z6038,Z1193,Z1193⟩,⟨(R u37 Z1885 37),Z7058,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z714,(R Z4178 u124 124),Z714,Z714⟩,⟨Z1357,(R Z6313 u99 99),Z1357,Z1357⟩,⟨Z2134,(R (R Z7280 u54 54) u118 118),Z2134,Z2134⟩,Z3203⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3471,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R Z907 u2 2),(R (R (R Z4842 u8 8) u72 72) u112 112),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1534,(R (R Z6728 u54 54) u118 118),Z1534,Z1534⟩,⟨(R (R u111 Z2432 111) u112 112),(R (R Z7694 u54 54) u118 118),(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩⟩,⟨⟨(R Z485 u2 2),Z3691,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u21 Z1049 21),(R Z5191 u124 124),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u128 Z1650 128),Z6920,(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2810⟩,⟨⟨(R Z639 u5 5),Z3873,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1216,Z6079,Z1216,Z1216⟩,⟨(R u101 Z1932 101),(R Z7119 u99 99),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z747 u47 47),(R Z4724 u124 124),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1384 91),Z6370,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2158 108),Z7347,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z778,(R (R Z4766 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1422 91),(R (R Z6522 u54 54) u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z7438,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩⟩,⟨⟨Z293,Z3525,Z293,Z293⟩,⟨(R u27 Z945 27),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1559 27),(R Z6784 u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2562 u52 52) u54 54),(R (R (R Z7784 u54 54) u99 99) u118 118),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨(R u27 Z528 27),Z3749,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1132,Z5805,Z1132,Z1132⟩,⟨Z1761,Z6972,Z1761,Z1761⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z680,(R (R Z3998 u8 8) u72 72),Z680,Z680⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6194,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2011,Z7182,Z2011,Z2011⟩,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3386,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z815,(R (R Z4795 u8 8) u72 72),Z815,Z815⟩,⟨Z1496,(R Z6572 u99 99),Z1496,Z1496⟩,⟨(R u101 Z2320 101),Z7504,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R Z349 u72 72),Z3598,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1000,Z5090,Z1000,Z1000⟩,⟨(R u91 Z1597 91),(R (R Z6845 u54 54) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2627 116)⟩,⟨⟨Z582,Z3789,Z582,Z582⟩,⟨Z1158,(R Z5993 u99 99),Z1158,Z1158⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7007 u99 99),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z2923 57)⟩,⟨⟨Z702,(R (R Z4048 u8 8) u72 72),Z702,Z702⟩,⟨Z1331,(R Z6258 u99 99),Z1331,Z1331⟩,⟨(R u57 Z2070 57),Z7242,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3436,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z878 u85 85),(R (R Z4816 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1519,(R (R Z6661 u54 54) u118 118),Z1519,Z1519⟩,⟨Z2374,Z7644,Z2374,Z2374⟩⟩,⟨⟨Z459,Z3642,Z459,Z459⟩,⟨Z1029,Z5138,Z1029,Z1029⟩,⟨Z1635,Z6899,Z1635,Z1635⟩,(R (R u116 Z2699 116) u124 124)⟩,⟨⟨(R u108 Z607 108),Z3845,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1197 u85 85),Z6057,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1891 101),Z7072,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z718,Z4264,Z718,Z718⟩,⟨(R u27 Z1365 27),Z6328,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2140 u44 44),Z7299,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z182,Z3488,Z182,Z182⟩,⟨Z911,(R (R Z4849 u8 8) u72 72),Z911,Z911⟩,⟨Z1538,(R (R Z6745 u54 54) u118 118),Z1538,Z1538⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z7702 u54 54) u99 99) u118 118),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z497,Z3707,Z497,Z497⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5320 u112 112),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6924,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2817⟩,⟨⟨Z645,Z3879,Z645,Z645⟩,⟨(R Z1225 u8 8),(R (R Z6091 u54 54) u118 118),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1938 101),(R (R Z7134 u54 54) u118 118),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z753,(R (R Z4737 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1389 91),(R (R Z6390 u54 54) u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2162,(R (R Z7359 u54 54) u118 118),Z2162,Z2162⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,(R (R Z4770 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1428 91),Z6538,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2284 37),(R (R Z7450 u54 54) u118 118),(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨(R Z297 u72 72),Z3548,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u91 Z970 91),(R (R Z4894 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1566 27),Z6794,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2577,(R (R Z7815 u54 54) u118 118),Z2577,Z2577⟩⟩,⟨⟨(R u91 Z546 91),Z3763,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1142 u85 85),(R (R Z5943 u54 54) u118 118),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1786,(R (R Z6979 u54 54) u118 118),Z1786,Z1786⟩,(R u116 Z2891 116)⟩,⟨⟨Z684,(R (R Z4006 u8 8) u72 72),Z684,Z684⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6202,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2032 u38 38),(R Z7193 u99 99),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3403,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z827 u72 72) u112 112),(R (R Z4802 u8 8) u72 72),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1501,(R (R (R Z6591 u54 54) u99 99) u118 118),Z1501,Z1501⟩,⟨Z2332,(R (R Z7519 u54 54) u118 118),Z2332,Z2332⟩⟩,⟨⟨(R u1 Z408 1),Z3603,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1011 u52 52),Z5098,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1614,(R Z6854 u99 99),Z1614,Z1614⟩,(R u116 Z2677 116)⟩,⟨⟨(R Z591 u44 44),Z3823,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u21 Z1163 21),Z6006,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u108 Z1862 108),(R (R Z7024 u54 54) u118 118),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2929 57)⟩,⟨⟨Z706,Z4132,Z706,Z706⟩,⟨Z1348,Z6264,Z1348,Z1348⟩,⟨(R u121 Z2093 121),(R (R Z7254 u54 54) u118 118),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3443,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z887,(R (R Z4827 u8 8) u72 72),Z887,Z887⟩,⟨Z1525,(R (R Z6701 u54 54) u118 118),Z1525,Z1525⟩,⟨(R Z2378 u112 112),(R Z7652 u99 99),(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨Z466,Z3661,Z466,Z466⟩,⟨(R u116 Z1033 116),(R Z5169 u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u128 Z1642 128),Z6906,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u108 Z611 108),Z3859,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1201,Z6064,Z1201,Z1201⟩,⟨(R u101 Z1895 101),(R (R Z7079 u54 54) u118 118),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z722,Z4348,Z722,Z722⟩,⟨(R u27 Z1376 27),(R (R Z6340 u54 54) u118 118),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2147 108),Z7310,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3495,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z921,(R (R Z4854 u8 8) u72 72),Z921,Z921⟩,⟨Z1542,Z6753,Z1542,Z1542⟩,⟨(R u57 Z2493 57),(R (R Z7730 u54 54) u118 118),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z501,Z3716,Z501,Z501⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5401 u112 112),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6932,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2830⟩,⟨⟨Z668,Z3883,Z668,Z668⟩,⟨Z1232,Z6114,Z1232,Z1232⟩,⟨(R u37 Z1959 37),(R Z7143 u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z758,(R (R Z4752 u8 8) u72 72),Z758,Z758⟩,⟨Z1394,(R (R Z6481 u54 54) u118 118),Z1394,Z1394⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R (R Z7367 u54 54) u99 99) u118 118),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z764,(R (R Z4757 u8 8) u72 72),Z764,Z764⟩,⟨(R u27 Z1399 27),(R Z6497 u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2253 108),Z7386,(R u108 Z2253 108),(R u108 Z2253 108)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3514,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z930,(R (R (R Z4861 u8 8) u72 72) u112 112),Z930,Z930⟩,⟨Z1547,Z6769,Z1547,Z1547⟩,⟨(R u121 Z2523 121),Z7746,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z509,Z3724,Z509,Z509⟩,⟨(R u21 Z1100 21),(R (R Z5491 u112 112) u124 124),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R Z6943 u54 54) u118 118),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,Z2855⟩,⟨⟨Z673,(R (R Z3978 u8 8) u72 72),Z673,Z673⟩,⟨Z1249,Z6162,Z1249,Z1249⟩,⟨(R u37 Z1974 37),Z7161,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z799 u8 8),(R (R Z4784 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u21 Z1456 21),(R (R Z6559 u54 54) u118 118),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u111 (R u101 Z2304 101) 111),(R Z7459 u99 99),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3572,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z980 91),Z5058,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1584 91),Z6823,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2592 u118 118)⟩,⟨⟨(R u91 Z558 91),Z3778,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1147 u118 118),Z5965,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1818,Z6990,Z1818,Z1818⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z689,(R (R (R Z4022 u8 8) u72 72) u112 112),Z689,Z689⟩,⟨Z1321,(R (R Z6223 u54 54) u118 118),Z1321,Z1321⟩,⟨(R Z2058 u112 112),Z7207,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3415,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z4809 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1509,Z6608,Z1509,Z1509⟩,⟨Z2345,Z7540,Z2345,Z2345⟩⟩,⟨⟨Z429,Z3620,Z429,Z429⟩,⟨(R u116 Z1019 116),Z5111,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1627,Z6872,Z1627,Z1627⟩,(R u116 Z2689 116)⟩,⟨⟨(R u108 Z598 108),Z3832,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1182,(R (R Z6020 u54 54) u118 118),Z1182,Z1182⟩,⟨(R u37 Z1880 37),(R (R Z7050 u54 54) u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z711,Z4156,Z711,Z711⟩,⟨Z1354,Z6308,Z1354,Z1354⟩,⟨Z2117,(R Z7263 u99 99),Z2117,Z2117⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3463,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z901,(R (R Z4838 u8 8) u72 72),Z901,Z901⟩,⟨Z1530,Z6721,Z1530,Z1530⟩,⟨(R (R u111 Z2429 111) u112 112),(R (R Z7685 u54 54) u118 118),(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩⟩,⟨⟨(R Z480 u2 2),Z3670,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u21 Z1044 21),(R Z5184 u124 124),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u128 Z1647 128),(R (R Z6914 u54 54) u118 118),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R (R Z2748 u85 85) u118 118)⟩,⟨⟨Z630,Z3864,Z630,Z630⟩,⟨Z1210,Z6072,Z1210,Z1210⟩,⟨(R u101 Z1902 101),Z7108,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z727,Z4508,Z727,Z727⟩,⟨(R u91 Z1381 91),Z6362,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2155 108),Z7341,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u111 Z3251 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3331,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u111 Z770 111),(R (R Z4762 u8 8) u72 72),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u27 Z1403 27),Z6510,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7426,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3521,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z934,(R (R Z4874 u8 8) u72 72),Z934,Z934⟩,⟨Z1552,Z6781,Z1552,Z1552⟩,⟨Z2541,(R Z7770 u99 99),Z2541,Z2541⟩⟩,⟨⟨(R u27 Z518 27),Z3743,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1107,Z5613,Z1107,Z1107⟩,⟨Z1758,Z6951,Z1758,Z1758⟩,Z2859⟩,⟨⟨Z677,(R (R Z3990 u8 8) u72 72),Z677,Z677⟩,⟨(R Z1253 u72 72),Z6185,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u111 (R u101 Z1998 101) 111),Z7177,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z803 u8 8),(R (R Z4788 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1483,(R Z6569 u99 99),Z1483,Z1483⟩,⟨(R u111 (R u101 Z2313 101) 111),(R (R Z7476 u54 54) u118 118),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩⟩,⟨⟨Z345,Z3579,Z345,Z345⟩,⟨Z990,(R Z5085 u124 124),Z990,Z990⟩,⟨(R u91 Z1591 91),(R (R Z6836 u54 54) u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2616 u52 52)⟩,⟨⟨Z570,Z3784,Z570,Z570⟩,⟨(R u21 Z1151 21),Z5986,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1831,(R Z7001 u99 99),Z1831,Z1831⟩,(R u57 Z2916 57)⟩,⟨⟨Z699,(R (R Z4036 u8 8) u72 72),Z699,Z699⟩,⟨Z1328,Z6254,Z1328,Z1328⟩,⟨(R (R Z2062 u72 72) u112 112),(R (R Z7235 u54 54) u118 118),(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u65 Z859 65),(R (R Z4813 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1513,(R (R Z6620 u54 54) u118 118),Z1513,Z1513⟩,⟨(R Z2354 u38 38),(R (R Z7564 u54 54) u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3637,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1026,(R Z5120 u112 112),Z1026,Z1026⟩,⟨(R Z1631 u64 64),(R Z6892 u99 99),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u116 Z2696 116)⟩,⟨⟨(R u108 Z604 108),Z3839,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1194,Z6044,Z1194,Z1194⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7059 u99 99),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2941 121)⟩,⟨⟨Z715,(R Z4180 u124 124),Z715,Z715⟩,⟨Z1358,Z6317,Z1358,Z1358⟩,⟨Z2135,(R (R Z7290 u54 54) u118 118),Z2135,Z2135⟩,(R Z3209 u118 118)⟩⟩,⟨⟨⟨Z175,Z3472,Z175,Z175⟩,⟨(R Z908 u2 2),(R (R Z4845 u8 8) u72 72),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1535,Z6732,Z1535,Z1535⟩,⟨(R (R u111 Z2433 111) u112 112),Z7695,(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩⟩,⟨⟨Z488,Z3692,Z488,Z488⟩,⟨(R u21 Z1051 21),Z5199,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u128 Z1651 128),Z6921,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2811⟩,⟨⟨(R Z640 u5 5),Z3874,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1219,Z6080,Z1219,Z1219⟩,⟨(R u101 Z1933 101),(R (R Z7125 u54 54) u118 118),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z749 u47 47),(R (R Z4733 u8 8) u72 72),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1385 91),Z6372,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2159 108),(R (R Z7350 u54 54) u118 118),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z781,(R (R Z4767 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1423 91),(R (R Z6523 u54 54) u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R Z7441 u54 54) u118 118),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩⟩,⟨⟨(R Z294 u72 72),Z3545,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u27 Z954 27),(R (R (R Z4885 u8 8) u72 72) u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1560 27),Z6785,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2563 u52 52) u54 54),(R (R (R Z7794 u54 54) u99 99) u118 118),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨(R u27 Z531 27),Z3756,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1133,(R Z5841 u112 112),Z1133,Z1133⟩,⟨Z1762,(R Z6973 u99 99),Z1762,Z1762⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z681,(R (R Z4000 u8 8) u72 72),Z681,Z681⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6197 u99 99),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2016,(R (R Z7185 u54 54) u118 118),Z2016,Z2016⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z824 u72 72),(R (R Z4799 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1497 u85 85),(R Z6578 u99 99),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u101 Z2322 101),Z7506,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R Z350 u72 72),Z3599,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1001,Z5091,Z1001,Z1001⟩,⟨(R u91 Z1598 91),Z6846,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2646 u99 99)⟩,⟨⟨(R Z587 u44 44),Z3791,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u21 Z1160 21),(R Z5994 u99 99),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z1859 108),Z7010,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2924 57)⟩,⟨⟨Z703,Z4052,Z703,Z703⟩,⟨Z1344,(R Z6260 u99 99),Z1344,Z1344⟩,⟨(R u57 Z2074 57),(R (R Z7245 u54 54) u118 118),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3168⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3437,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z883,(R (R Z4822 u8 8) u72 72),Z883,Z883⟩,⟨Z1520,(R (R Z6662 u54 54) u118 118),Z1520,Z1520⟩,⟨Z2375,Z7646,Z2375,Z2375⟩⟩,⟨⟨Z460,Z3644,Z460,Z460⟩,⟨(R u116 Z1030 116),Z5159,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u128 Z1636 128),Z6901,(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2700⟩,⟨⟨Z608,Z3848,Z608,Z608⟩,⟨(R Z1198 u85 85),Z6059,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1892 101),(R Z7073 u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2946⟩,⟨⟨Z719,Z4292,Z719,Z719⟩,⟨(R u27 Z1369 27),(R (R Z6337 u54 54) u118 118),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2141 u44 44),Z7301,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨Z187,Z3489,Z187,Z187⟩,⟨Z914,(R (R Z4851 u8 8) u72 72),Z914,Z914⟩,⟨Z1539,Z6749,Z1539,Z1539⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z7703 u99 99),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z498,Z3708,Z498,Z498⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5354,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6926,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2819⟩,⟨⟨Z647,Z3880,Z647,Z647⟩,⟨(R Z1226 u8 8),(R (R Z6092 u54 54) u118 118),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1940 101),Z7135,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u111 Z754 111),(R (R Z4738 u8 8) u72 72),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u91 Z1390 91),(R (R Z6391 u54 54) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2163,Z7360,Z2163,Z2163⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z790,(R (R Z4771 u8 8) u72 72),Z790,Z790⟩,⟨(R Z1446 u124 124),Z6540,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u37 Z2285 37),Z7451,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨Z298,Z3550,Z298,Z298⟩,⟨(R u91 Z971 91),(R (R (R Z4901 u8 8) u72 72) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1570 27),Z6796,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2581 116),(R (R Z7840 u54 54) u118 118),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3764,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5954,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1787,Z6982,Z1787,Z1787⟩,(R u116 Z2892 116)⟩,⟨⟨Z685,(R (R Z4008 u8 8) u72 72),Z685,Z685⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6204,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7194,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3407,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z828 u72 72) u112 112),(R (R Z4803 u8 8) u72 72),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1502,(R (R (R Z6592 u54 54) u99 99) u118 118),Z1502,Z1502⟩,⟨Z2333,Z7523,Z2333,Z2333⟩⟩,⟨⟨(R u1 Z411 1),Z3613,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1013 u52 52),(R Z5099 u124 124),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1617,Z6857,Z1617,Z1617⟩,(R u116 Z2680 116)⟩,⟨⟨Z592,Z3824,Z592,Z592⟩,⟨(R u21 Z1164 21),Z6008,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u116 Z1863 116),Z7025,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2930 121)⟩,⟨⟨Z707,Z4134,Z707,Z707⟩,⟨Z1350,Z6270,Z1350,Z1350⟩,⟨(R u121 Z2096 121),Z7255,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z3184 u54 54) u64 64)⟩⟩,⟨⟨⟨Z141,Z3445,Z141,Z141⟩,⟨Z890,(R (R Z4828 u8 8) u72 72),Z890,Z890⟩,⟨Z1526,(R (R Z6702 u54 54) u118 118),Z1526,Z1526⟩,⟨(R Z2379 u112 112),(R (R (R Z7657 u54 54) u99 99) u118 118),(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨Z469,Z3663,Z469,Z469⟩,⟨(R u116 Z1034 116),(R Z5172 u112 112),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1643,Z6907,Z1643,Z1643⟩,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z612,Z3860,Z612,Z612⟩,⟨Z1202,(R Z6066 u99 99),Z1202,Z1202⟩,⟨(R u101 Z1897 101),Z7080,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z723,(R Z4360 u124 124),Z723,Z723⟩,⟨(R u27 Z1377 27),Z6341,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2148,Z7312,Z2148,Z2148⟩,(R u128 (R u111 Z3240 111) 128)⟩⟩,⟨⟨⟨Z191,Z3508,Z191,Z191⟩,⟨Z922,(R (R Z4855 u8 8) u72 72),Z922,Z922⟩,⟨Z1543,Z6754,Z1543,Z1543⟩,⟨(R u57 Z2497 57),(R Z7733 u99 99),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,⟨Z1095,Z5433,Z1095,Z1095⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6935,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2841⟩,⟨⟨Z669,Z3885,Z669,Z669⟩,⟨Z1236,(R (R Z6157 u54 54) u118 118),Z1236,Z1236⟩,⟨(R u37 Z1961 37),Z7146,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u111 Z759 111),(R (R Z4753 u8 8) u72 72),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u27 Z1395 27),(R (R Z6482 u54 54) u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u111 (R u108 Z2197 108) 111),(R Z7368 u99 99),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3325,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u111 Z765 111),(R (R Z4758 u8 8) u72 72),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u27 Z1400 27),(R Z6498 u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2258 108),(R (R Z7395 u54 54) u118 118),(R u108 Z2258 108),(R u108 Z2258 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3515,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z931,(R (R Z4862 u8 8) u72 72),Z931,Z931⟩,⟨Z1549,Z6771,Z1549,Z1549⟩,⟨(R u121 Z2529 121),(R (R Z7756 u54 54) u118 118),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z510,Z3733,Z510,Z510⟩,⟨(R u21 Z1101 21),(R Z5492 u112 112),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1737 u2 2) u38 38),Z6944,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,Z2856⟩,⟨⟨Z674,(R (R Z3980 u8 8) u72 72),Z674,Z674⟩,⟨(R Z1250 u72 72),Z6173,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u111 (R u101 Z1986 101) 111),(R (R Z7170 u54 54) u118 118),(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z800,(R (R Z4785 u8 8) u72 72),Z800,Z800⟩,⟨(R u21 Z1461 21),(R (R Z6560 u54 54) u118 118),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2307 101),Z7462,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3574,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z982 91),(R Z5070 u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1585 91),(R (R Z6826 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2594⟩,⟨⟨Z560,Z3780,Z560,Z560⟩,⟨Z1148,Z5966,Z1148,Z1148⟩,⟨Z1819,Z6993,Z1819,Z1819⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z690,(R (R (R Z4024 u8 8) u72 72) u112 112),Z690,Z690⟩,⟨Z1324,(R (R Z6224 u54 54) u118 118),Z1324,Z1324⟩,⟨(R (R Z2059 u72 72) u112 112),Z7209,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u1 Z840 1),(R (R (R Z4810 u8 8) u72 72) u124 124),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1510,(R (R Z6617 u54 54) u118 118),Z1510,Z1510⟩,⟨Z2348,(R (R Z7543 u54 54) u118 118),Z2348,Z2348⟩⟩,⟨⟨(R u65 Z434 65),Z3632,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1021,(R Z5112 u124 124),Z1021,Z1021⟩,⟨(R Z1628 u64 64),(R (R Z6881 u54 54) u118 118),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u116 Z2692 116)⟩,⟨⟨(R u108 Z600 108),Z3833,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1183,Z6022,Z1183,Z1183⟩,⟨(R u37 Z1882 37),Z7051,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2935 121)⟩,⟨⟨Z712,Z4168,Z712,Z712⟩,⟨Z1355,Z6310,Z1355,Z1355⟩,⟨Z2122,Z7266,Z2122,Z2122⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3469,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R Z904 u2 2),(R (R Z4839 u8 8) u72 72),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1531,(R Z6722 u99 99),Z1531,Z1531⟩,⟨(R (R u111 Z2430 111) u112 112),(R Z7688 u99 99),(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩⟩,⟨⟨(R Z481 u2 2),Z3689,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u21 Z1046 21),(R Z5187 u124 124),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u128 Z1648 128),Z6915,(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2806⟩,⟨⟨Z631,Z3866,Z631,Z631⟩,⟨Z1212,Z6077,Z1212,Z1212⟩,⟨(R u101 Z1903 101),(R (R Z7115 u54 54) u118 118),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z729,(R Z4684 u124 124),Z729,Z729⟩,⟨(R u91 Z1382 91),Z6364,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2156 108),Z7343,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z771,(R (R Z4764 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1404 27),Z6512,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R Z7431 u54 54) u118 118),(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3522,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z935,(R (R (R Z4876 u8 8) u72 72) u112 112),Z935,Z935⟩,⟨(R u27 Z1554 27),Z6782,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2551,(R (R (R Z7773 u54 54) u99 99) u118 118),Z2551,Z2551⟩⟩,⟨⟨(R u27 Z522 27),Z3746,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1109,(R Z5677 u124 124),Z1109,Z1109⟩,⟨Z1759,Z6953,Z1759,Z1759⟩,Z2869⟩,⟨⟨Z678,(R (R Z3992 u8 8) u72 72),Z678,Z678⟩,⟨Z1254,Z6189,Z1254,Z1254⟩,⟨(R u111 (R u101 Z1999 101) 111),(R Z7179 u99 99),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z806,(R (R Z4789 u8 8) u72 72),Z806,Z806⟩,⟨(R Z1494 u85 85),(R Z6570 u99 99),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7477,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩⟩,⟨⟨(R Z347 u72 72),Z3589,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z992,Z5086,Z992,Z992⟩,⟨(R u91 Z1592 91),Z6840,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2618 u52 52)⟩,⟨⟨Z576,Z3786,Z576,Z576⟩,⟨(R u21 Z1152 21),Z5990,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z1855 108),(R Z7003 u99 99),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2917 57)⟩,⟨⟨Z700,(R (R (R Z4040 u8 8) u72 72) u124 124),Z700,Z700⟩,⟨Z1329,Z6256,Z1329,Z1329⟩,⟨(R (R Z2063 u72 72) u112 112),Z7238,(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u65 Z866 65),(R (R Z4814 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1515,Z6622,Z1515,Z1515⟩,⟨(R Z2355 u38 38),(R Z7634 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3639,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1027,Z5129,Z1027,Z1027⟩,⟨(R Z1632 u64 64),Z6895,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨Z605,Z3840,Z605,Z605⟩,⟨(R Z1195 u85 85),Z6046,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1889 101),(R (R Z7065 u54 54) u118 118),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z716,Z4196,Z716,Z716⟩,⟨(R u27 Z1363 27),Z6318,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2136,Z7296,Z2136,Z2136⟩,Z3211⟩⟩,⟨⟨⟨Z176,Z3473,Z176,Z176⟩,⟨(R Z909 u2 2),(R (R (R Z4846 u8 8) u72 72) u124 124),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1536,Z6736,Z1536,Z1536⟩,⟨(R u111 Z2434 111),(R Z7697 u99 99),(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨Z489,Z3694,Z489,Z489⟩,⟨(R u21 Z1053 21),Z5209,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u128 Z1652 128),Z6922,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2813⟩,⟨⟨(R Z642 u5 5),Z3875,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1222 u8 8),(R (R Z6089 u54 54) u118 118),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1935 101),(R Z7128 u99 99),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z751,(R (R Z4735 u8 8) u72 72),Z751,Z751⟩,⟨(R u91 Z1387 91),Z6378,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2160,Z7354,Z2160,Z2160⟩,(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z783,(R (R Z4768 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1425 91),(R (R Z6524 u54 54) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2276,Z7445,Z2276,Z2276⟩⟩,⟨⟨(R Z295 u72 72),Z3546,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z964 91),(R (R (R (R Z4886 u8 8) u72 72) u112 112) u124 124),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1564 27),(R (R Z6790 u54 54) u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2570 116),(R (R Z7805 u54 54) u118 118),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3760,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1135,(R Z5918 u99 99),Z1135,Z1135⟩,⟨Z1763,Z6974,Z1763,Z1763⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z682,(R (R Z4002 u8 8) u72 72),Z682,Z682⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6198 u99 99),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2019,Z7186,Z2019,Z2019⟩,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3390,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z825 u72 72) u112 112),(R (R Z4800 u8 8) u72 72),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R Z1498 u85 85),(R (R (R Z6589 u54 54) u99 99) u118 118),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2329,(R (R Z7509 u54 54) u118 118),Z2329,Z2329⟩⟩,⟨⟨Z352,Z3601,Z352,Z352⟩,⟨Z1003,Z5093,Z1003,Z1003⟩,⟨Z1606,(R Z6848 u99 99),Z1606,Z1606⟩,(R u116 Z2674 116)⟩,⟨⟨(R Z588 u44 44),Z3792,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u21 Z1161 21),Z5997,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u116 Z1860 116),(R (R Z7013 u54 54) u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2926 57)⟩,⟨⟨Z704,Z4126,Z704,Z704⟩,⟨Z1345,Z6261,Z1345,Z1345⟩,⟨(R u57 Z2076 57),Z7249,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z884,(R (R (R Z4823 u8 8) u72 72) u124 124),Z884,Z884⟩,⟨Z1521,(R (R Z6663 u54 54) u118 118),Z1521,Z1521⟩,⟨(R Z2376 u112 112),(R (R Z7649 u54 54) u118 118),(R Z2376 u112 112),(R Z2376 u112 112)⟩⟩,⟨⟨Z462,Z3645,Z462,Z462⟩,⟨(R u116 Z1031 116),(R Z5162 u124 124),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1640,Z6902,Z1640,Z1640⟩,(R u37 Z2712 37)⟩,⟨⟨(R u108 Z609 108),Z3854,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1199,Z6060,Z1199,Z1199⟩,⟨(R u101 Z1893 101),Z7074,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z720,Z4320,Z720,Z720⟩,⟨(R u27 Z1371 27),(R (R Z6338 u54 54) u118 118),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2144 108),(R (R Z7304 u54 54) u118 118),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3491,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z918,(R (R (R Z4852 u8 8) u72 72) u112 112),Z918,Z918⟩,⟨Z1540,Z6750,Z1540,Z1540⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z7709 u54 54) u118 118),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z499,Z3712,Z499,Z499⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5383 u112 112),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6929 u54 54) u118 118),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2824⟩,⟨⟨Z665,Z3881,Z665,Z665⟩,⟨(R Z1227 u8 8),Z6094,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z1957 u118 118),(R Z7137 u99 99),(R Z1957 u118 118),(R Z1957 u118 118)⟩,(R Z2998 u124 124)⟩,⟨⟨Z755,(R (R Z4739 u8 8) u72 72),Z755,Z755⟩,⟨(R u91 Z1391 91),(R (R Z6392 u54 54) u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2168,(R Z7362 u99 99),Z2168,Z2168⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3359,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z793,(R (R Z4772 u8 8) u72 72),Z793,Z793⟩,⟨Z1447,Z6546,Z1447,Z1447⟩,⟨(R u37 Z2294 37),(R Z7453 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨Z300,Z3564,Z300,Z300⟩,⟨(R u91 Z973 91),Z4906,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1571 27),Z6798,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 Z2582 116)⟩,⟨⟨(R u91 Z550 91),Z3773,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5961,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1788,(R Z6983 u99 99),Z1788,Z1788⟩,(R u128 Z2893 128)⟩,⟨⟨Z686,(R (R Z4012 u8 8) u72 72),Z686,Z686⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6210,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7196,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z88,Z3408,Z88,Z88⟩,⟨(R (R Z829 u72 72) u112 112),(R (R Z4804 u8 8) u72 72),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1504,(R Z6594 u99 99),Z1504,Z1504⟩,⟨Z2336,(R (R Z7528 u54 54) u118 118),Z2336,Z2336⟩⟩,⟨⟨(R u1 Z415 1),Z3614,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1014 u52 52),Z5100,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1618,(R (R Z6860 u54 54) u118 118),Z1618,Z1618⟩,(R u116 Z2683 116)⟩,⟨⟨Z593,Z3828,Z593,Z593⟩,⟨Z1168,(R (R Z6017 u54 54) u118 118),Z1168,Z1168⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z7034 u54 54) u118 118),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2931 121)⟩,⟨⟨Z708,Z4136,Z708,Z708⟩,⟨Z1351,(R (R Z6282 u54 54) u118 118),Z1351,Z1351⟩,⟨(R u121 Z2100 121),(R Z7257 u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨Z149,Z3446,Z149,Z149⟩,⟨Z894,(R (R (R Z4831 u8 8) u72 72) u112 112),Z894,Z894⟩,⟨Z1527,(R (R Z6703 u54 54) u118 118),Z1527,Z1527⟩,⟨Z2380,Z7661,Z2380,Z2380⟩⟩,⟨⟨Z471,Z3665,Z471,Z471⟩,⟨(R u116 Z1035 116),(R (R Z5175 u112 112) u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1644,(R Z6908 u99 99),Z1644,Z1644⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨Z1205,Z6069,Z1205,Z1205⟩,⟨(R u101 Z1898 101),Z7084,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z724,Z4368,Z724,Z724⟩,⟨(R u91 Z1378 91),Z6343,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2150,(R (R Z7317 u54 54) u118 118),Z2150,Z2150⟩,(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3509,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z924,(R (R (R Z4856 u8 8) u72 72) u124 124),Z924,Z924⟩,⟨Z1544,Z6756,Z1544,Z1544⟩,⟨(R u57 Z2499 57),(R (R (R Z7738 u54 54) u99 99) u118 118),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z506,Z3719,Z506,Z506⟩,⟨(R u21 Z1096 21),(R Z5436 u112 112),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1712,(R Z6937 u99 99),Z1712,Z1712⟩,Z2845⟩,⟨⟨Z670,Z3886,Z670,Z670⟩,⟨Z1238,(R (R Z6158 u54 54) u118 118),Z1238,Z1238⟩,⟨(R u37 Z1962 37),(R (R Z7149 u54 54) u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u111 Z760 111),(R (R Z4754 u8 8) u72 72),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u27 Z1396 27),(R (R Z6483 u54 54) u118 118),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2200 108),Z7371,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44202 ok44202)
