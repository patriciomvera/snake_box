import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s22922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 1008916277358231624) (lf 2751782921) (lf 2751782921)) (node (lf 8486430125394151096454) (lf 84671925010446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13503584176538181550126)) (node (node (lf 9961593097067773902854) (lf 16107307019) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11215908654132681343016) (lf 9298059818845317169180) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 129754184122416) (lf 1761367) (lf 1761367)) (lf 974935)) (node (node (lf 1319065) (lf 1135014320024813612) (lf 1319065) (lf 1319065)) (node (lf 12953526453) (lf 1080973873275011116) (lf 12953526453) (lf 12953526453)) (lf 8265136760400524181660) (lf 115457138711704186634747966)) (node (node (lf 8191075032088930599054) (lf 131956429316192) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 1112510063367127048) (lf 4362592303) (lf 4362592303)) (lf 16376496357) (lf 3375385))) (node (node (node (lf 73733) (lf 3514795) (lf 73733) (lf 73733)) (node (lf 12550791341) (lf 1117018061578109028) (lf 12550791341) (lf 12550791341)) (node (lf 1794253) (lf 8707754993589701623822) (lf 1794253) (lf 1794253)) (lf 141303419363565)) (node (node (lf 11879456905) (lf 878288799225069596) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 9298275991627431346204) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101255833) (lf 120959567364166) (lf 15101255833) (lf 15101255833)) (lf 8389615675)) (node (node (lf 120409073901723) (lf 131954483036212) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 8486529196882861523002) (lf 138001394393243) (lf 138001394393243)) (lf 140202833862871) (lf 70927023808577)) (node (node (lf 10625612834976808796184) (lf 1135043458626453624) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325167) (lf 16577429564) (lf 17114325167) (lf 17114325167)) (lf 6913040425) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 15906250925) (lf 7895918118056491204636) (lf 15906250925) (lf 15906250925)) (node (lf 5436465167) (lf 999883785980477466) (lf 5436465167) (lf 5436465167)) (lf 2007219)) (node (node (lf 98966516727954) (lf 878296495940796446) (lf 98966516727954) (lf 98966516727954)) (node (lf 11363716799950966136882) (lf 1080962877890134056) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1117015867253227672) (lf 140752387571806) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889492541)) (node (node (lf 12684861595) (lf 1026927930309902400) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977629) (lf 1080989268317077576) (lf 35738221977629) (lf 35738221977629)) (lf 70925010329633) (lf 141304358772929)) (node (node (lf 7084274890716363292816) (lf 837756401773658142) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197744817) (lf 15839158380) (lf 141300197744817) (lf 141300197744817)) (lf 16040960235) (lf 3359031))) (node (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702671) (lf 9297915703657241051164) (lf 11879702671) (lf 11879702671)) (node (lf 184724396580942) (lf 140748226822176) (lf 184724396580942) (lf 184724396580942)) (lf 7852564533)) (node (node (lf 14429642887) (lf 1035935127954047016) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 1080981569588084776) (lf 1564823) (lf 1564823)) (lf 16846119067) (lf 141304224653501)) (node (node (lf 34636831121423) (lf 1144024269602144328) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021021) (lf 1080990369707769956) (lf 139100906021021) (lf 139100906021021)) (lf 17248821409) (lf 3162371)) (node (node (lf 10773348927599370584068) (lf 1035922481959714860) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 581699) (lf 792708306576998408) (lf 581699) (lf 581699)) (lf 139104396091621) (lf 3162443)))) (node (node (node (node (lf 155655) (lf 3178845) (lf 155655) (lf 155655)) (node (lf 3825541129) (lf 1135017066924834888) (lf 3825541129) (lf 3825541129)) (node (lf 5436416071) (lf 87970459942926) (lf 5436416071) (lf 5436416071)) (lf 132507192058031)) (node (node (lf 96217938927759) (lf 138551552508028) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783085) (lf 8265105201110486532124) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419007622332438) (lf 990888681219424304) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2023639)) (node (node (lf 10805780617) (lf 1035935128356700206) (lf 10805780617) (lf 10805780617)) (node (lf 12953526441) (lf 9298113870836938735660) (lf 12953526441) (lf 12953526441)) (lf 9298167940976408625308) (lf 141304358985919)) (node (node (lf 8191210140077751713934) (lf 1035953271707844708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 10737836064) (lf 8523341883) (lf 8523341883)) (lf 7449927751) (lf 3162395))) (node (node (node (lf 2617319431) (lf 3260781) (lf 2617319431) (lf 2617319431)) (node (lf 102266259734690) (lf 1117019161089736806) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925327) (lf 8781442897289941483546) (lf 1925327) (lf 1925327)) (lf 140753663541484)) (node (node (lf 1204243) (lf 878307490923020316) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 7084324430306089467934) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101239497) (lf 140750776959046) (lf 15101239497) (lf 15101239497)) (lf 16980599019)) (node (node (lf 981886983952621714) (lf 878307492936286266) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548349) (lf 1080989267780206656) (lf 1548349) (lf 1548349)) (lf 9371954918371161194702) (lf 70926889394241)) (node (node (lf 10625756967207516209176) (lf 1035911486843437080) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222010401) (lf 13288529990) (lf 35738222010401) (lf 35738222010401)) (lf 8121000009) (lf 3440943))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12685025453) (lf 9150296715071022415900) (lf 12685025453) (lf 12685025453)) (node (lf 7449862223) (lf 7305703374689027883040) (lf 7449862223) (lf 7449862223)) (lf 1859795)) (node (node (lf 116560313417880) (lf 1008913529518686238) (lf 116560313417880) (lf 116560313417880)) (node (lf 516153) (lf 1080969474959999016) (lf 516153) (lf 516153)) (node (lf 6376104027) (lf 1153030364848586822) (lf 6376104027) (lf 6376104027)) (lf 114852675792889672658419772)) (node (node (lf 14832378013) (lf 1135014321366990912) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311901) (lf 1080990367828721736) (lf 68723839311901) (lf 68723839311901)) (lf 70925010214945) (lf 141304224686305)) (node (node (lf 8265006124671490523280) (lf 810740301567524904) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197728433) (lf 15973376110) (lf 141300197728433) (lf 141300197728433)) (lf 16040943843) (lf 3522871))) (node (node (node (lf 900812294652502150) (lf 107212988088350) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403519221903) (lf 9297933718055750565916) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 990879885126402080) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114389)) (node (node (lf 1261025489527685128) (lf 1135014319756378152) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 2023575) (lf 8486529186987256873000) (lf 2023575) (lf 2023575)) (lf 53332555767837) (lf 139104664395965)) (node (node (lf 88521357615247) (lf 1035944475614822484) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557073053) (lf 1117024664285020260) (lf 106115557073053) (lf 106115557073053)) (lf 15369789603) (lf 3514795)) (node (node (lf 6912598055) (lf 1116988374764159022) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 9127460872) (lf 1728707) (lf 1728707)) (lf 139104127590573) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824393) (lf 1135023663994601556) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512009) (lf 103363622961166) (lf 13490512009) (lf 13490512009)) (lf 131407411994799)) (node (node (lf 927837191354318991) (lf 878297595049787416) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 106114751783057) (lf 1080987066340999196) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967038103) (lf 12617121852) (lf 14967038103) (lf 14967038103)) (lf 13872528070710259515448)) (node (node (lf 32437673631771) (lf 1144021519413788718) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 1080989266438029356) (lf 16711622825) (lf 16711622825)) (lf 69825498701855) (lf 9445881521099734106302)) (node (node (lf 53328528793629) (lf 1144039662764933220) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575611) (lf 87968916832288) (lf 12953575611) (lf 12953575611)) (lf 131407143297191) (lf 3326235))) (node (node (node (lf 4764852231) (lf 3260783) (lf 4764852231) (lf 4764852231)) (node (lf 128655344124066) (lf 7084261376612771282968) (lf 128655344124066) (lf 128655344124066)) (node (lf 1053962173398220994) (lf 10335420442) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 140753663525040)) (node (node (lf 1728659) (lf 1008913529384468508) (lf 1728659) (lf 1728659)) (node (lf 483379) (lf 9371846796239801221150) (lf 483379) (lf 483379)) (node (lf 14295834777) (lf 15972810832) (lf 14295834777) (lf 14295834777)) (lf 17114816731)) (node (node (lf 51131384569883) (lf 1035935129162006586) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 9150539933640156676168) (lf 68723839311931) (lf 68723839311931)) (lf 9371954918370892693662) (lf 141304359002353)) (node (node (lf 106113677910161) (lf 900805697045331996) (lf 106113677910161) (lf 106113677910161)) (node (lf 35737953509409) (lf 14764703795) (lf 35737953509409) (lf 35737953509409)) (lf 1621361843396968488) (lf 3244337))) (node (node (node (lf 9740205152083657170950) (lf 3391869) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1433647) (lf 7084306414808068325404) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 8707655924293503942688) (lf 16040714439) (lf 16040714439)) (lf 8389599349)) (node (node (lf 5838725143) (lf 878296496611885096) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 8486403086197690269736) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 1071977664975962192) (lf 14967087323) (lf 14967087323)) (lf 141304224768189)) (node (node (lf 1810589) (lf 1008916280780783688) (lf 1810589) (lf 1810589)) (node (lf 106115557187765) (lf 1144046260170244168) (lf 106115557187765) (lf 106115557187765)) (lf 141302345490653) (lf 141303956119745)) (node (node (lf 3557138473) (lf 1026913083681701928) (lf 3557138473) (lf 3557138473)) (node (lf 141300197695649) (lf 130853897093200) (lf 141300197695649) (lf 141300197695649)) (lf 1941613) (lf 3350935))) (node (node (node (lf 11611119761) (lf 107214867136570) (lf 11611119761) (lf 11611119761)) (node (lf 16040583343) (lf 7379562406379015110684) (lf 16040583343) (lf 16040583343)) (node (lf 186924762046546) (lf 8191345248612301635616) (lf 186924762046546) (lf 186924762046546)) (lf 16980549813)) (node (node (lf 1261038684137005064) (lf 878307491996762156) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 3825639449) (lf 9150620980841263448104) (lf 3825639449) (lf 3825639449)) (lf 12839366271999406669852) (lf 9445872513900345000124)) (node (node (lf 105014166282383) (lf 1026938375871692886) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 846775145363636232) (lf 139100905971885) (lf 139100905971885)) (lf 1876069) (lf 3227913)) (node (node (lf 15503532199) (lf 131953476108340) (lf 15503532199) (lf 15503532199)) (node (lf 56630687883271) (lf 130851011411976) (lf 56630687883271) (lf 56630687883271)) (lf 9298226494919463764140) (lf 3260753)))) (node (node (node (node (lf 1335443) (lf 3293535) (lf 1335443) (lf 1335443)) (node (lf 96768366002312) (lf 131956428898400) (lf 96768366002312) (lf 96768366002312)) (node (lf 876635) (lf 122055320911886) (lf 876635) (lf 876635)) (lf 8855513644349823500462)) (node (node (lf 11879456911) (lf 1026927927625547800) (lf 11879456911) (lf 11879456911)) (node (lf 97318390276241) (lf 8486529180390187106332) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711868629) (lf 130854501072956) (lf 16711868629) (lf 16711868629)) (lf 1153058410315284664)) (node (node (lf 85232590957989897410068490) (lf 963877534721294388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11585104751533025091634) (lf 9150485876150976970798) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 105784551419033653416149022) (lf 70927023841401)) (node (node (lf 35736342732825) (lf 1144040762276560998) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325103) (lf 11812134960) (lf 12819325103) (lf 12819325103)) (lf 1108016365720617126) (lf 3211553))) (node (node (node (lf 10134560903) (lf 3359091) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 6198817663272125448220) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 130852219371546) (lf 1695823) (lf 1695823)) (lf 2023669)) (node (node (lf 12147990681) (lf 131954482839580) (lf 12147990681) (lf 12147990681)) (node (lf 1532083) (lf 8412490009113151242280) (lf 1532083) (lf 1532083)) (node (lf 16711950489) (lf 130856648556636) (lf 16711950489) (lf 16711950489)) (lf 2072701)) (node (node (lf 10805813403) (lf 900827140743299136) (lf 10805813403) (lf 10805813403)) (node (lf 33539064438813) (lf 9150593976835685220424) (lf 33539064438813) (lf 33539064438813)) (lf 70925010329693) (lf 141304358969569)) (node (node (lf 106113677861009) (lf 1134992877669023772) (lf 106113677861009) (lf 106113677861009)) (node (lf 96718788228421268288241696) (lf 14898937907) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1925227) (lf 3375413))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567662002214) (lf 8264898035527627112476) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714383) (lf 120957017227296) (lf 16040714383) (lf 16040714383)) (lf 8389566565)) (node (node (lf 10671546515) (lf 954870334661230632) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 9371846801737359360040) (lf 1564851) (lf 1564851)) (lf 14967070931) (lf 141304224719085)) (node (node (lf 18144022454287) (lf 1117002671837872200) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399665309) (lf 8412724220483030745172) (lf 103916399665309) (lf 103916399665309)) (lf 141302345490593) (lf 9482770506747171569856)) (node (node (lf 10773132750418941853700) (lf 864785696119324716) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 9445602264933595545760) (lf 693629114774667272) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1639370194860933164) (lf 3162439))) (node (node (node (lf 13691486352) (lf 117660831580246) (lf 13691486352) (lf 13691486352)) (node (lf 8781505959783715618958) (lf 7822320292945868685340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482325) (lf 108863462883376) (lf 16443482325) (lf 16443482325)) (lf 9298276040562678857908)) (node (node (lf 10805780631) (lf 131952938418187) (lf 10805780631) (lf 10805780631)) (node (lf 8120705081) (lf 1135039058768003112) (lf 8120705081) (lf 8120705081)) (lf 123709890928797) (lf 2089087)) (node (node (lf 122606218076303) (lf 1026943873429831776) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401632412) (lf 16577003528) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 134156258156770) (lf 3244303)) (node (node (lf 15503581351) (lf 1035933477075992640) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 999873890375827464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826438291503) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 2751782921) (lf 1026930675867746376) (lf 2751782921) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 7305604285601620901902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203907735787)) (node (node (lf 9961593105863866925062) (lf 16107307075) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1369121227842879528) (lf 9371846795140289593372) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 52232641470535) (lf 130853695766576) (lf 52232641470535) (lf 52232641470535)) (lf 2040055)) (node (node (lf 12416393353) (lf 878307492130979886) (lf 12416393353) (lf 12416393353)) (node (lf 12416622761) (lf 9150485875051465343020) (lf 12416622761) (lf 12416622761)) (lf 9298167940976811344028) (lf 115457138711704186634616894)) (node (node (lf 8191210140627843104918) (lf 1117015865977405536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 12013649934) (lf 4362592287) (lf 4362592287)) (lf 1892455) (lf 3408153))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 12550774947) (lf 1135032460087623780) (lf 12550774947) (lf 12550774947)) (node (lf 1925325) (lf 8781541969884674048014) (lf 1925325) (lf 1925325)) (lf 132507192107185)) (node (node (lf 11879587985) (lf 774704902311346204) (lf 11879587985) (lf 11879587985)) (node (lf 106114751733905) (lf 7379454321087469649950) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711868617) (lf 122059079008326) (lf 16711868617) (lf 16711868617)) (lf 8523833435)) (node (node (lf 837756402579759250) (lf 1116999922052169780) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325083) (lf 9298194943326812946490) (lf 12819325083) (lf 12819325083)) (lf 140202833862863) (lf 70927023611969)) (node (node (lf 10625756950164884652056) (lf 1144050657881211000) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325151) (lf 990895284127760444) (lf 17114325151) (lf 17114325151)) (lf 8121016393) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 1548461) (lf 8264852999531353325596) (lf 1548461) (lf 1548461)) (node (lf 6375989319) (lf 1062934181703188506) (lf 6375989319) (lf 6375989319)) (lf 2023651)) (node (node (lf 116558702772370) (lf 878297595452440606) (lf 116558702772370) (lf 116558702772370)) (node (lf 12685090997) (lf 7084387486198430908456) (lf 12685090997) (lf 12685090997)) (node (lf 1117015867253129368) (lf 130857722298476) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926889361469)) (node (node (lf 14832345243) (lf 1035935129564659776) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311925) (lf 9150611991234194735176) (lf 68723839311925) (lf 68723839311925)) (lf 70925010313297) (lf 141304224751857)) (node (node (lf 8264866511433774596240) (lf 1026907586123563038) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197744801) (lf 15838666860) (lf 141300197744801) (lf 141300197744801)) (lf 15906726115) (lf 3408183))) (node (node (node (lf 756688309946753158) (lf 3309953) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16040468655) (lf 7822194192156302082076) (lf 16040468655) (lf 16040468655)) (node (lf 184724396580936) (lf 891800692518862880) (lf 184724396580936) (lf 184724396580936)) (lf 7852433461)) (node (node (lf 7895918115861830975622) (lf 131952670171176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 8412724196293774934056) (lf 2023615) (lf 2023615)) (lf 9224371956933029675162) (lf 141304224522429)) (node (node (lf 52229017165839) (lf 963886881576763476) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138605) (lf 9150621013826612281444) (lf 106115557138605) (lf 106115557138605)) (lf 1153045214564941984) (lf 3195139)) (node (node (lf 10773348927599370633220) (lf 131952939237420) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 680003) (lf 8117360100739585015816) (lf 680003) (lf 680003)) (lf 132507057823917) (lf 3195211)))) (node (node (node (node (lf 286727) (lf 3195229) (lf 286727) (lf 286727)) (node (lf 335881) (lf 1144024266179592264) (lf 335881) (lf 335881)) (node (lf 44535120453641) (lf 720654011073822734) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735759)) (node (node (lf 783713206245908614) (lf 139651064135806) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783081) (lf 9150548916650155622428) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038163) (lf 8191345257408394657840) (lf 14967038163) (lf 14967038163)) (lf 2039929)) (node (node (lf 12416458905) (lf 131954482987054) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 8412724198492798189612) (lf 12953526425) (lf 12953526425)) (lf 1826911) (lf 141304358887647)) (node (node (lf 1318945) (lf 131956697751652) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 12013797408) (lf 4228243487) (lf 4228243487)) (lf 7449927719) (lf 3195163))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 128654538801314) (lf 1135033559599251558) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794243) (lf 103364428267546) (lf 1794243) (lf 1794243)) (lf 132507124990128)) (node (node (lf 1812127763) (lf 900827138327379996) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 8412490003615593103390) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711950549) (lf 14764703824) (lf 16711950549) (lf 16711950549)) (lf 16980599003)) (node (node (lf 1286173) (lf 900827140340645946) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 1117024661869101120) (lf 35738222026805) (lf 35738222026805)) (lf 8265145767599913156766) (lf 70926620958785)) (node (node (lf 106113677910173) (lf 1116976280136253464) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221944865) (lf 16577511494) (lf 35738221944865) (lf 35738221944865)) (lf 8120999977) (lf 3457327))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 130304812916909) (lf 9371657643955939688476) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989263) (lf 792721500716531744) (lf 6375989263) (lf 6375989263)) (lf 1859763)) (node (node (lf 1237015) (lf 1035935127282958366) (lf 1237015) (lf 1237015)) (node (lf 466967) (lf 7822320299542938452008) (lf 466967) (lf 466967)) (node (lf 6241869907) (lf 8781641079862801956934) (lf 6241869907) (lf 6241869907)) (lf 114852675792889672658288700)) (node (node (lf 12684894365) (lf 1144021520621748288) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810925) (lf 9150620998433449492552) (lf 68723570810925) (lf 68723570810925)) (lf 12987084341976450695200) (lf 141304224686273)) (node (node (lf 1335331) (lf 837761899331797032) (lf 1335331) (lf 1335331)) (node (lf 141300197728417) (lf 16577839214) (lf 141300197728417) (lf 141300197728417)) (lf 1958123) (lf 3359035))) (node (node (node (lf 900812294652559497) (lf 107213659177000) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11745419407) (lf 7084333436405832597532) (lf 11745419407) (lf 11745419407)) (node (lf 1744981) (lf 999887084515360800) (lf 1744981) (lf 1744981)) (lf 16712114357)) (node (node (lf 1261038684137005078) (lf 1144021519011135528) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 9076653869361316282518) (lf 1080989266169593896) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 68725987057693) (lf 139104127525053)) (node (node (lf 122606352326811) (lf 131955624009812) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472877) (lf 1135039062794535012) (lf 139101174472877) (lf 139101174472877)) (lf 15772475619) (lf 3547567)) (node (node (lf 11342766243) (lf 864790094165835828) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 120955406614536) (lf 1859779) (lf 1859779)) (lf 9298240007368016167116) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 101716705222793) (lf 1117010364996714582) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490503816) (lf 108861181181966) (lf 13490503816) (lf 13490503816)) (lf 140203773452463)) (node (node (lf 927837191354310790) (lf 878307490654584856) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132504104607919) (lf 9150593952646429409308) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 120958896275516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249018101)) (node (node (lf 85232590831888008332066826) (lf 878304193998700596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9150449853405299277976) (lf 9150611975841031946284) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 69825364451359) (lf 9445881521099733975230)) (node (node (lf 35736342749209) (lf 131956831969382) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 135800424103968) (lf 12953575599) (lf 12953575599)) (lf 1108016365720846534) (lf 3490077))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 1080956279746527256) (lf 1417261) (lf 1417261)) (node (lf 15906611405) (lf 120956614574106) (lf 15906611405) (lf 15906611405)) (lf 958547)) (node (node (lf 10403111059) (lf 1026927927893983260) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 1080989265498505246) (lf 417827) (lf 417827)) (node (lf 16711852185) (lf 17180917840) (lf 16711852185) (lf 16711852185)) (lf 17114816699)) (node (node (lf 51131384602653) (lf 1116999922454822970) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 9298113886230101524552) (lf 33539064504365) (lf 33539064504365)) (lf 9371950412022486253726) (lf 141304359002337)) (node (node (lf 106113677893785) (lf 954848892573876252) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862534689) (lf 14765416540) (lf 70922862534689) (lf 70922862534689)) (lf 1621351947657871400) (lf 3260721))) (node (node (node (lf 9740205152083657170948) (lf 3416479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941189316623) (lf 7379454319987958022172) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 103364830920736) (lf 13893165199) (lf 13893165199)) (lf 8121131109)) (node (node (lf 10671562903) (lf 878300894658461736) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 1080973873006575656) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 1153042459476590672) (lf 14832853203) (lf 14832853203)) (lf 139105067180253)) (node (node (lf 14832607389) (lf 1026930679290298440) (lf 14832607389) (lf 14832607389)) (node (lf 106115557187741) (lf 9298276015816687157320) (lf 106115557187741) (lf 106115557187741)) (lf 123710025212065) (lf 141303419248833)) (node (node (lf 6778363945) (lf 1035920282936459304) (lf 6778363945) (lf 6778363945)) (node (lf 141300197630113) (lf 1112518865097424988) (lf 141300197630113) (lf 141300197630113)) (lf 68726792478821) (lf 3440961))) (node (node (node (lf 13758734481) (lf 107215269789760) (lf 13758734481) (lf 13758734481)) (node (lf 16040452239) (lf 8265006121918684200988) (lf 16040452239) (lf 16040452239)) (node (lf 186924762103893) (lf 8781641058972081029152) (lf 186924762103893) (lf 186924762103893)) (lf 16443547861)) (node (node (lf 10805780631) (lf 900827139401121836) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 9298194933431208296488) (lf 8120639541) (lf 8120639541)) (lf 12839492374438441861148) (lf 9445872513899808129212)) (node (node (lf 122606352326799) (lf 1035945575126450262) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971869) (lf 9127223304) (lf 139100905971869) (lf 139100905971869)) (lf 7315693667) (lf 3326217)) (node (node (lf 11745419427) (lf 864793392700719162) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848834) (lf 140746616209416) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 9298240007367613317292) (lf 3293521)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 101166412513416) (lf 1117015862554853472) (lf 101166412513416) (lf 101166412513416)) (node (lf 12175328519692063621130) (lf 129751902421006) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 9372026984762365821102)) (node (node (lf 88520417992841) (lf 1035935126880305176) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030833321) (lf 1080989265364287516) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150809) (lf 140750105870396) (lf 14430150809) (lf 14430150809)) (lf 2056315)) (node (node (lf 102815008792731) (lf 1008913530995081268) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 9371846805035894243374) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 105785658228184424664121374) (lf 70927023841377)) (node (node (lf 53328528777241) (lf 136355549569144) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325087) (lf 16577331248) (lf 12819325087) (lf 12819325087)) (lf 9076870067985174806694) (lf 3277089))) (node (node (node (lf 11208302727) (lf 3391859) (lf 11208302727) (lf 11208302727)) (node (lf 7315365933) (lf 6346391615862070296604) (lf 7315365933) (lf 7315365933)) (node (lf 5436465223) (lf 140747824168986) (lf 5436465223) (lf 5436465223)) (lf 2056437)) (node (node (lf 14295474329) (lf 1116999920441557020) (lf 14295474329) (lf 14295474329)) (node (lf 1466531) (lf 1080958479843557416) (lf 1466531) (lf 1466531)) (node (lf 16711753881) (lf 140752253354076) (lf 16711753881) (lf 16711753881)) (lf 70926889607277)) (node (node (lf 121506840682651) (lf 954870336271843392) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860077) (lf 9298167929425630068808) (lf 68723570860077) (lf 68723570860077)) (lf 53332690051105) (lf 141304358969537)) (node (node (lf 123705863905425) (lf 774706006990356510) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421873) (lf 14899634270) (lf 106115691421873) (lf 106115691421873)) (lf 7449976939) (lf 3391797))) (node (node (node (lf 92919001391241) (lf 3408255) (lf 92919001391241) (lf 92919001391241)) (node (lf 91277957943850287122137102) (lf 8412471988117571960860) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513262256791076936) (lf 122056528871456) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8389566549)) (node (node (lf 14429642899) (lf 963877533915988008) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 8265096200508301541416) (lf 1466535) (lf 1466535)) (lf 16846151899) (lf 141304224719069)) (node (node (lf 34636831121435) (lf 1135017070347386952) (lf 34636831121435) (lf 34636831121435)) (node (lf 139100906021045) (lf 9298185950421209350228) (lf 139100906021045) (lf 139100906021045)) (lf 17248821469) (lf 9482770506746634698944)) (node (node (lf 10773348927599370633250) (lf 900814493138354220) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 9445602264933595480224) (lf 87970057289736) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1639378441399517228) (lf 3211591))) (node (node (node (lf 13691617424) (lf 123158389719136) (lf 13691617424) (lf 13691617424)) (node (lf 1450033) (lf 8265042150715703230492) (lf 1450033) (lf 1450033)) (node (lf 1810645) (lf 11811815472) (lf 1810645) (lf 1810645)) (lf 991351)) (node (node (lf 10268893321) (lf 131952938606636) (lf 10268893321) (lf 10268893321)) (node (lf 3825541145) (lf 7084333445201925619756) (lf 3825541145) (lf 3825541145)) (lf 139103322218653) (lf 70927023726687)) (node (node (lf 122606218043535) (lf 1035951072684589152) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298010295745849426076) (lf 98415418146824) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15839568098) (lf 3260687)) (node (node (lf 15503515783) (lf 131954281414720) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 1062924286098538504) (lf 127008023060679) (lf 127008023060679)) (lf 13503584176538450182222) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 286725) (lf 286725)) (node (lf 3288670217) (lf 1035937875122503752) (lf 3288670217) (lf 3288670217)) (node (lf 8486466157489704943750) (lf 693632413309550606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203907735783)) (node (node (lf 9961593105864873598986) (lf 16107724944) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1369129474381430828) (lf 8412670146501176623132) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 52232641372183) (lf 140749300564016) (lf 52232641372183) (lf 52232641372183)) (lf 2089207)) (node (node (lf 1253513) (lf 900827139535339566) (lf 1253513) (lf 1253513)) (node (lf 12416622745) (lf 9371846803936382615596) (lf 12416622745) (lf 12416622745)) (lf 9298167940976811278492) (lf 141304358985967)) (node (node (lf 8191210140627843104910) (lf 1135030264486920288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523358271) (lf 12013748250) (lf 8523358271) (lf 8523358271)) (lf 7449927779) (lf 3424537))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 15772115117) (lf 1144039659342381156) (lf 15772115117) (lf 15772115117)) (node (lf 1695939) (lf 87971265249306) (lf 1695939) (lf 1695939)) (lf 141303419363505)) (node (node (lf 97317584773257) (lf 878300893853155356) (lf 97317584773257) (lf 97317584773257)) (node (lf 132504104607913) (lf 8412471989217083588638) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430052505) (lf 129755660517446) (lf 14430052505) (lf 14430052505)) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 1135014320561684532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 9371846814931498893376) (lf 16845856923) (lf 16845856923)) (lf 140202833862815) (lf 70926889590881)) (node (node (lf 10625756967207516225564) (lf 1144052856904466556) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581121) (lf 13288128563) (lf 1581121) (lf 1581121)) (lf 8121016361) (lf 3309861))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 15906349229) (lf 8412426952121298173980) (lf 15906349229) (lf 15906349229)) (node (lf 7449731143) (lf 8707854079378573721626) (lf 7449731143) (lf 7449731143)) (lf 2056419)) (node (node (lf 116560313385106) (lf 878307491057238046) (lf 116560313385106) (lf 116560313385106)) (node (lf 16443220149) (lf 1080966176425066536) (lf 16443220149) (lf 16443220149)) (node (lf 1117015867118911640) (lf 140753327095916) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 68727329366109)) (node (node (lf 1319069) (lf 131954483134528) (lf 1319069) (lf 1319069)) (node (lf 35738221912093) (lf 9298185943824139583560) (lf 35738221912093) (lf 35738221912093)) (lf 53332555735073) (lf 141304224751841)) (node (node (lf 8265006124671624773784) (lf 131951999713310) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557171361) (lf 16577822828) (lf 106115557171361) (lf 106115557171361)) (lf 16846266603) (lf 3424567))) (node (node (node (lf 900803498022609030) (lf 107212585435160) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131403519221927) (lf 8264916049926136627228) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 8117459193125526880288) (lf 5839167571) (lf 5839167571)) (lf 16980582645)) (node (node (lf 1253401) (lf 131954482937896) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 1080987067146305576) (lf 1368215) (lf 1368215)) (lf 1810525) (lf 139104664527069)) (node (node (lf 52228882915343) (lf 1008922877850550356) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 9298194966416557129828) (lf 106115557138589) (lf 106115557138589)) (lf 7181475939) (lf 3318163)) (node (node (lf 1368103) (lf 864786795630952494) (lf 1368103) (lf 1368103)) (node (lf 811075) (lf 103363220307976) (lf 811075) (lf 811075)) (lf 139104396091565) (lf 3244363)))) (node (node (node (node (lf 548871) (lf 3277149) (lf 548871) (lf 548871)) (node (lf 3288670217) (lf 1008922874427998292) (lf 3288670217) (lf 3288670217)) (node (lf 4899528713) (lf 8117288046444081840142) (lf 4899528713) (lf 4899528713)) (lf 140203907735727)) (node (node (lf 927828394321764486) (lf 878287699444989976) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318524493969) (lf 9371909845535072895004) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430134471) (lf 8781650074967428808752) (lf 14430134471) (lf 14430134471)) (lf 8658034805)) (node (node (lf 12416393353) (lf 1116999921649516590) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 9298167914032467279916) (lf 16711688377) (lf 16711688377)) (lf 69825498701911) (lf 141304358756543)) (node (node (lf 18144022470681) (lf 1117018065000661092) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341871) (lf 16577200160) (lf 8523341871) (lf 8523341871)) (lf 6912794663) (lf 3277083))) (node (node (node (lf 1543626759) (lf 3342701) (lf 1543626759) (lf 1543626759)) (node (lf 128655344124076) (lf 1144040758854008934) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925315) (lf 8781496940485470027802) (lf 1925315) (lf 1925315)) (lf 1153054011731837104)) (node (node (lf 1237139) (lf 954870333855924252) (lf 1237139) (lf 1237139)) (node (lf 8855301943827497320592) (lf 1080958479172468766) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101239449) (lf 14898937936) (lf 15101239449) (lf 15101239449)) (lf 16980598971)) (node (node (lf 33537319477275) (lf 963877535123947578) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026797) (lf 8265096218100487585864) (lf 35738222026797) (lf 35738222026797)) (lf 9371954918371161194654) (lf 14167680482238421270592)) (node (node (lf 88521357598865) (lf 756690508969213980) (lf 88521357598865) (lf 88521357598865)) (node (lf 70922862567473) (lf 1466448) (lf 70922862567473) (lf 70922862567473)) (lf 6778593321) (lf 3178801))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906250925) (lf 6346436651858344083484) (lf 15906250925) (lf 15906250925)) (node (lf 7449731087) (lf 8117360113933724549152) (lf 7449731087) (lf 7449731087)) (lf 9224480056518695862450)) (node (node (lf 2080579607) (lf 1116999920575774750) (lf 2080579607) (lf 2080579607)) (node (lf 516119) (lf 8265042157312772997160) (lf 516119) (lf 516119)) (node (lf 6241869851) (lf 8707863110767084290118) (lf 6241869851) (lf 6241869851)) (lf 141304224768237)) (node (node (lf 14832378013) (lf 954873085252239432) (lf 14832378013) (lf 14832378013)) (node (lf 68723570810909) (lf 9371981927318366765128) (lf 68723570810909) (lf 68723570810909)) (lf 12987084341976450596896) (lf 141303956250849)) (node (node (lf 1368227) (lf 864783497096069160) (lf 1368227) (lf 1368227)) (node (lf 106115288670369) (lf 108863664291910) (lf 106115288670369) (lf 106115288670369)) (lf 1925347) (lf 3506491))) (node (node (node (lf 122891) (lf 107214061830190) (lf 122891) (lf 122891)) (node (lf 16040452263) (lf 7895990175650529263644) (lf 16040452263) (lf 16040452263)) (node (lf 1531287651155091538) (lf 1062937480238071840) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980549861)) (node (node (lf 1261038683667218440) (lf 878300894926897196) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362543157) (lf 9150611973642008690728) (lf 4362543157) (lf 4362543157)) (lf 68725718556701) (lf 9445872513900345131228)) (node (node (lf 88521357582479) (lf 1135023667417153620) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472861) (lf 1117024664419237990) (lf 139101174472861) (lf 139101174472861)) (lf 15504007331) (lf 3383707)) (node (node (lf 11745435815) (lf 900818891184865332) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 122054918258696) (lf 1630279) (lf 1630279)) (lf 8855504637150434525356) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 828759099802173576) (lf 1026943870007279712) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745551) (lf 9530114062) (lf 745551) (lf 745551)) (lf 9372026984762366017742)) (node (node (lf 9731956873) (lf 900827138058944536) (lf 9731956873) (lf 9731956873)) (node (lf 132503030849681) (lf 9298167905236374257692) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101255893) (lf 122058407919676) (lf 15101255893) (lf 15101255893)) (lf 16712114361)) (node (node (lf 85232590957989897477251082) (lf 878307492533633076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 9298185928430976794668) (lf 1531963) (lf 1531963)) (lf 69825364418591) (lf 9445881518900173848766)) (node (node (lf 53328528793625) (lf 1117019164512288870) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 1112511164489383968) (lf 12953575583) (lf 12953575583)) (lf 1108016365720846502) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3309935) (lf 4765048839) (lf 4765048839)) (node (lf 4094042157) (lf 9371846792941266337816) (lf 4094042157) (lf 4094042157)) (node (lf 1810637) (lf 122056126218266) (lf 1810637) (lf 1810637)) (lf 1007699)) (node (node (lf 14161240211) (lf 1035935127148740636) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 7084324435803647606824) (lf 417811) (lf 417811)) (node (lf 16711950537) (lf 122060555403356) (lf 16711950537) (lf 16711950537)) (lf 16846119099)) (node (node (lf 10478164998020239958042) (lf 1135014320964337722) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33539064504349) (lf 9371900862525073948744) (lf 33539064504349) (lf 33539064504349)) (lf 1843297) (lf 141304359002305)) (node (node (lf 106113677893777) (lf 1008892088102420508) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862469153) (lf 14764925020) (lf 70922862469153) (lf 70922862469153)) (lf 1621361843396739112) (lf 3309873))) (node (node (node (lf 84122371432583) (lf 3539325) (lf 84122371432583) (lf 84122371432583)) (node (lf 34637904994319) (lf 7822176177757792567324) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040845519) (lf 108862389141536) (lf 16040845519) (lf 16040845519)) (lf 8121131093)) (node (node (lf 10268893319) (lf 878307491728326696) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 9150485872852442087464) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 1062971565098647632) (lf 16846135515) (lf 16846135515)) (lf 139105067180221)) (node (node (lf 14832607389) (lf 1035937878545055816) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472891) (lf 9372062992111659581512) (lf 139101174472891) (lf 139101174472891)) (lf 17248821471) (lf 9482770506747171700960)) (node (node (lf 6778429481) (lf 131952670801960) (lf 6778429481) (lf 6778429481)) (node (lf 7121298999747529801888) (lf 78074452492296) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 68726792429613) (lf 3522881))) (node (node (node (lf 13758734493) (lf 109964250185800) (lf 13758734493) (lf 13758734493)) (node (lf 131403384938639) (lf 1080969474154692636) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804051) (lf 8781713116566119088160) (lf 14832804051) (lf 14832804051)) (lf 16443547829)) (node (node (lf 10268893321) (lf 1026927928967725100) (lf 10268893321) (lf 10268893321)) (node (lf 4362543145) (lf 9371981909726180720680) (lf 4362543145) (lf 4362543145)) (lf 139103053766869) (lf 9335178535360133824700)) (node (node (lf 122608365609119) (lf 131955758227542) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905906333) (lf 12013600776) (lf 139100905906333) (lf 139100905906333)) (lf 893029) (lf 3162383)) (node (node (lf 15503515811) (lf 131953878761530) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 891787498379329544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1957999) (lf 3342673)))) (node (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 828759099802173576) (lf 1135030261064368224) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695949) (lf 130851414065166) (lf 1695949) (lf 1695949)) (lf 9372026984762097385646)) (node (node (lf 97317584773263) (lf 131954482806808) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751766673) (lf 9150611967044938924060) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101255881) (lf 8781541995173441486908) (lf 15101255881) (lf 15101255881)) (lf 8523849851)) (node (node (lf 102814874558611) (lf 1026927929504596020) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819341499) (lf 9371846808334429126708) (lf 12819341499) (lf 12819341499)) (lf 105785658228184424395685918) (lf 70927023841345)) (node (node (lf 53330676293661) (lf 138554572824700) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325179) (lf 98418102501424) (lf 17114325179) (lf 17114325179)) (lf 8121016421) (lf 3293473))) (node (node (node (lf 13355786375) (lf 3539315) (lf 13355786375) (lf 13355786375)) (node (lf 12685025453) (lf 6420178592157042720796) (lf 12685025453) (lf 12685025453)) (node (lf 6376005711) (lf 891797393983979546) (lf 6376005711) (lf 6376005711)) (lf 2007267)) (node (node (lf 14295670937) (lf 1135014318951071772) (lf 14295670937) (lf 14295670937)) (node (lf 1466515) (lf 7379481348182792060968) (lf 1466515) (lf 1466515)) (node (lf 1117015867253227720) (lf 129757271130206) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 68727732019293)) (node (node (lf 1286299) (lf 963877535526600768) (lf 1286299) (lf 1286299)) (node (lf 68723570860061) (lf 9371954905720602493000) (lf 68723570860061) (lf 68723570860061)) (lf 70925010329681) (lf 141304358904033)) (node (node (lf 123708011454617) (lf 783713206245113886) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 16577708126) (lf 141300197744829) (lf 141300197744829)) (lf 8255283307) (lf 3506485))) (node (node (node (lf 110511187435657) (lf 3441023) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702695) (lf 1080956280014962716) (lf 11879702695) (lf 11879702695)) (node (lf 1513262256791076936) (lf 129753110380576) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8389566517)) (node (node (lf 10671546503) (lf 1008913530189774888) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 1080980470076440616) (lf 1466519) (lf 1466519)) (lf 14967070875) (lf 141304224719037)) (node (node (lf 52229017165851) (lf 1144024264971190283) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399599773) (lf 1080989269927690336) (lf 103916399599773) (lf 103916399599773)) (lf 15101304993) (lf 9482770504547611443392)) (node (node (lf 10773348923201055637508) (lf 1008900884195442732) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 9445602264933327044768) (lf 720650712538939400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13429788191944845590572) (lf 3227975))) (node (node (node (lf 13691617436) (lf 125357412974692) (lf 13691617436) (lf 13691617436)) (node (lf 35737416622121) (lf 8412616103305648078876) (lf 35737416622121) (lf 35737416622121)) (node (lf 2007253) (lf 120958090969136) (lf 2007253) (lf 2007253)) (lf 1040503)) (node (node (lf 10805780617) (lf 131954482970668) (lf 10805780617) (lf 10805780617)) (node (lf 8120639529) (lf 8265006130714777223212) (lf 8120639529) (lf 8120639529)) (lf 139103053717661) (lf 69827243663455)) (node (node (lf 122608365592719) (lf 131956428505099) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808193998979228) (lf 135798813491208) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16376439010) (lf 3293455)) (node (node (lf 8486285992611741450374) (lf 1116998270368809024) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093634) (lf 1152996279988125704) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13503516619794991923246) (lf 3539285))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 90119) (lf 90119)) (node (lf 401449) (lf 1117002668415320136) (lf 401449) (lf 401449)) (node (lf 1646665) (lf 6493974567954688507918) (lf 1646665) (lf 1646665)) (lf 132507192058063)) (node (node (lf 81605370723245044522893318) (lf 136352529252472) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1369129474381414440) (lf 9150539909450900865052) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12618104422856248672278) (lf 8117459201921619902512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2023655)) (node (node (lf 1515673) (lf 1008913530592428078) (lf 1515673) (lf 1515673)) (node (lf 16711622837) (lf 8265096202707324796972) (lf 16711622837) (lf 16711622837)) (lf 9298154428528259072156) (lf 141304358985951)) (node (node (lf 8191210140627843072142) (lf 1144037463741677664) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 98416626106394) (lf 4228341791) (lf 4228341791)) (lf 6913024071) (lf 3490073))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (node (lf 12550791331) (lf 131956831551590) (lf 12550791331) (lf 12550791331)) (node (lf 1794255) (lf 96767358402586) (lf 1794255) (lf 1794255)) (lf 141303419347121)) (node (node (lf 792721505079378056) (lf 878304192388087836) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 132503030800529) (lf 6420241643651337650206) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711868569) (lf 130855172161606) (lf 16711868569) (lf 16711868569)) (lf 17114833147)) (node (node (lf 981886983818403986) (lf 1144021519816441908) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9224227824150620029082) (lf 1080987068756918336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140202699579551) (lf 70926889590849)) (node (node (lf 10625756967207516225560) (lf 1026904287588679704) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738356162593) (lf 13289021510) (lf 35738356162593) (lf 35738356162593)) (lf 6912811049) (lf 3326245))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 1941677) (lf 1080950782456741916) (lf 1941677) (lf 1941677)) (node (lf 5302181903) (lf 96767761055776) (lf 5302181903) (lf 5302181903)) (lf 2056371)) (node (node (lf 116560313417874) (lf 900827138461597726) (lf 116560313417874) (lf 116560313417874)) (node (lf 1098981675520925874) (lf 9297996775047603634216) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1794139) (lf 990900775847329862) (lf 1794139) (lf 1794139)) (lf 68726792364093)) (node (node (lf 12684894365) (lf 1116999922857476160) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311917) (lf 9371972920119112007752) (lf 68723839311917) (lf 68723839311917)) (lf 70925010313249) (lf 141304224751809)) (node (node (lf 8265006124671624741008) (lf 1134993977180651550) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557105825) (lf 15972810803) (lf 106115557105825) (lf 106115557105825)) (lf 1941739) (lf 3473719))) (node (node (node (lf 900812294115631238) (lf 107212853870620) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131404458762415) (lf 8412490002516081475612) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 8707755003485306273824) (lf 14698602707) (lf 14698602707)) (lf 16712114405)) (node (node (lf 18143619768329) (lf 1116999921246863400) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023591) (lf 9298167911833444024360) (lf 2023591) (lf 2023591)) (lf 68725987057749) (lf 139104664527037)) (node (node (lf 86441664369572614550765582) (lf 1026937276360065108) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139101174472885) (lf 9371981942711529554020) (lf 139101174472885) (lf 139101174472885)) (lf 15504023779) (lf 3416479)) (node (node (lf 3154452519) (lf 1035923581471342638) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 108860778528776) (lf 1630403) (lf 1630403)) (lf 132507057627309) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3293533) (lf 548883) (lf 548883)) (node (lf 3825541129) (lf 1035944472192270420) (lf 3825541129) (lf 3825541129)) (node (lf 5436416009) (lf 96766553096206) (lf 5436416009) (lf 5436416009)) (lf 140203773485287)) (node (node (lf 927837190414786694) (lf 878294296514854936) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030849705) (lf 8412724189696705167388) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967038151) (lf 108864268189756) (lf 14967038151) (lf 14967038151)) (lf 8658034745)) (node (node (lf 1269787) (lf 1135014320159031342) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 8486529189186280128556) (lf 12416524441) (lf 12416524441)) (lf 53332690001951) (lf 140203773386943)) (node (node (lf 35736342749213) (lf 1135032463510175844) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341855) (lf 87966299349024) (lf 8523341855) (lf 8523341855)) (lf 131407143526599) (lf 3293467))) (node (node (node (lf 2617368583) (lf 3162479) (lf 2617368583) (lf 2617368583)) (node (lf 128655344107682) (lf 138554572406908) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925339) (lf 108861986488346) (lf 1925339) (lf 1925339)) (lf 140753663541424)) (node (node (lf 1269907) (lf 963877533110681628) (lf 1269907) (lf 1269907)) (node (lf 434227) (lf 8412580075608140677150) (lf 434227) (lf 434227)) (node (lf 16711852233) (lf 15838576720) (lf 16711852233) (lf 16711852233)) (lf 17114816747)) (node (node (lf 51129505521691) (lf 1008913531397734458) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026781) (lf 8412670170690432434248) (lf 35738222026781) (lf 35738222026781)) (lf 9371954918371161129118) (lf 141304359002361)) (node (node (lf 106113677910169) (lf 774704907478728732) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 2023504) (lf 70922862567457) (lf 70922862567457)) (lf 8120770601) (lf 3211569))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906349229) (lf 6862945485923151052828) (lf 15906349229) (lf 15906349229)) (node (lf 14966972615) (lf 8191147090228696973344) (lf 14966972615) (lf 14966972615)) (lf 2007157)) (node (node (lf 5838675991) (lf 1144021518340046878) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 8412616109902717845544) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 999920069864292432) (lf 6376087579) (lf 6376087579)) (lf 141304224768221)) (node (node (lf 1548445) (lf 963880284506996808) (lf 1548445) (lf 1548445)) (node (lf 68723570745373) (lf 1117024662405972040) (lf 68723570745373) (lf 68723570745373)) (lf 15101321437) (lf 141303956250817)) (node (node (lf 1859747) (lf 900812294115098664) (lf 1859747) (lf 1859747)) (node (lf 141300197695665) (lf 120958292295760) (lf 141300197695665) (lf 141300197695665)) (lf 2056427) (lf 3522875))) (node (node (node (lf 221195) (lf 107214464483380) (lf 221195) (lf 221195)) (node (lf 12819226767) (lf 9150422815860589019164) (lf 12819226767) (lf 12819226767)) (node (lf 1531287651155091538) (lf 1153009474127659040) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980549845)) (node (node (lf 10330428900450345598984) (lf 878304193461829676) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639465) (lf 1080990365681238056) (lf 3825639465) (lf 3825639465)) (lf 12839492374438441861204) (lf 9445872513900345131196)) (node (node (lf 122606352326807) (lf 1008923977362178134) (lf 122606352326807) (lf 122606352326807)) (node (lf 103915996946589) (lf 806232303356608520) (lf 103915996946589) (lf 103915996946589)) (lf 8634112179769926238370) (lf 3178761)) (node (node (lf 11342766215) (lf 1008905282241953844) (lf 11342766215) (lf 11342766215)) (node (lf 56630687899719) (lf 129751499767816) (lf 56630687899719) (lf 56630687899719)) (lf 9298240007368015970476) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 101166882300070) (lf 1035951069262037088) (lf 101166882300070) (lf 101166882300070)) (node (lf 876623) (lf 120955809267726) (lf 876623) (lf 876623)) (lf 9372026984762366017710)) (node (node (lf 10805715087) (lf 1008913529116033048) (lf 10805715087) (lf 10805715087)) (node (lf 106114751766697) (lf 9371954881531346681884) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150857) (lf 129754989428796) (lf 14430150857) (lf 14430150857)) (lf 17249018041)) (node (node (lf 85232590957988797898440714) (lf 900827139937992756) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34638710399003) (lf 9150620983040286703660) (lf 34638710399003) (lf 34638710399003)) (lf 105785658228184424664186958) (lf 2105473)) (node (node (lf 53330676293663) (lf 1135033563021803622) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 12013928496) (lf 17114341567) (lf 17114341567)) (lf 1108012517094375590) (lf 3178785))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 7315267629) (lf 1080989265095852056) (lf 7315267629) (lf 7315267629)) (node (lf 1941709) (lf 129752707727386) (lf 1941709) (lf 1941709)) (lf 111830139851395718072385586)) (node (node (lf 12147957907) (lf 131951864864796) (lf 12147957907) (lf 12147957907)) (node (lf 1482931) (lf 7379472340983537303592) (lf 1482931) (lf 1482931)) (node (lf 15101141145) (lf 129757136912476) (lf 15101141145) (lf 15101141145)) (lf 9372081034554964132026)) (node (node (lf 10805813403) (lf 1144021520219095098) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860085) (lf 9371909869724328706120) (lf 68723570860085) (lf 68723570860085)) (lf 53332690051153) (lf 141304358969585)) (node (node (lf 123705863938193) (lf 1026906486611935260) (lf 123705863938193) (lf 123705863938193)) (node (lf 96718788228421268288241712) (lf 16577691740) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1621361843262521384) (lf 3326257))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026184060943) (lf 7895963154052764991516) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972559) (lf 10738073632) (lf 14966972559) (lf 14966972559)) (lf 8121131061)) (node (node (lf 14429659287) (lf 900827139132686376) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 9298059825442386935848) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 1153043558988234832) (lf 14832853147) (lf 14832853147)) (lf 139105067049149)) (node (node (lf 1302559) (lf 131954818703432) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 9372081006510169096264) (lf 103916399665325) (lf 103916399665325)) (lf 15101321377) (lf 9482770506747171700928)) (node (node (lf 6778429485) (lf 1116985076229275688) (lf 6778429485) (lf 6778429485)) (node (lf 9445602264933595545776) (lf 84671522357256) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1639378441399517284) (lf 3547567))) (node (node (node (lf 11544002704) (lf 116561319952468) (lf 11544002704) (lf 11544002704)) (node (lf 131404458745999) (lf 9298023790048298139676) (lf 131404458745999) (lf 131404458745999)) (node (lf 1745107) (lf 103365904662576) (lf 1745107) (lf 1745107)) (lf 16443416757)) (node (node (lf 1253527) (lf 1035935128222482476) (lf 1253527) (lf 1253527)) (node (lf 4362543129) (lf 1117024660258488360) (lf 4362543129) (lf 4362543129)) (lf 139103322218709) (lf 9445872510601273245884)) (node (node (lf 122606218076311) (lf 1135024766928781398) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697964) (lf 9127780360) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 958565) (lf 3211535)) (node (node (lf 11745419399) (lf 1026926277821235264) (lf 11745419399) (lf 11745419399)) (node (lf 98531217785703672605851654) (lf 990866690986868744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438324271) (lf 3375445)))) (node (node (node (node (lf 106663500726406) (lf 3440993) (lf 106663500726406) (lf 106663500726406)) (node (lf 101166882300040) (lf 131956697333860) (lf 101166882300040) (lf 101166882300040)) (node (lf 1679555) (lf 140747018862606) (lf 1679555) (lf 1679555)) (lf 9372022478413690945710)) (node (node (lf 10805715081) (lf 1116999920173121560) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607917) (lf 9298185919634883772444) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950551) (lf 13288210502) (lf 16711950551) (lf 16711950551)) (lf 8389615723)) (node (node (lf 102815008776339) (lf 1035935128759353396) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107355) (lf 9371846811632964010042) (lf 12685107355) (lf 12685107355)) (lf 140202833862875) (lf 70927023808609)) (node (node (lf 53330676293657) (lf 139654084452478) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 12617932860) (lf 12819226783) (lf 12819226783)) (lf 6913040457) (lf 3326241))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 1450157) (lf 7084261378811794538524) (lf 1450157) (lf 1450157)) (node (lf 7449747535) (lf 990876586591518746) (lf 7449747535) (lf 7449747535)) (lf 2007251)) (node (node (lf 14295670941) (lf 1144021518205829148) (lf 14295670941) (lf 14295670941)) (node (lf 1482805) (lf 7084360464600666636328) (lf 1482805) (lf 1482805)) (node (lf 1008923978503880856) (lf 130856782774366) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70926889492573)) (node (node (lf 12684861595) (lf 1008913531800387648) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977645) (lf 8486529204579442917448) (lf 35738221977645) (lf 35738221977645)) (lf 53332689952801) (lf 141304358904001)) (node (node (lf 123708011454609) (lf 810734804009386014) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 15838576691) (lf 106115691323553) (lf 106115691323553)) (lf 7449960547) (lf 3522869))) (node (node (node (lf 110512261177481) (lf 3506559) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819243183) (lf 9150341751067296202780) (lf 12819243183) (lf 12819243183)) (node (lf 184723389923400) (lf 130852622024736) (lf 184723389923400) (lf 184723389923400)) (lf 7852564565)) (node (node (lf 14429708439) (lf 1026927928699289640) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 9298113868637915480104) (lf 1564839) (lf 1564839)) (lf 14698569883) (lf 141304224653533)) (node (node (lf 18144022421519) (lf 1144024264971190339) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 9298185957018279116896) (lf 139100906021037) (lf 139100906021037)) (lf 141302345474209) (lf 9482761497348356702400)) (node (node (lf 10773348927599102148612) (lf 1026915282704957484) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 9445602263833815416992) (lf 96766150443016) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1639378441399468076) (lf 3293511))) (node (node (node (lf 1171471) (lf 126456924602470) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 9150485866255372320796) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443482325) (lf 122057602613296) (lf 16443482325) (lf 16443482325)) (lf 974951)) (node (node (lf 12416458905) (lf 1116999921515298860) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 8412616112101741101100) (lf 8120639513) (lf 8120639513)) (lf 9298167940976811344076) (lf 115457138711704186634747998)) (node (node (lf 7010483411371519295630) (lf 131956428505155) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 990890333439754248) (lf 4362592315) (lf 4362592315)) (lf 134156258156770) (lf 3326223)) (node (node (lf 1384489) (lf 1135012668878323776) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 8707854069482969071624) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13503584176538449985582) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p22922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x366a712c5750bbd388e1e68e1e9c431ab41174e1f8072387a68ec09f1a39387e01d82ea9c3b028c68e4e1b8b7617fa3b9c7d10ee53866204845e9c2f102c22f4e158416343a709c5cb04c608aa708c6c709e520ee167863710761f0a13ac04104ea023a707c30301813836269864c8f930b3c3eb87c88f17213c3c54e0b86120f526e9c5cd1ba53826175804104d6024a69dc1a9101734ec4054e0787d210c2702cc930d7e326a672c2b919c9380e49f894b0e3e251a700c6b10e2537fe36385da84df09bc1754dfd806e018a193c2b907360c9a6fdc39507aa0b5c0c14ce384e6338a406c4db094614a220ac417082a1b1c4064df9840e07726fbc54709e537d615c83269be709cc2e5822a9be30afc0624def87560a126ecc1451bb137b62e5822c8f6f1f443db4dbb8a9e36ea406c80d0bb537ae2ba8a5a9bd304f405780c69bcf36fc3f6482782f23692029c827109e1fb2028c05300020142401c847100537961f585cd0861378e2e785cd0c99378600a82289bbf09cc6de4ddd812a1ea23cfc7d10f3d376e1d581a49bb304040e1483986020f523fcc8390ff1375e0b581391a3d347621a8d1c9bab03940614dd3839e08c26e8c6ad0461373e2188dcd87d619326e3c1391b8e01e26e5c30b07a9372618483d69b8f10840924dc589ba04a26e1c4411825370601b8dc08f3720cc3cd4dc1812a023a6dfc84f101536f62e5861a9b7711ec28048298b9608c400e8430901b20a440684f29b73172c2184db789a21c2c2a8852e9b6b00dc04a808c9b6704cc2794db1881e118a6d7c20d050d36b605786f69b5700dc04d808c9b530c546d3c5cb046136960578da389ba04926d0c435012e34726cfc4631b3b0a1c6ccc7b50fe5365e34486850a65364e210841d1b071a2434285289aff107c20e841110451b766bf8d930dba10f42208d970a92366421a8d829b3709a40474d998a6a108420e848f0a5636640b9843518b1366621a8c169b2f35fc36e8435197535fe36e843d09ca35fc6c14d938dba10ec6c985431951364e21d8d929b2b08140274d8781860d9406246dd8dba361c21d843f088214d4210841d1826329c385852f02e631542a28d93886a32823c6c8330f193606312861a8dbb10d46c3848f1b0e14d4210841d0a5614a4385843f08823602368c6d10dba19326c8c0af0185203e298880e9b1f0f0c1e882ea9b1b107c6c5c2bd0576007a6c3c4351b0d36263af860d0eb1361e21e843b1946110460c8043087e32fc20e8cb50a8a316c04b8d8584e6023a6bfc43b088214d4210841d0a86151460f8ca91afe31826c1ccc10a8632d23dac81b0f69360665c8c1d0a8a05cc62f4d7f891e05cc2954d7d886e01f2684c4331a1135ee0b6817105d520ae2a284628a63206c415452d8a62109c2964d798c16180c2184d2d8d0a0e7469647138d0a1c4a1afc35f0d5a1bba6bbc31104391dd63ba884d0edd352616b82d303111fa63f4841a8ee320fc3b848579a92215a6bac84f104d35ce33486989ae30e5c39f83dc86370ac4088831a9adf0ac418d4d6d85ae0b4c0bf4d6b90b2215a34cc68306221a626b4c4cf02ca044a6b3c1b507b535963ee883f0ef1358e2308d61902621343f547d58faa1f5c42a4d5f820a01923e5c8590f951eee0f885968ecf1d9c3dd82c09abb034423284889ab71a0c34c4d298d0634a26acc48f0a55355e23a864c9aab19b42f086ec9aa71a0c1888d289aa30e8430c47ff817a14023dfcd490ffd1dae3b587be85830abc1604d4f9086353642987f89a9735040764d318d0e34c26a4c8591081351e2f286f29a8b1f4c422c8471089350e33686f09a831da44244d3f8d4e1bba170cd2f1085061623d80c68303060417081849a7b0a843184d3b909e1e6269cc76b0fa934ae69580ee8f0b211c3c24d378d06199c69882d50d3134d6341866b060e1a6241cc8530f051db63b688390c6d34ce69787829a63159c2cb4d2f90a61eea696c6b30e251f063b687c1059d34ae3c288470fa534a633286988f0f038c17547698ed21e1a693c2b90d0a1acc32642c7856e0b1a692cc810d7e31f2691c10500d13486350831985620c62561c8590ffd2afe35387108def135c09246f38dee18ec3794a5194a22afc19a8ac28b0319bc37a457b8d0e07d42b6859487bf15ec31e858087b70f7c16983da9a3f02bc0924d1d829a01e268dc6730af11d063a083970e253466187821c879f051403c43c1879e0f041754823891e0ffa3b2c7651045345e16f83d68f5310d40a8807884b7096c16787a9108e1f12200c3e7080120de184830f038d1eae41b87aa9a2b0af406c8ce6843f07c42cc421984320b5410f4d1383f2159c2ca4d11811a023c033806501be0e7c1878ce69a1f103467f4d0d84c61862406c8331019342e010820b009d34262e384309a0f091c2f64d0581fa03023d2c81b0f49340e12b80829a0313742184cff8056013a041c06d010533f6033806519f70c3c10b4cf986160f7241dc85310751f6642687d899ef0b3c3dc88590f8133d6018808299d30e8c3538ce899e721343ba4789909a1e22678c78b109e1dda677c5750bb133b6273865b0d9533ae232848699d31a1429287330e25339e34381f105d533961ce86b3064d338e22c809299c307e42cd4cdf96da168457b4cdd8b3e2d3a66dc1f10b29336624980d70989) (ReplayFast.packedGroup 6 0x1a446a2cd4507713cc6220845f0efe020a797c5c10bdd3cb62688455086136460808d909e5710fc22f441b87c2106a794c77f19e93c9e29b845a9e4b3c244234f0b8ab63c2a791c5b90d7217ba3b7c1390edd3b6676c8d1e9e4310bc2f6413b82763c7e26b8500876f35141db4f1d82a201f278dc4dd1cbb04f468f476f82d6070a2f9ce5d0edd170e2f985ed0d52170a78cc45702e6023278bc54502b21104789845c8eff1dfc3fa4f1581460f3a789c7eb19e603fa788c15901013c3e2a2845c8f4f1e9c416441b9bbe16ec20d4f0d8042385442687738ee61fd26f8c70b0a5900463d1801103be02a46f84f0b8dbe13fa784c7dd0fdd14ae22b852a9e0f13343f04f059d2e1932781ccf30f593c063da82869dff13740c34efd8cea0b1a77dc1dd1df3002c0274e79812a39e277bc6ad1be93bd621b8e789de3026411f8ef09de705ec0464ef184c201ec0478423002a08aa777c5670c99173e26d85ce8f8f14c43e347c98f92212a513c589144d3bb601884470101106e3ee841a9bab11ac6ea4eeb830e0b5c0698e229b7713440a88dba9dd3146424083fe9dcf095c04248518822114c01e840110a20ffa772c03d07ce10444114d03889a340a2e4c5c90a9e3b72771c25719ea1de43ee8dde9dc315ac2024edf891e16542024edd8a0a140433786a90c99183e268848f0a9e101430785289db71acc1ce87109db30e6c0934ed781423b56126807a9d63058c29d8eb09da71dbc3ec8dde9ccb3994753877f1021173e2e784309da320d43be4ecf82b203fa766c23f00f93b2e0508ec9847e01ea763c54f09fd3b162dd85d89d5704347554dcf8c4e17ba369c4d10866153c280850508f211d43698e8f1b9d34262688d0884df09ac1374ec382f605f41754ec188d6399629d8e649d7f02bc0934ebd81ca068a75dc0a91ba91f3e3e786369d73082c0284eb7899e044a75ac57b0809201e232848708de20066a6880089971f244038487105e132c2784eb3899a05643c68112820f041c07b82ea9d070f9c7414eb19d4e3abe0d18ead8f361dea755c0f505d53aa602382ea9d4f112c0b180808917122c234447f88fe141a752c5c11a010136012804c9d47172c6804e9f886e3a7a750c097079d3a7e123807c8adf073c2b74e9d8612085a74dc25d04553a66225816501093a5e060867701853a5635683269b5705cc22b8daa9d27026c01b8d8588b23612748c47b01913a3e2e285c38b861932711c0c11c46030a746c1cf0af93a2e1fb82510b06186252fc5a914bd20563f088149d13138419281269d0f09042f64e7d889639f2742c219139d3a0e2e08e0c9acb0fdc6b28cf49d03171c120822a9cff042c0e44e078dca1b4c26a8e070c9939f60b280809cf710dc04f8e79848e01ea73bc4591b6939d643180629ce71b643264ddf888a377a738c5670b2939be20e84290bd939b612882829cd7023401f82ea9cd3170431185ec9c77113471d4e678212018a08bc4cd022d399626484f09cc70e646fa4e618d6a0c9a72fc0d901ba007a72eccf301011e363c6877b0101396e35f85de9cb3028c71f4e578026019272ac09f079d394e11f8e129ca3040406445b38aea16ca680c4551a01393e0418e4d8efa1ed41414e4b807a007a724c48f07f9391e18282c69c8b107403c4e43821201aa720ce1f00c538fe11f80769c7b051403b4e3b804a340a71cc5750bb90fe630f852d0b0612041fc4e3788a6010c12880929c6b133408a4e338f9e2182718c5db1c5f10642794e178f12133470b81129c5b1f0c42e4e238cee0b1a70cc789099a045c70bc00f0f89377e2c483f69b6f0efc71140ff804a0202079c0f301fe0baa6bfc45107fd35a622980431b09357622980430125356612b8cf49a23059441e8ceb8012020266ec019018133662dd82570bfd218e108821305d5216622980430119214e22784d11ab1214601b8d10909f1a2466c484d88763862423c43b1c2d20fe3408d5c907b01bc6b44823889e208a243c681090d20be3408cea8d2319ec34844898d021222381c67d0e051bfe33e86fe8e0319f438043f987c20fe208cc06f0231045e0378116822b01bc08a43f387c20fca1fbc3e107ed20862ce8cdc822701bc089408580da0212043c06d010d0206036808087eb0f841fa481b88b2377a3ebc03d1afd1f4622a8db68f9f1f5c3e747c3908e1f0a3d3c7d10f4d1e463e887908eff1f443bf47e1909e1f82008c84f00211e8e42787a2900b208440247fb90421fea3c9c8210f25204e42988508f2b21643ca47e79036218a3eec83f0fb91f1642687c48ec321343b047e5909a20ba3f1c84d102518de41e863688371f9420d47e18fc6106a3e3c7e708351f163f0841a859f1f1c16747c38f8a0b3a3b1c7c3059d00463b180108ec31d840084cf5888e01b467a47bb8d0e1eea55fc685157d1d0634287409a271a1c689421f8d0e087a202c3e708090ff61f383fc8e231a14388446987d211a238ac6850e29165e343859699c31a1c670459b8d0e166a2c9c6870b25336e3438cda8b2b1a1c2ca45998d0e1662201c3e708050ffe1f383fe8adf0fac2b744938d12124a13ac45904e920ce3a18d52906317fc28d8831102f20cc40b42238032088c0934e2b807a03f420880649c1b114421844d589aa3832714c44f1ab120d640d88349c4f1bec2ff4d9b88b2)) (q (ReplayFast.packedGroup 6 0x118c3f58cf30102083c1d989db1355083e4e18c1b004a32bc220853508c61fac67980810fde1dc475c80cd01ca055c041838b006a09ec5e18bbf136231744ed89cf0382080c10783d3059e18a43d585f504b1276e0518c5c9363064c0c68a71055226c24e1c099006a26ae10589ce8bff1df441a85fe9353008470a49a78b2616643228dd31bca0b7c26e8df48c0f00f420045b58ace164a01ac29b054e01dc01a814518b910e620783f38882009422f83b78ee6013a01ac29b051e0a9c0ff8caf006a2fbc1db8c1b0882103c22f87eb19e603fc03b83b382b20eca1dbc07b00ee107421a808f012232dc011804302ae329420588470fda1fbc3c58771009e000c09e8faf186d087e20e807a806b32bc14d828f054e00d401e821f1e8a306c1db853f07e33b9465e43b788c21fb43c5807700f6108c21a8cb7025608b418a825b076704f461b425b899a056408a421f8872110412d403587be32bc152829b051e0a9c13d8bc3177e3294204843b043e17d43128cc50a92118c3f987eb0eca33cc3ec80350b06181c1fb80230062096e0478c1a806b00d450289db1406075c2ce89ed1a6a281a01ac1ff00c200d42da85b70b1a096c69a84b513de075c4ee425b943627a44fe89ab093a0e041d981931426033c1f8808104b500d634780350b3a28544fb89a70e4e1c840c98a23144a33a44e1403587e60fdc4f389f91352033c01880350702096a10fccaf194a10246618629043e16244f389f9140a27841c080611352067c17b8a17096a1d2439e84a9145228ac5168a0f068e0eda687c02b081a3b4c68747d78fae32f27e5c14b049201da7e4c435028601e27e3c00902253f161218fc3829601da7e0c1331bb520c6046808f02ae09444184fbf88a61fcc3f588350fc6146c28b81570902024c20282510b0618027dec6f90c013eee29b8fb9887a118236ec45f0dba118a790c4211e413ede21f84609f6b0c7c1164fb390ba1c0a745c03119e61f6474580829de3026403d841d1de13ec61d582869f5f133409781129c2304cc29d84c91c213eb602985d89dd313243f18cf30a763a9c0b180231dd13eae01583f69f5302340e3803f0082363a7d3c0971f4b05cc42c4f0b89a210cc7854fa385e203aa239c0d1105d03c6273865b08e503a607882cb01d11bfe34e86fe9d530bcc3484045808a3aa2183c66b060e0b1a78fc1431e3d3e6e172821c9ca3134422785289b930a8c6e44a7394e60524338866f1ca129ce0a88a729f2b00640624a739f363e5433886e50cde1b6c37480c9086a140426884d714e53e7e232846e94e7325c62e8cbd186e3e7c1d7854102ba29cc521839506153e86148822a9f3719c433784fb1f360322706c3e71c193e6e27d8f950ce21b94337866d0db61ba433281bb020a3e6c64b8bef075e12dc6578fa31f3e3e827d1c3db05460aa40704fa1881e29c27cfc12d1bd230da7cec04308a60ffa403c0d1100d0c2e18583d89f3706ec62e4f99853a0f6a1fac44707e93e5e220845c9f2b1b9436d8cc49f27059407f46eb8dd61ba42bc4f918caa1a427c7c4f70cde1bb238ac52507461c524fdc575183527d621a815500f927c64f889fb065627d22f9c0250be6013a0c2c2b7057a06127c6c50f100d3e2e672861e9f13090c6484f87856e0af406340db8202036a138c26d04e20baa7c2c6e30a053e0e1038aea9f03306c65e8c371a231e24679844b1a213dfe3108f2e81b7052406d4f7d8d121a0c26040db9b42036a7b8c58f0809134e34e8f430d96204c42d40dd88f2135206dc4d109ae036c215847b0a061b8c36d8e6109a6062416e82e901ba03647b84f7b8a1a20ba269c2e3073e134a7bcc44101092b3e2ba8ace9eef3ddc5f4840d193d3dde204840f17cd0fee6568165182903861fd80e09eeb10ec22f4f738d0e1a1430a4cf1804a013a06dc0db107b11ec28147359d3213d6678883c89a7369c6e982bb09a9036e0e2842f084e13d436d87470e6a1d2c30a80db09810fee1fd8af70b5a2da21fdc5af0b522baa070cad3168216ac5a740db8d0e134c268842b07f60b7407080db1ee313540e7801e87f7124c1fd84c49edf16ec21f87c49b031c2c6c04f6d82ae120428e4f6b8086208a7b4cceb02253d9e264843d0fc13d9622080fe8a1300c41fb45038a0610842844f6386460c943884f618df6146a1fac03107e93d7e1238e758b8e08ba1e6c561079607221dfc0fd077e0f1c1e68e231c3e02b473a4f5d886e01e2081c1030586030273ac0a51ce93d6e2118421063e049c00c822e9eb300ac1fa42258026135c0a18431024e089403e4e459c8a37027abc0af063e049a76bc4371dad3d5622c8dc09ea718240fc85949ea307b410b4f4f819e0bc407587810f062b0c69784870c660b020f9c01f1b1607cc1754f4d819a065407746a98d521aac2184277871a1c020b8c27702e20242399c6a70e661bb26b7c6a51add3d2e1c88df49e93196c27686ca9e8f010c7a2c453011d3d0e34e87009e83196c17b834305813cfe62c86bf18b93cf601e83ff0942019255fc7310742183455f4d418caa03ac6a086909e7719c43568df505a60b1a79cc71d1e6f0e141dc4b4b8c0a1c525a1c38307710ede32a8721076e1a4259fc0cd01d52b4659f8ad515a216745674b3f968616ac2d28b3e96872d2c2d08b429e6b0e0c799c72705f2) (q (ReplayFast.packedGroup 6 0x285c12885cb044608c41918325034e013c22a8f2d1bca0fa43268a7308fd013e62e8cbd0a7e013a0d3c3f1006a32043ce87b5040e3ec2027cc5d034a069c02780e5015e388c16b8186943732bc4f38269086a23040a183f2918332bc4f382691182284e3b18c969183284c0138bef195e279c1348d1d18ba27b460d8c3702b210d41f889ef006a320409685cb11823cb465e8f810a7e1e5c6ed48c1914221a403888c09427009c5f78caf13ce09a468e8c5d13da306c61b8159086a0fc44f780351902060422a84d11426285c12885cb1b7220a400d801d073608ac0bf824305ae034c0a88e22942f021478182849427134421a83b50756331464b86e30aa2055428249ed93de009c3e88bee93cf009c5f784410876306c4f68ca484d332dc01a82690c611cb6361872c84d3279c62e802717de027c1f88caf006a32045e08bc504d21fcc3da85610212284c0a281c89427027c1d283d107860a1c0ff8e4093cf32bc1f889ef004e2fbc01a8c8107a615143f687f30fd61fd46df878b0f6a33cc3cf8a13186e285c7e08c9713ce306c7aa8251040e0a0a4f3c08504a2172c4f34a1782ae27bc657854507a61fb46df878b0fea1e7c5098c37004e2fbc73b8c1b02c63c6c65e4a13804e2fbc01a8c81099a04bc278846b1426055c0ac8e771835284e0978fc11f5e068c64b80a901ca1f5e0a780c287e327bc0138bef07e2306c3e8c2731ea90fc611989ef195e009c5f78035190211041f882510b9608b418a8235192e27d45098fb5196e317461b83d3025e1fb43c5825a87e332bc22089ef004e2fbc01a87d70f5a1ed467987f319ea0214652815707e218c465b8d1d0fa231740b18cbc84d30fc4134845e8faf08cc0138bef0fae317404f8e3c8faf009c5f78caf088208cc50b89f5196e0f4c3f58a0f19e632940a7808500fa058c3eb4a17806a32045038c969427027c7e14a0f9e522132504c28305ea0a121f8c02717de3eec1f84a07846a37ba501c14300f91ba6374864c940304fc7ab49fd843229324fcc043003d27a609e807893cf090c7da49e1846a3ec24d5ce3b04ae393241bc44b1f25009e0138c1b006a320465782050ecf008421c476382aa10d41f9c24300f90f4e2a28460859f10b430f404f992e317409689e0804f00d4013804f059e0f4a027c097009e3172167c035190208140138caf0096102c742404f859e10d401080351902081465783f3194a00ac205804f0ee21fbc231853f1b7632f21f9c2cf006a18c42ad8caf00860f9c0138823197a10f429f845307fe12342408401059e1d8c3b3851902ae0fca3b3ccaf087a358a3b1c43517822f1426384cf086230dc2b581431db90fce01a8762859f009c01080351902081465b82cf18ba32bc2a283b7194a0f9c229804308020ffc24083f30fd61f8c4118cbd099210f428c81570ec7279c04943f387ce32bc7dd882319790f4e6528453008627a47a343b78056102c1db42cf996e009c01080351902081404b82cf197a13246578537087a3eec3f587ef0fc61dc41d88ca50056102c02743b188a6010c42c83ff02ae120428c42cf812e3204102804b1f4a3c640b98ca500820b3c2058cae859f273c10a830f106e0c242ac82cf0381009e0108035190208142038027195e0f4c60d83b107e632f43d48cb70a8a31747d28f19194a008c1dbc3b7108d0fce20383d318360ec429b89aa87a700d46408021040a0fca1d8c09718ba14fc2a28cbd196e0e9e21a8dba805316744eb4027880e008401a8c81040a2f0c5df8029195e118c3f687ef0f161dc40278023001200940158c1b194a114c04b8c5d004e08cc11a8c97029e18ac03e8273086a3d6c0498cb7186e055c7d74029880e008401a8c81040a32bc23187ef0ee2013c012802b183632941e98f46804f008410284630fda1fcc3f787a30f6a1dc41438fb1009e0ec41d3800b004e00a40ec81dd0ec619843b349ef806a18aa4f6c0950086114c01a8f47082227a620089e78c1218aa1e9c2730c55083e02187f31f7e20d420c85fa806b083c657803507a526b62278e488bff17fc04146dd891e39421e9c40f17dd0ece0528e42806b083c2038caf006a0284033803d04d31024652420f995e09a4107845e84d310fc220843b1986306c652826901323d1a107ccaf135a083c5f787eb19e631743d5823f18360f4c22083b301fd083e050820f196e10d4764420f935a31744f38c970dba083c657882b0a8a1fac3fa87d90f3e1eac60d844113de330c4f6850913d127be05080350c4a394c6628015075e018c07281a893db16244f4c411194926b60a289ac936f108c11749af9bce13ca4d6c0a30dba00d44d683df136e074c11f89ae93cf32bc124814f07a51b760958caf047e0f4e03b807d0146026436e8c5d183611041e949e19b5a30da4eec42d003d276e0828dfc8f5708fc778420f995e1eac62e820f0132306c220845f07a7026460d87eb19e60f4a4e1c3e71ed526c6016815f0101083e3d58c5d041e32bc500854513571ea465b47ab806a028c4e78e4304162fba1e9c0a117de009407f8ea702ae05641d98cbd1b4a30da167ccc50296053464b86f3196e1b0c504425989ee031a107c535195e118c3f587d9041e2fbc01a80a100ce01ac4e78023006e00f460d8ca508820fdc2d284b9140d083e29a8caf006a270c60d8441004a) (ReplayFast.packedGroup 6 0xbaa710ce211ee1154e12085ee829313440a48552980b05746025039885e141a81bc1cd046140d6057813701813c160e780d31e0940ce0ac8faea0631b34326437989e60c5435c837884cf0c1c062426584ca099a817c45702f20232686c5cb1a19099e13382eaa05b08f47da5021856e4082815c70b1b7b098c6de4fb5940210bc7da50299ad61c0a130c5fd106a1fcc795409d813a09847aa500b82d638a22b7c58f0add13be26484ee907b04040a4847b201620f23aec6830d0a1d726fbc6bf1bed19f633e867f0bf539b60ff8e6c9beb14ec6fa4d7783da35da7c2c1531f0920ee1bf883a907b157441e5027820215740a48503038a173406441a9876a06a26f8c5551be14096336857e8bfb10fc2fe5023820a11ec262502186020baa7dcc4491f71407e0a280c0a03b115c0b980928bfb16ec2fe501b80a6116a80cc6890d0a14b2804c2392011405e04b8d84a02b025c1398f54a027150c231501182e609cc6ae43c58d8e04c42794147828e0f1416181c909520322749ce930c55403e02985dea01b0e4c1eb44c38d06130a805c9e70191402636385dea00f0eb463741a182ba068269dc53b1c2204cc69d41a1825a0682802c5bb088a1f82801c75307b540063cd87b2816311dc0584f819eb630a277cc15d099e146a245c591080902c6058848a8aa313442a8481b88b209cc40d8f81012515462a8850083b33be40ec4fff84723ec22afc3e70abd38de71b8fc089ab11ec2ad84d50a013fc60378ff09ffb010c24784049ff708e47fcc6c70b76176a7fbc2390d8e38c60998e308abf157c7964ebf827a3afa7fac46510753fce12184289b5300640548da89fe313347b74fef872a0da41ea40b38166007a7f6c095143e1f443154def857a0adc0624c8b8a8a322a08fc70b023d10a60a78076823f15543ae40f5827e049a071c0d305d5036611c8dee815b03d405680e28117023c212842908ae007c118808b01b2047a7f5c15d1fcd3fa601b83e7012a362c42842e185c22302293c5270eb138de14281571c6d3f9e0968dda9bff08e46ff4fe582ba04bc18a8e349b5336a408c4d57899a355a7f1c3e70086362a7f0c3b51faa396a6f3c533094214ba0d3cde9027a10d426b89ed034e379a6b1cfd50bbd355e09784f081bb03742ad86cf0db6355c6b14fdf88f6379a501c43514053f7603784cd07a63dbc3f54fdb8a9e10d426881550a013f661e98e170fd53f5e0ae84cf0a313f567e982869eb7090c0a08f5b00f93f4e6ba87ae9fa302bc09e80c281bb10d40a1855b01b93ee60378fb89f9f0e541ea411f8736047c0c14fcd827a28b27d6cfad1ed5202e099853b1c22202c6ed4f13886a3c4a26ac0dd0db6135206ec50501ba140a7e5c5471de70ebc0d2403f807e3bca7e1c3e7082621d2743c421085e17ba6fec0fd1bf905ee2e38e8681ef00fc0bd8491015a03dc0714fbf8d0e1012793c41d1e4d3ee626787c49f5713342648c409f4b133c0ae81149f270af415c81269f03055c37c851a9ee308bc731822a9ed714fc7dc4f618fda3eea7abc48d0c993d5622b817301213d1631d86450af939ae6bd8e6a855b1a2406f82ea85570aac156830904353cf62e38e8d045d389e2248e269e7719b42be4ed3882e3b4a364c71d0d913ace0978eb29c3301bc70c4e1780de385a4f7c19313dd089621a82249a830bfc6a04b3f85e22cfa79ac6511e693b7e2088f3c8c1f113c76f455f889e183a12dc12f04b5036e2af80da86170e54185404f812e013a37bc3850ded3cce0518fca8a13111c284432387120c8a794c4511ee1391604a8e449e3b0d6c79d4d6f871235ba0b8c45902e1122e26c848a93db10d478e45cd86ce27b22b7c5cd0add3c9e21485ee9e3f101c7954f1389ae3832778c44f07ce3422774c39304f13b8e26485189da7132429b85f71f763b1e6b0851a8a7314e47b04eb98cea15e2411c3e710450ac61318fb4822f0ad415881169aa3354430a41df8416077a2a9c5530a013aa62088d229d17150c2304e858876102c7d54e7789a23b1a730c23d063a097c1144e5180623b8a726c58916c1392622784309c8708fc05080769c7b02dc00f4e33887a3c9a70ac0251d4d37d626484f29b9b0fa46e64de7886a054405784d71bd2030c2838dd78ce2391a6cdc0991b35209e09e88268837008410283b6881b103420d4dd389ba375a423c7710fde211a6e3c53f08c536ee2e3822a9b5b112c774476784161d9a6d2c4411e263c3a6b1c4351e3d04860908e609a5708cc1154bc388823c3a5dfc44b010129ce2048dde94e310346ef430b835e0c2a30ec3890d4a0c6471987008c2f18742148616945b02bc09146c98d3a1b2479c4a2b8d421b2a512c6610581288e287847294370bfc7c849ef819a0bdc6958b428fab197416046c98faa1b224f6c30113cf19c416348c18cae3aa237bc71d0bff1a7438145c9889a17fa23fc77f1d310fc63288f32864b1b8c28243238d4a1c0a016c02d005e1f0a134c4471d15069e1b8850682d321ec00f404f82d204e46e38079002610740464035861e0baa013c9ed183632bc4f3826913de009c5f78bc1178a347421a8c5d1182135c0a1803502ae058c37b8cbd003602d42e48d00806b32bc4f38269086a009c5f788c1028601f403c84d71a3a31744f68c1b07e227bc01a8c8117822f1450d8c970756)))) (q (q (ReplayFast.packedGroup 6 0x2adc565838d0bf213a432884d3869e134a4dac9b514222a2428a8a96942314442878a8c936b290c520850d149526ce4dc89b509ce26ca4dcc9b9142213a450e4a65880a104a531ca6514d2139c5314863894a1004249421383de084a044c1ed01122f023d8c409109a3c241fa406b80d6395c7078e6a876711043f683d284eb025403d40d582c638ba01ac459006e09d403280670a46035401a42ad84c637b2109c1eb003d084621f83d283c707b413c41c78dbe140a052c1090766084c10880a502ea05bc15684c310c5029608480a52032071c6db806483b300843d787b10f461dc40ec41db8b8e08b2002c1e3000a076a35ac6b51ee12f8e103820b17c51036266806f08191926324864509c517766df8d750bb9409e8138aeb0b3a2bba813c5ab0b4a2d8280fc57518b940360a7903c85a70b7c1698214a017091c4f64ff788822dc45e1414988f605227f7c5451b6138ae04f8e2a9cc71ad47314fe39ede415a539c7d9000e29ca7e4c47b034d0c663e583189f270e541eb4f878aae13748054f5fa0923eda23cc4791ced0c0e18189e6962707b45894f25856e0c0c1754eff9b8e1dfc7534ed99d4e1dfc7b54cff8042081467f43d18ac20f42515c33714551a9617b86a490a33f8c4284dfd88f6409a0d5c1ab1fdd089600b822499b3113466c49f9861a27e21c4c0af1db10c661c48318816b137c05a40ad807202b204dc09b1bf90ac62e582b09063112441843f988aa0fe2107c449041d3b762178edc9ddf12842994ee782ae397271fc0a3028a38fa6b2c0310e16115430d861504a2160c6b24e7f889601b467987c5001a3a9a735ce571c4505c622c809704ea05c473543d187a239fa6c0c4551b0139d609e807696e31fb45b887ea9b2b00846ca4e4b848e17c26c2c4591b0939263f787711a151f1e2dd87c71d89380611b81dc9aa318546a88e009b4f0ed464d4d859b0a172c1398015002e10c404881211b4d38be2268ee6856308f41584def86d20d4c1174d8d984e31fc0b28c0e9b1718341d0871097930e641174bc1873e09e2589c39f05592c3e145830920192bfe5878aff0b462c4a5dfc28f1ea1184630881f9091903d627080f4977702547e44ba39dfa17aa5cbc4550c3e18643858630971713741f38e489707093c4fa4b7f828a3a7a5b8c78b19e633aa5b7c037205d2ad622a902a89b3136426d842f08aa1c2c3108f7f0bda185436c8eee94a315141e987ed1b7e35d47fb4a3d834a0cc46fa456d83ea15b42cb49ff82b23bb22eece2f0bb927e63a78d5a8d4b064c5a140d581a603540464523811e0e7c04643198d4a0c6228fc5230a3e10c24fbc4330dbe3dfa4f9c145014d06a62a381a8864b156c19249eb804a2efa4ecc185175927367928e848253137415c82bd0251272e0c289c98202270615b82bd203d26fe21b8ea08c9717042198f2c8aff271c5e0412982d604a21dbc24505b30aec15c8e74830b271c1db8e4b030a09ec5c58bc1174e10ec16c8b8313d62eec018824301022e7c3be87b501b20aec15c825104ae369c5e442d9971609ec16c82d1006e02546c68d8b00f6090c1ea8b9f075621ca1dbc3b7048615fa1dbc3b70aff061413d89f313d50ede0c283b70afe09ec16c82d107aa0b6c10a8233173e083415c82b71392272c19589c08aff09ec16c82d107aa0b6c10a864b0c820adc5b78b71046a0eac4ec89bf139a27dc2f4857e876f2dd40c2827b014e27e4038820500420adc15e8f8701820edc24d8ba709623e724fcc18504f6029c4f9c9c705a20b6c0c2827b042a0aec15e8bc116ea08dc102802111a20edc4fc8ba6937b28f403889bc93d70b6c16c82bb057208a411785cb04f1273615c82b713d627cc19b89fe938f0aec15c8f5e93830ae415b8ab514a201c44e649bf939a07544f54185972e414c5c58f93030a2e0a278c40f178506160c28b85027a371216ec4351d9506160c282d905ba043c0bf81590882191c32082bb05720adc15e84f1014221a44e089bf003e008c0408cf30fd62dfc21486f5138e2e8a5bfc44107a513c60ac844120be2dfc2a2812f099a3bfc3cb8809034613c4072846b1bdd417e0ac844101fe33cc3f5840f08bd41763f583d2a0b7103c78b49c7866e271a82cc23f13d9415e3f58fb69f27415c5cb4eff99e61e246754dc585b20b7415c82bd02463bfc7c94bbb85720af40ab815902c62e146e28bbaa0af0aec15c82411ce941562198e82a0a71eac5cb4fd982863f62725c3e705760af47255051812a01e20c2c151030928ae32e8a2aa07b093c6be4fd989ae3e4a685c40f1a150c860978fd8800f001c0068f6e81eb02bc19080f48ad71db43fb8470891b15ac2ca40b5891a02d27cac6ad0de11f7e7ca87de884f109c28346e9839e1ba205ac0b5207914ae26e81790a5529c60158a709a13115c6844ed58a921182716c4371da937de266812f1bed103601584450819343e010820b1a1d0ea61d48e2ca09f15d450f504d8c4e05ea7bacf751e12377a825c8ed03aa23d2824c0531d8910a61248428807f115c01f4f3b87d6107c21685ef1e7617b2823c4190a353e5641a85fa8dd315f433a86731f291b5e36b86e8a08b08f41154b4f969e2d242d28ad29d5300f475450439dfe049a820c36f018940fe2c18d0ca07b11d42344ceb82b233ac7d74f8588f63e1281dc1f303ee) (q (ReplayFast.packedGroup 6 0x7de1c580cd0f8107d62a1854718ad06f630c871081c3313c5468c4c816f0fac2be40558d6e3732020c39305220f72014c029008240341ef4041817a00a41a7804100aa0f2415182a91a6a038202ac1f700520d8c1b2807d069e015405b804106ce0c140de81f503fa16b415241fd80b60e1c10a41f583ea269a0dec02906c60d9403e8421083a0d3c0dc8041037a26d418283bb03de0f743a88105043203820fbc02906c60d9403e841d069e01540208367060a0adc11481f7020a06e425081fd1eed0eee1ca8397077a28420fec3fd1f3a0ffc34380a7077601120fbca7d165e13b45a2405580520d8c1b2807703ee00a405b81bd136a0d8c1b28351060a32dc03e841f084632ac02a8beb03fa0264109c767182d07f65f58c7d046e081455c8213042907de0de89b503e715d465b4055976e01540f941f583ea13b42748b3a83eb2ccc2758b2c83df1d4c31841d98fee15cc3b6404189760d3c020802906c602dc1a883bb05460aa40ec8687148107660fb9020808312dc014836306ca0d441b38305069e017402081fd0452076410a81d30549076605b81f6808300a41a781b900ba07bc2528407037a26d41b1836503b2017403e841d083e07d4053804114c907661b1836506a207641c98a2083b30e9415f902117022f4c11b820503b20a1a1a7c02906ca0d8c03b41ef80520d9c25b81bd06c60d941a88305069e012c05b8c7d03fa08a40e981ef05490d3e25b8bdf18fa01744d9422994de201a0fbc34f039a07dc11441ef842a07bc1a741fd94c6109c0fe8b0c884f13b42758b06854b109c15284eb09ce2952213cadf15ce13a4530434f839a277411742a5949e29620fec4e9161107ce116839303e506f60828029143a06f44da8305056e12dc25c855b054a07f431880e083fb00a41b38365143a06f42568427060a12dc1a884b90a9e0adc05b84a10ab60a941dd82c5140a0d3c17381fd01c207d45a5841f085611a21a7d0210d0e07f2152ca3907760a94673834e94730b4c1ee4a1d80520d941b380bd0a052846777856293730a4c74049b5a01a00a24d9c9b9136522ce20f842d0be1201e54f8a8509ce2a3a1c3c41f04250c6e1c3831a83f714441c785fe80530c1401481fb05be284231cc8b3003d0ce6455801e859f109416741fb81720ce40fd81b90f5107ee19c8029017a0f6c0fd874b1502140a0fdc33903f600a41ed86390ab62a4231cc339017a0c1429a8a788673375c50e80b903f60e5431c8029020a346418380bd14a615c452f8339096e129452189b514722a1c5248aa11516197c4034a398ca616ac52a8a3914c2295c403c4e7100d294e05e83051dfa297c5428a9f14b60ce45f184b714a5297e54985ad14bd2a4e54e85af14b52a3629d853718952a262208a50950306f48014a7f98b214fc655485790ae0c8a19cc33914f9294e2738a4395262a3c2d58a5883f728741ca81fb025628b4529434f869e290a53dc4370bd5294e0148a53037a0f6c2ad89d2884f10742134a7993ce140a537ca6f09d213ac5ad4a6f96b213b45af4a53820207ec50e83951bae04ac51680bd0a06274a510ca2100f9274e52989d318b204b46194a53992630ac0978c5293a704cc0988c24937304ac4e989b8949f2b6c2768ae694971074210852e943b00a450e4a29835e0e540c1448b808e11442454a21884608b2502c423207111ce28a847293af275c7028c9693af1b0c3608cb6934f29e454084e714f511a621883eb08d116562ca8b4f0b4616bc57744d3872a134a234c4690d6e1932410c5e10af118e63428397204117361f385968b2b2d3c5b685a715ed134e091817e869f20845068b488677134c4cd433994a616ac53f41fd940a2b42014c305058e18f431c80b90b9a0c1c77e81fb056e07f481083c1072e0d3c11989d700520ab42ca402994820aa4014833b16422a645b18b6516ce0ce438c8c9a8677269c51040298676326c51485a1005128a651485ab15e61c6457a4a05940a167c2d685a915e1281650285a30b4e2bb2502cae90b5e2d8a4ebc305058e18f41838efd054a0a8c10d89d700c22814521cb4116c2168c5b44a0590422814506c5a916d90d3e1cb8305058e18f41838efd069e0a9414b821b00c22c044eb8aff104216a458b49d799b6165c2288dbc869f02e41cb8305058e18f41838efd069e165c2ca84511b7a0a7c156434f94820aa414f807683fb0c1405b83071dfa07ec0fe821303ea290414f82931bc20c1477e830703f607f40e68e3c8677275c19d834f149e16ac53749d793ae0ce453085ab1541275e59185a1158d269e2d289d08247410c09141f583ea275a0fec01d085a07f4145823083fb007400b89a703fa0a4c52049a783f210b400e823089a716ac47241fb860a0e4477e82c7060e173405c86390c7640847a581cd141a287412e81fb084a005c20f842b085a347c115830b035e0a7414b808b03fa061c6c089a683f709740e68a0d017202dc05e8305056e38f41098e1f03f62904154829f045610bc68f830b0e2e1cfc3a9841309a529068138cdf16d128761828a1182020f52506c305056e0f9c0228e3c93af07ec71e408b839a010404549d389da13ac50644d393a6275c2d385a514fe2c645aa8b3116722c0c5a984eb071a17e432d84d293af28142d78a2893a7275c4e985a3157a2b345298ad715b2) (ReplayFast.packedGroup 6 0x266c3938944907f26044ce8725133520be48d8723124d20564cf871d13391fe611b88f48f87169444345ff885610946f3459b8f7623520f8c1f10b350fce1b0822e805732cc2ff83e707e632140158e2d134e3b5c1268099195231845f98c1f081627b409e8cbb1e2e30ea3c1c1590ee900ae1f98c850f0602843fc842d003a0f9c40a8ca917e6307c205802b0f8520561f9823f1909200e40188f106662452401c32d065623b23c1c3f30f051fe620f8017084a0264047807b00f20a24110824910e621c464d83311112054437947c38456094479843f38bfe318413d85ff07e6403464d83db075621cc3fc8c9b00e222a409681330f850fce13d863107e51fe611a88f087e717fc63087f9029e0fca3fdc54514710fce20f83f28ff309ec2ff8c9b07b60eac4a247c398763f7c65d45ff8f8632141f38ca9196617fc04b809f183e2fcc018840b108e36523e1c0a30bfd1ef614d8e128f7310b420f824b13b91e0e64286a5883e3b22331c1ff01ca018a31ec3e70c7917fe1f385ff0c7b3ddc7e145ff883e39522b2c8a912520cf44a4450f814239d225fc0cf05fe352c34844bd89ae4152221c4430062058c04084279d5a376a1c1cd590efe3caa1afc68309790cde3368f3c861f03145028306861717943a186f281c70c3c07142978d4e199439786ee851714346b58ac30bfe0b347bd42158e321a747a442038d5a1bd2059c6670af100e601c80b2819b03341c187c081db119407687f908e107de32887250d2107961458214832b199c5a3866b163a19a459a866516ae1a4c0fb81e5164a0654194834b066e2c1458f8391052e075456c41e58cd62c740fb8a3505e219a459a8693055e199c5a3866516ae080c1a18f410f721ef43b58ac30ff6079424f8b3d09ce1ca421341f78cd22cd40fb8ab10cca2d5c25c8b3d09ce129c59b864f14163e320fbc6930d2a19ac58e8669166a193c0fb835f164a0e540d7830b07ba0ca416082ef13f10d7e3348b3503ee19945ab866b163a199c5a382ed068628920fbc4a7166e11943328b5709722cf4273864f0f7a1fec236419590062c6c3358b1d055e199c5a38b570cb628d417882c10f721ef43b58ac30ed21fec0ca81e5093e03c459e41e5946a196c235895d12be2cdc25f868108ca033c41784891f3e14d42b284430992205428d4195958619ac58e82f1055e18f44148195169a2cf424f8b370d0220fc0fb83ed03ca165a101cd35163a0bc41578a0b0706064c1af8b350cd212ac24c8699167a2cdc56c86810a1e198c5ab83430e521a944f787d304061f0a331cf4f06520d041958a83163e13f47ca435f9a6a2c7417886631f461e0c69782c11e820cfc1958b57160a2c7c3328d5306be2b642f481d5168d282e06680d1146a129c59b4803861a15cc31e866710062b641458f5090072d1c2d08b511ea62d32234c4fd0b010e6e08d839b08d10c0e1b88302852f0c2414b83d6836706cc6e5448786020d8c1ea418f81a2143c395818f05f21f4c4228803090d27e656c82a3141518ce33389f8890f121c319869094a7195c38f82e1058101160228404949f33dc3ea45e78486179a414c67f03d207da358c1b919f1182e02f82188c07211446045e785520e5c39f86031ace3e640d885e70c5e1ac4306860b00e620a2301c2a9072e1cfc5248d671f3206e40d885e71b161c443018cdd0461179e3598d2d19ca1c446d184dd003635e42f3863094930c041b183d6948735b47e741f98c2a07e430d4a418ada165c1f5801e947311045b884609453034c51444c38d12130a23fc47f1f7528ae131904481c707b40714a218822163c30347c599e616ec3e2800d1a051f7e2c487df14e128762ba80049423188c7974a098e4a139c5154a05a082030a4eec6d50bdd272e1ac822e9393088435b46e78d9a1b646e646d58daa1b9c6e645d78832175a4dbc1cd04d636ea4dac2d31c1526ce12385c708b209cc6dd822d002a007404981210ea119f610280210cf9218e21b813d13d2269c053469f8876102c78740d781ae218a31bc395030d0e061c083f08acb196434f85650c6d26ae22080810efe2f0a3f0cdbf0fc23c8c27949a7849a35f242fc56d1f1502962ab80a490ab146c12886f90c35201e2048f74900b08dc63b4591846e16423f4ce210bdd1efe09e8e9e8eeb3bb43bf884c8ea3171c21b8430842b0c240f6821489eb13d441b4439841a10e2365c235192d164610689aa808f011c2c884008d4710dc73c467d804a33c43ba8d02805b095c412882d0a6200b43f287b70fe6336414287231f6d195601e84110142357a1a6c4eb069a109a0c7c2f9031e2d0a31ac65508e61efc348461985f219540c98b3f1a660b021cfc72b073d15ce1868d5a873f0be40ce8d451f21038e1cf80e28a8f119423844ed89b614a2274c0cf01dd11be28a838f08e617fc402885e832b03340ca8fa281db033c076446986c23bda213c65b05821ef43b587fb10aa11bc31a86ca87fb103c79543c9887e3a2a1dec57d0bd50e1e2dd844d0fd10d9e11f8aaa85770e1c15d82b9047e0d9a1ddc57515d50e1e4e4818517390d9e4db8eca86cb272c5d6434f8a763b8a15ec257089a393a016c43f0b7620943f2867d105a1edc679825719b2340c042828514120e140038513005a1a8c7d94229856e0af468241fd8b462632029c05308c1))) (q (ReplayFast.packedGroup 6 0x2682302c1bd13421cac4c245e193461c744d042cf84da31dc1da8c5284db0eb41d78c46849706dc44341bf8e4a24fa0dec7270e52260a0cac391046103b612583eb07ce06f4136819501da17942f0859b037e0b3c2d585a90bcf25543dd88d68b370fac1f38995131a23fc3dd81d311cd0b3e13680ed0bca06f412583eb07ce06fc2d582cf0b36169e30285928b37107c470821900be01ea167c36500560db439083550b3623842d382cf0c5d169e1848bbe8b370fac1f386870b2e1b541ebc2d51a2d0db61f583e713321eec475435587d60f9c2cd8942837f17841b2802b07d60f9c4c486870b26165c30286d505aa0b7c4c883d70e422502076c19504da06f4125802b07d60f9c1b681ff01da164c2cb86050b4e170c1aa8413037e16ac4c78719132106fe16f82d50056005c4d089a30e3a1c6c4a3898307ba06fc73345c38b5a16bc4c645a7885a00741f383eb037a09b40ca836d01da164c30485e3045503b601583e7132a265c347868d0b5e1c944aa897b096e104c254849d1136012c4b480ed12e50db60ca826d037a092c015836d132a09744cb88e10e321c94184899912f635c40df887e86db0fac1f3836d0b250f1e1f583e713121eec46f436d87d60f9c3dd860511ce23a438c88ea832b09b4125802b085a107c1f5801b07ce34d41b685930f76165c3028d3705aa0b7c6948d5b0be219a40ca83c707ae0da406343c7929223544a0894b0b5a1c6c49c84b5127d065669a802b078e06544c781d51249065601587290e3a261c4c884b50b5a06521e3c8e90e3a23aa1b6cd3504da06f448f836d0bca354c47b81d111c10db669a81bd0056006c4cb83c713321c6c1b643c7837a265c136842d083e0f1c4a186330be2179c43f43c79a6a00ac00d872906db25ec25c84ab018909b601585c3037a092c1f583e713261eec2cb82db05aa0b7c1b6833b0d1625141ee83d70daa20fc0df8884837b09b41e385a7113209b41e385a707b2160c125898b13362514184887d005610b4212899d0e323d1410b899f05be07b40de45c3885a10947b985c287b30f644cd45a786da0c344a243c784da00ac4b8868305a20db44ae8695078e26e44c588e50bd2169c4ce89570e5212d44c049b98b4223924b8c26d0d1622662ce899a8d170e94015868b11312576188836c9133211c43e898c8d170e94015868b108e262c43ec5e91e751d0634286a71b9914864a3859d12810bbe216841f0daa09142f8426d84960bbc10c826d0a4207f402f887d0b3a221a0fec74103fa254a3a0c59f0e81148612582ef04da10b420f88330be20c4410b82df177e1a64334863b106608642c1802b083e006c31782cf0e2639dc2908899061e042425c891b12f122662cf8899112a042425c891b12a1226600d80e5061d148634c86690432006c030830e85df09b41f385210bca25742d085a50b4e263c4c689531a6a12bc48e896705de197420984a30976012c4b880ed1131257646f859f0b3a235c47384af003612ec187452184da14844ae88df0b3a239c69a81d711a525762d085a5131a34d40e8891c8a4323d42d088d084db09b445987c304da22cc2f083eb00360f9c2be8f450c9e19d433985210c82104c02e80c48a43160c01583e711d2239c4af88d90e321c942d1868f11d623744ee83970e261484209805d11b6012c076888e8c8316942d38958851f0f9c02f841284db092c14783eb0afa19cc33a85e3085a007400d822b04da33ec062435592b2256c38c8960851f18bc125c01d0c8227e44ae8641051e17842f183e707d60d542c9824b005622cc4dc895f13de28142d28a0a92bf257c4744a0b93420d1c4a347c38f8621aa4dcc01d137128161f38c8f0b1232624aec641051e17841f383eb06aa164c00e895d1d0122ce1f588b292bb00ac1f5829304ba22ce333857c851f19041f383eb06aa164c125802b085a00744ae8989140a22cc710822b045e3d8c1478293133223844a187230e4216b44bd8995096a2552502c29f053617944a188e104ba265c2d6872912aa12d44bd49f9851e3a024aec42d083e257412085f092bb1904015842d003a17941158295051e0a4c55f895d11be25044c885a50b4e1c8c4c68953096a25e24aec01707ce167c2ce85a111ae239c20987b98976018a3a0c59d12b119061208f3a8b870f9c1f5859317562f2c2c4899289a7266c4c983d98b4a23921aac355084a10b43118f73083e0fac1f382d106da0b5434a85971b9a185435383bc878f107c1f583e90afa170a1b6c42d083e34a46ad86670bd50b4616886411ab50d562128623207e092c1b28425085a188c7b9802b07d60f9c4c987bb0b2e0cec16a82df03f2262c1aa883f108e3d143a0855707b10d56216841f07d6109470386a71a85092e015842d084a092c1aa8bcb0c463dca1aac3e717561a1434182e90d0e10ac212801b0b1226544cc87190e421bec4cb8943177a0f1c1aa836d1b2e1eac269424b885a00743dc824b051e411212ec95d132d092e21687b907ce007400b824b080e3ddc03382952089092e125842d083e1ee41b286d50be20fac2be866707ce188c2c989dd04ba104a4f7c8ff11ee1694468425d86ca10b400e80170456398412e82951d56018a4eec8d712b216944aa495f91aa1c9c473495d932a1c9c4a147b986ca1ee248dc1f51956152462c4847933a) (q (ReplayFast.packedGroup 6 0x268449185e10baa349c47f8071011a07544af842d003a078a0ebc1d9016615c414b8093037a00ac1ae860509f219e4020884707d60fa43938721124a269469381d70c320dda0f1c29b03c608c20ebc1d503ae23a41878900852f07641ae81bd012600ac27d829713021cac4cd429780560d740ec8093037a13ec168868501660fac1f483650dae0c34395892303aa075c14b88ff061f0a6c0a682ce861b260c18685ab11b90c361f583e70f7616744bd42d185a2261c390898285a31cac39189a2852f237439588e683b30d740de809301da00ac0ec84fb0cca0c3416882970d32237439188ea85a31a0c0de83eb07d20b4436b430d83b2199404981bd09f602cc2b8835d01da00ac18686470dde0dd4346430d8d060fac1f486d7052e075441741d9816615c40ec892507e60c34330835d05da06f4272809300560fac1f4857309f225b41b78815093e25dc232846d0ffa1dac0eb8901061e349c49a832b058115ce215841f1ae613fa1f9c1bd0856107c25784b509fd0766059835d037a00ac215841f03b20fcc2b9868b09fe16842d6837b095e25522b9c0ed004e02cc2ea8093096a15cc479807110e915ce2d680b287e7075449041d9816619641ae802b0e5206f4272809303b224844c0849f09f225d44b5846508da1ff43b58f41097222720ecc0b30cb20d740158729037a139404980ed004e1aec1b788d311ba0abc27c849f11b2236c340846503b211b21b7c0ed003a18c43de862881670d740de809301da00ac00d836f0ae602cc4c7872912f213e41f9457387be263c393898c86df0fac27d836f204a25e4395898c86df0fac1f48683016625e439185a713210d7607683df00820fac1f3894106ba165c4a4836f11aa1eec419852112850dbe02089410b2e2524076835d004e024c2b9837506de1a322b9c0410b2e252404981bd09f624fc2b9804101da00ac33883070dde251c35386338e3e252a2cbc0ed06ba009c02085d50b2e23c20f1c3a10c1a078a2cbc093008201c4439457383aa24521b7c37306de25242ea88f087e712e4062435d808225120dec093037a10b4020835d07e625221aec04101da00ac1ef894103e61afc013894484970dbc4e541bd812600ac076859713ae15cc1b7835d0c6615cc01580ed0e4e1ae40208847037a34941508886837b00ac0768727037a0ed41258f3e8c6700ac07686390e520fac1f380b30c6626044c58921093e25d40ea88e5096a255c3dd866787de264a31cc3e7194a1afc650463381da02cc0158729004e1afc31981f312f2237c07680171a7a12e4105806317d518ce216829b0622085c5df90368ae703b4216801d0c66199c1888573177e08aa2b9c0b311fa262c31c85d50ae62482333c0ed0166199c47288fd03a6262a333c0ed0166009c33386390baa1a3446f466781da009c059857511e918ce01587270d720104216801d108e023c2f04597885a165c04983f381da1bcc1ba801d07e5165e2cb80930056268439089a50082211c216801d0c32023e115842d003a362c359822e811b005c212808d011e183438a461980e22222136c633130a211c1b7861904da06dc4444619876a0ebc30c8c7684db314c1368619854222222cbc0930b2e1864333836f060d199e3338699061f03b4059898f0cd20c3c1f583e709761eec4ad859f132d199e49280ed0166263c0ea88e8861f006c18740b387d602ca30cc09301da0fac31c80b30c3118e6216801d13960c1a30cc597131e24040eb89248b2f024c076842d003a1bcc33286ed0d5a0dd41174573804e075c47e41bb87d615e2049c04101da00ac4548093037622ec2b987290e4622f445f86650d4e1bb22b9c1bb117622c425c801b0956030a0ddc093008222a4076802b003a005c00d87270e561c8445e88b1117e22e4379873319d21a9c6aa83290cde19c44508639115a229430c888d096e16a44554093808222a4015842b07d60fa400b8425003615cc2cb88bb0e561c8445888bf117213dc3428abf19d21a9c1b288ad0126049445086d71b9a339433888a7114a0cac6158c110c32056444688670376314a2cbc041115215cc076802b07d60fa4341859711621c8c45f85a786ca1b5c14b4597808222a42b9801b09ee12e40614573805610ac20f8505117a141c39384ab11750f7614f83da8677149469642938036030425680c68083010419d829f085a0074149822a86f70fac1f385a6867703b43188040832b1f0c43f4041910a0fac1f3804106760a741eb859701da0dec4c9842d003a0f7458781951b910f764dc83d91316199c2b9437b853a18c219dc42d003a3e84020841f1ace01f2020c42d003a37bc020430d91d2256c2d6898e808303b400d804105520a8c1ef81b91a6a15cc33480c683730cec4c540418d6206e4216801d061a0dec1ee804104550f761f583e705aa0c242cb84d286f703b4318430d9a6a0c34694837b07220f72358c0ed053a006c1b583630e3a34f44ce80c1005612e4358899b072e1c644cf471d80360dac14e83630056030406384b30d620e5c41f41b9803606d40dc871d06c6030238ec42d003a006c38e80c0907f20fc43e89870e32261243ec71f0e4a269241fc9a113461c6c4c1471d86a208ba36ac01b01891a561f583e70c123382347c11118551a3682581d103a62472345c7290e3a261a319c7290e56) (ReplayFast.packedGroup 6 0x129407d810d021212ec25b888900821c5c44286a50e7e00a407184ad051610ac212852905fa1a4442088430f96204c087834d123209b4493410f88561094294896f130e11bc464839514520f5408783291ade0854497811b11610d361a68a09097e24b4457839106a606ca25fcac3144609b44678937117e046c51444ad80ca005c31e806300ce12c443b43f3931a16944c443ef921e1a544cb43bf84862f921dbc8e70b3a237a1cec50b0a1a037c43c4373885a107c5d1436f86d20dba145c28b110d0dbe216841f0bde0f7a1aec98f123a0d0c4a0435b8a2221a2191c42d002e109400d83e703f2290430a428b80ca0a2a18dc8f1068623b2187c99b12ea12fc44e42f187d61732177c675016d07c61f583e703e10196442806511110b4616b8f9a81bf0fa41f380df09250b3e1f5864f0ca219642bc898c81d30bfc34840e38cba1944491406580821c5c00e8017003603a437c82ef00ca038c0c585610eb212bc251816910ee21e428684e704da20742a540e380ca0bc417780e90df20104215841f003a005c212801b01c61d640b482cf095e128c27f887710f214a4273850d18e1038e03282f110ca0f9c209804b00821c5c3a6849d110e21e406bc651097d019607483eb07ce1eec1b286f9085a005c21283e710fe21d431e806505a2035c071861f10da17e4182cca7081232c206bc87f0df20fa400b842507ce21a42ff80d710f20fbc28a8ca285a31a0c16842ef80820fac1f387bb0e9e0c14177430d83fa0f1c4aa85a913290c1602087530e9e0c24074869d0e2e0fac1f387bb06ca1a9400e80170036104c178804b10fe221c0b4886505fe07dc42088491ad61da40fd82c710d221b41ca8b1310f2143427483230316066c43883d506a6219a163c5f904ed03a602082c700820fac1f387bb01d2222c39b873d059e0bbc178c3e705e10b3e00e801700360b3a178c061082503a6445804107ce1cdc39e82f108260184025801d002e006c443887302d2219417c81f710921da407442f180821cdc1f583e70f760bbe43f887505a3168c44342cf90e605a40cf8864858f1cfc445429380820fa41f380df09261554293428b8c7a005c3dc806681a7034c31b422984520efa02ac39700a909b638d828a84bb0edc177425985e20b02045c26b0115092e2cf8a0c83f71c6c0fd41d988a228820ebc54f10a502261468088808f114402341d5888e35920dfc42109b106f62118edc836f10fc76a40dd9fb203720a9c3e12009051e0808146826b04cc7e5412787d60f9c3dd4111897612bc06240ed82ca3092066c5e307bd0156216842b05c60e4402a40b385ee0fac1f380cd1052079c43f87bb10d5024e1f583e70bcd0236216801d1a5501060208d3500820234095801b018e12cc0604041811a0104076802b026a02cc04988471342009c088808f131a175447f8d3d110d04460ea8604812704d404681bf016624cc0a9801b025610ac093802b012633a44668111170a1d0433881d4816702cc09a802b0e4e054c046812b008203b4423860506f609742ce898f011e0a4a09ac15300360234095842b037e049c02080ed00560fac4a381b7108e25242b2802706f61aec35f872504ba24fc09a88c507461494389863b0af214820dbc041128e02ce046812b003602cc1254153808200ac0a9894712961c644a481b703b201040a981b7128e00ac4a58719129209b4046812b003609620dbc02b0082054c4a3894b0e3202cc4a4415380560104136801b011a04ac21581bf024e03b400b81b702a61c8449b899f06ca06f416381d7119e153c2ae86310c52366c0c042c787d60fa436b86eb0d0e26442ce8998837b02cc0ec4153805606dc020826d011a06fc0de815303ab04ac14941bd811a04ac076801b0de606f412c41bf811a04ac02080ed0056006c0df826d058e07540db42c7805601040df826d011a04ac076801b128e252c38c894903ab1ab40ea82ce84db0b4470141bf808200ac1f583e91a4e09b41638605128e06fc4a442c7811a04ac076801b03aa19bc063426d8d66023409580ed003609b467282c706b60b3e7c780c6858f0234095826d19ca10b400e86b3073a1c44515804101da00ac3188846826b24a4095842b083e044418d8c330f9a141c3c98135031a12b4449429784863392136c42b0036049c19d8124836f17843938721134902ce07681d5011a010401580b302a61bca059c2b70ce21d0400d812b085a00740db894b0e3e24fc27b80c30166391a0dbc2b70ce21d0400d812b05a213dc0618305036d092e063847b03b1078e34286a706ca37320ecc08d0256006c063866f008203b401586ed05261a9c1688633127d075e197868e837b00ac0468041128e024c27b80ed03aa04ac00d81bd0185075633886ad06b61bba0dec3050ce206de1638153885a0074059c371045d024e095801b05a21a1435383651b9a19bc33880c6811f0fac75c408d837a024c046808f02a60c1a047c08d06ba06f4049804101da00ac216801d01661c9c39081b7108e09b404789a4836f00ac27d837303a902ce046835d037a024c076802b036e02cc27d81d58ce234fc16841b7885a007412540b380560104423835d0c0a024c216801d110e06dc03882cf052a08aa046c35d037a024c02080ed00560fac1f480b30ae2076414b88470c0a009c27c867903ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3ddc08d83230d6e01a4182806503da02241cc878680ab07c4020828d063607ec19886931b9a085c38480550eb5085e1f583e703e20a3418d804106621a4c6e683390b26255c182842d003a0fa410b82a900c9085e0f8828d06360104198869707ce255c7bb8029002e0cfc755821700d10cfe1f389571eee005c0f68d228663255c05ec0bd13350c6e4ab83e7174e10245d6428d8d120d7a0fdc957051a37340fd866d01bd0a3602083eb0dce255c014801707ce18ec353831b13361a5c7bb85790646046c1988069060a01940f68217851a085a032c06512150c161f3830486630f9c7bb802900b60bb218dc0bd12ad07c64ab83e703e22e9c19883eb002e02f41a2833f1eee31544cd81090cd201a46e687bb0636264c68d859f13150d161f381f1174e0cc41f584ab01be19cc68d831b1b990cfe1f381f1017a2e9c1988041193e266c33484991b9a064c651853f130107c601483eb07ce07c42598f7700b60cfc19c85930b290cfe19881f107ce3ddc08489d909660cfc6e641f187ce3ddc20481f086370104216841f07d61b341de41f187d611f42be81f08497006c1ea848706d203020f8cbad066211f46e6801700d20ce40f8831b1316126412543398672010219fc67301bd0ce6382832286630f9c5d5895708122eba18dc66712e90c661468d7686173c241fb42ed931626e44c942e79322167c4cc42a99a4e08c214ec029085a107c154829d0bdd0a8e00d80c5054620e2163c05d0825099e0628683085a10ac15b866b1b9a1adc1a882668547006c6c342678036099a10ec05f05460872147c2b90d5a07ea136c3f30b5616844ca4203851e00a20fec5ab132107ee34186651b9907de40189290616244a0f1c3eb204906b61548d66832f01c40144193885610943838528817f064c4a480bf1229064e0c98925067e24020c9c3470635063e5df861e82d3189c1ef40e3828240f205bc0c50ce602da06fc3eb07ce170c0fe830d078e1eec2d488e681970fac1f480e2817b0fac1f385af0b4602f447240bf857e0d2c18d40bd8f76264a05dc737008100ae262893912a22564395802b0e62256c1f583e901760d0c1988917125619dc69340bb92a2256449c872b00561cc44ad8651112a03a44258d39033e0be401483eb07d23cd41c083b9118e24141bf8d89125602246938673019502e61b2893912a20fac4b08723070a00ac06f89590eb20be405c80bb112a13140cf866f07721f4c26188450dce03a4329857912a502ee4a889610e4600ac014842b07d600741f48017084a006c05e894d0176126c19c8529129e0674286818f192a231c36881ad172902f617c83850e46007400b801b1f220e7c420884b067234e479b8197118e0e6c18c892a817325444b080df12b20be4391836508560fa421283e7017e02f44a68f9110822b0c0b480b9122e0cac495839b0a5e231c4278473129d05a6194842b083e007400b801b067214041a08345065e245c479892b0ce2179410140bd803a005c00d80bb017a0ce41a08916817f0fac00e83e9002e006c262866f09861934356892b06560cbc05f40df8e4600ac3a1895b01be0ca41a18307122d037e391802b0e86256c06f88611a72216c409869d19da25340c98f39033e05a20c9c2f702d312cc44a40df8dee07ec285850d118e037c4a740bf922e02fc19c410f821e01040b4896112a2253c286895b0d3a010438b89590eaa0bf434a81f7120a21041c69028821f256c4b0869d00821c5c4a8810f12aa05a44ac875505fa1a540fb890510820e346b5870303f6142c06f88c682d31d3c08d410f808219043a789568197256446b85ab12a5024e0ff809300520fa41f387170ea61d2439e85551272256c4b082f90ca21a741c28691108235ac37b8701058e17d44828089118e14544a784a1092a124c44a894d0196064c6a0410d8cda0d6a014c029008102ce4a38521128216ac1aa4029816600a43a4888481c70adc338864c81670434439801d002e006c0b480b30052078c395810e816702cc01482e709fa21dc1f583e900561b6c36780e310de0bb4136832b10e20ae41cd8d270c9a21a444586890d0621e431a888684db00a405986cf0db61b8c13642e7816600a4215841f10ce140433782e700561b8c36780e310de0d04136c36504d90c2e19f88ee81c700a405986cf0db60fac1f482b70c9a038c23d8f7c81c710ac20f80b90ffd02ce014841f00f601e41ba810d085600741f48017084a006c1f3887302d222142f2830b069a221c38b87310cf60d4c43780e3055e2304356839b0442210423488690a5e21b45618877144602cc43c8865094a213a1a9c8850052107c03c807b069a1cc4445810d10e60dd418588870e2e179400e801b002e05a433880b9017e1bd443288770d360d4c50d40e3803a005c00d8169110e222c43880e310de215c460435b87d620821a9c385108235ac0718702869b0dd46a342e783c621ea145c23918b9078e086887300521c8c0f1888a84db007400d801702d200a421583eb07d210943a0864d1116360c0718c94842b24f4286894a832b1d2c1ee411b87d60f9c1918592821f1994443410d808200a43a5888481c70e741ad4065933e17e44c9406385ce0b6c373402980ca21ac44280650c7a005c0318067096e12ec02080290eb20dec0ca402980ca005c31e806300ce) (q (ReplayFast.packedGroup 6 0x1a420f842d0066010439f85eb011e0e5c342829d07d6005c00d83e70b26290438282db1b9a02ec05f8029036a0dbc0d982a280d300ac01483e7058e00cc02a80410e2e0fac1f3808d011e18843a9859300d226544cb889b12d225ec32880e91a9e03c2047c301085a107c2f7836306e5023636a80698066015401580410e2e0fac1f38413009612a424b87550c42164c4ca89971136035c4b94033805600a41f5801b07ce104c02e8033011e346c0624033811a00ac01483e70826017400d8033032e0302019c06900661a1c0598695085a00746e880ca81670154034802b04060f9c019841300820fac2c98625018e033405980b907dd02ce05e805500d200ac10183e70066104c02083eb0b26189406385f506f61a5438b82cf016e2174422869105f202ca05bc0410e2e02dc4888903070a3d0a05bc0410e2e02dc34e8276817b0154034802b04060f9c019841300820fac2c98625018e1a5405e40cd811a00ac01483e700d200cc209805d0096006c00b8a4105be0b5402083eb0b2618942fa837b0d2a080c38b8753019a239c4d0889f1306268c48682fb0d3a09dc42e87851e9a23340d8824a819b00ac10180cd131e16ac47440cd805600a41f3841300ba010410187170ca2033434880e905fa223a066c06900821d4c04680330d2a006c00b802b07ce290402a802908260fac2c9862500ba012c16a82e50bea0dec06681fd06d903364248769108235ac020871707d20f9c34e8f430dfe09dc16482cd071e142c483889101de230c249850d033606ac536408d80d200cc34a802b00aa080c04683df0b3623442d588f4818f00ac203802907ce31e463d843b019a117a019c069005600a402a840707ce031c47b82a1006631e463d843b139a117c5ef80cd8fd61f642848095181d00ce02a8995019a265c3288069018e00ac10188e105fa19ec20380410e2e10ac20f83e701be0e943a9873f12f6266407d88b50a0a13ac6508cab176210ec22f87f30fd61ed43ec828507ee1a440f3838d00661f2207dc029018e01c447b40df80aa03340148069018e23dc150802b040623844a1827d1212037c306862a81bf01544a18997132a00ac02089990eb20e1425b889b01be06641a483f081bf00a447b80711169033603480550056080c470810d04d9031e015820311c20f7c0e9898880d30f9c0158413005600a402f83df0371015602a83df00d1015603480550b0600ac06382030bc627ba063c02b00523cec1ec82990c1502fe015801b018e12c406040bb885a107c33786730bd502e6474827d129102de475827d1295015602a8068812708ec40240698b0600ac1368203076d01561f5805500d215f433a81d1124501a62d2805480b701043708b9f17421b9a02ac2330056010438b802907d60f9c1ef8f3b0406043420988e911ce0174328888f01d20bfc4218d2f0afa19d4469834b0fa900ae02a804100d200ac02d874f0e9a02e202dc05507d60f9c05d87bb03fe0c3408680bb00aa01a44ac8041012601a44ac80bb03fe01541f583e70f760c3406682ef122e0bcc479895b069600ac4b08a5312a100ae0348055017600a415380410e7e1cdc39e802b00b60862034c05507d60f9c05d87bb03fe01a4020802907d23ddc204805b016e1cfc39b873d0e620c3426280cd0ce60bbc69380bf06ee323a05bc055005202ec15383e707d61eec2168425016e0c4406f818f0c55037e06f804100aa02dc3a1842d08560d941f3806908122eac3498dcd0d6e1d3c05d841f0be203ec1ab830681f70f9c5d583eb0f7607fc07d825d191d03ee1ae859f132e247c1a1835481bf22cc05bc0bb03fe0fac1f387bb061a00a47bb805b00360bbc05b40bb802e0f9c05d80fb00aa010438b83e711ae256432085ab12aa254c34a837b0b6a24144b085f50c420e340f1808f12b6245c7a1860310b902ee02a80410e9e02ec3a68217017101a602a8041002e0f9c0fd806906f6037c3a7874d01f602e206fc1fb07ce005c07d805500d20dec34a81fb01be17440b48c7b11ae256448285ab04fa254c49c81e303de043a034c1fb00d227740fd8217802e0f9c07dcd231eed01a60fd816900aa037c2e8862b175e0f9c1b28041085a005c212874f01761d3405c861f1eee01a434b80fb04e107ee0b4805501be174431581fb175e0d94020842d08560fac21283e703fe1eec066830d0e8602ec30f86931392373206fc1fb175e0f9c64f805506ca010401483eb004e18842f186e71962164c2c489551312265c7bb80df0b5a19643a780bb0e9a23844a182e712f6016c44d82f7033e1b241948343060e247a0fdc16918f60f9c64f805500820fac0fd80270c4232c42c9858912aa23dc10b88e10b5e09fc4ca874f1285085e1f38c9f07d6010402a81fb004e18842c98cb10b122ebc1b286e7083e10b42f882171166265210bc3e7193e010402a81fb004e1884658858907d6164c01489551eee016c44d8baf06ca1b9c4cb88f7083e10b42f8816918f61c5c32880e9108634bc2be82350cea096448f41fb82d231ec2e883df0aea1fe20b4c3e7193e015402083eb0c4a189c0b48cb10b26009c2c48575131107c60aa8324817b239c486827d128d02262dd802d0bb101967ad8c2480ab255c05e831b00aa255c0208029085a10ac00b801b07ce1a0c34986970972127c39c87451b9a) (ReplayFast.packedGroup 6 0x1a67ad8c94809b1a7c3f58cf319ea1f6474281e90cfe102c21d8f590fde1dc43f68dbf1b4a057c0b080311dfe01b42a283e1004233c4026806904120634265424b84763fe2111c6c71b65085e7ad8be4842b1a8c60742038d4630420fec4370b8e341a0fdc3ab1b4d00ce34f8773006507de7ad8bd6806b025401a41e7814e3bd20f1cfd11bae37a20eac06f1e0d074e22a81968073132440d4017802e00e20e8c0171cbd06ee00b87508373005c75241b5802e34220d9c0170a3d06c600b8db88357005c751419f802e1aa20ccc0171e59065e00b85ce8327005c680418f802e10c200fc017003d061e3f58fba81e3098c00d40bd802e192a05dc0650f5201940788429017a03c408180bd01e202ec11f8e5304c6172c76582ad083a217a0b4c56d0c3d04363128ab4817705a462a80310175040e11f850e81e303c40328ff2819721342ba900e80cb019405080bc80cb311c032876301963152029c6c10a7a014c2ef40cb802e019421a80cb020605a42e58f2d00ba316c61281650ee9040e629816920163174145802d9712317c016901f1d89019662380f10196029c0328c5502d2090c0c28409029e01f420e85cb0062110422f8f310fd6094467987d91bda08ac776850907ea0c7400c81cd02ae160c2408103015a187c34282ea80cb4034086816918aa061c2668064830f01b40c3877718ba054c62f41879ab2317a086c0cb021a3192092c3151bd903c6078812518921efc6288c4d081231dc363843b08be1fb46ba80931c4904960928c5902d231546298c5d08121b1c145844108be1fb46ba901f0bbd05a60658c08824f1fcc42641258f7e03c60788c468223170408840f181e2032c0748c5918aa302461289d318a631742e586c7109a00c421d84cd0fda1fac6df8cf30fb234442798eed19ea316c29a854302ae09441fc870b18c1046e363900e81d303c40658c5518b2302461285c101d23a7c0958c530812213410387eb011e34446308c5b022318840ea410f9ff608e4016410d981a31cc2048e5081e303c462340fb87921b0c2a189ae81e331540658c0908120e0c62f40ef8d6a08ba074c23518a5037e3c68e3481971eac06540d78f4635d4067c239016715d410380b28197032c3e880bd817a2f6a066d00d1365032e06680cb017a31546238c5f17b6033c3d48c58819f0f840678c2516de3d6c62d8c5309923fec5398824819f16ec7f888251bfe3fcc62940cd81963bd40458c6718ea18ac2cc8a26819702f404a8bda818f171c3f440bf875a0a1a05ecf0d18a902ee4038c5e81731dcc71940b78d8e176c20a901a8167177c0028343050d023e80983ad1b3902363668e7280d30acc15a876080c70dc44f3405d82a227b426b805b802e02bc0928389030e088c72f40558efe0352020c017074240ea019c40b19fd00ae21d830b109900a601e845108220ffa00ec23106ae08aa00dce8d0455005e020802b002e006c3a184af116600ca00dc01b0c9e00a42e881bb003a262a019c01b0066263c32f896c8067006c32d865912cd00a600d864f002e1a0c01580410afe373400e898b03761b34257899d0cb625aa00ec01b002e00ac32f84af12d5006e00b8041003a006c3a387431289006e00b802b0082006c01480330e7612bc1334033803a252401980170d0600ac020842b083e0fac1f483e7095e12d434984a309fe24ec49f875b127a11942738d270d0211b46508bb3176224a43fb8dcd0d421db419c85870b26250a019c01700560104215841f084a12d43a78737127e252425784a309fe24ec10a852909ce32d2014c017097600aa00ec02b003a0bd417b8203002e00ac25d888e803b00cc00b828f005600a4216801d00b6017c02a405b802e0104397874302360e9417680170cca0a3c341804103761b3402d85e9019607da019c0170d060104216842b00660adc3358dcd00ba1cdc35b8017005612ec257801700360c1c1ac80c280bb00cc15b80170d0619ac6e6869b074a00ac02083eb07d212d4251875b03260ce4693802b002e12bc25a84a300ba1a041f583e70b2610ac20f84ff00c632e46538bc7197e120c24280690a6e32c2034c97b125e16342c3883a80c700ac00b84af096a128c02e868107d60f9c2c9842b083e13fc25d89930b1216142c58ba519463284031892f112e25941bf80cf1fe9018e1f38537193d01761f583e70b2610ac20f84ff12ee258c4b7897309ce32842c48cb880ab0c6411840338056005c00d8110802f00ac02e8063002e01040468757093a0f9c02a841f085a00cc2f580690d0e16d43828dcd0c9e12dc209804b0e2e0c3a046c055006601041f583e70c42164a02ec05500c6005c020875f06f61d6202ac063002e015401580410e2e00a41f38995132e250c32882f9011a25ec209869100960174424889b0ed2067c7a684e911960a4c4b9408d80aa265400b894305f2010438b8063132e1944015849d12e61a444218d4d0a8e12a44b44069938e00ca031c0170066015402d8063128601a415b82b9123e0cac498406980aa018c034897b0066010436c842b084a1b9c3a086891b0626644b9850d177901a602a806300821d244c940638066010403182f0802f00cc02083e7002e1d2c0318069024e34c40dc40698082005c3a580551325005e019802b008200a414e80690e7e005c30584d2802f))) (q (ReplayFast.packedGroup 6 0x17040b48247138e07f477a8e9f1e5e3d14336857d1e7a006c37886430ace15a47b88017023a09c400f869700ae01642ca4169886e1704127903d0bda3cbc1b08336819700ac655827b00560fb406580cd88263ddc10c8279201a32441238235156d032e3108437019a00c422385c100560fb46598207048e3a7c77a812b013e315c0fa83b5201a32440d6823508862bf47278cad0366094409e845502d2032a066c5d101990a3e7a2828c836706cc2b1428d8c92138c31f857c84d302bc00f40cd84d203340158cae850b32440fd9007189509e6105820717c109a60158c1484ab10dc13a425388ea3c2a114c12f1aae133408b8284842b15547be84c10d2e3b0a0f7c53709dd071e26683c483831714151415f88f6156c0e341499ece3d8207cc10b01f2382201cc537007100ee01d8278824f132429b89af1f7504462b681108207025c6c240d1841a3ffa065c4550362172c07740b38aea2fba04dc31503b502662a280ba809b104c4e7402b881200ac7e48f0d009a00ac3d480991bba0284607802b0f52026405083ed013602ec026877502b2309a04cc09b009a0fb405d802b0f522f5c5ef80990f062f5204dc04d0056347470e8bde809b00ac7e4841b0876117c3f987b50fda1e8c6ba802b013602cc06880cb1bba0132065c3ed017610ec22f87ef0ee21fcc3da802b0ec6032a068cd1d1b422f52059c1030876117c3f58cf30fb2142433f83f51dda03440188f3104a6095401589ed046610ec22f87f30eca1ed43f687a31aea02cc0e04103806201fc04d802b07da00cc05d8eff074e32f2019c4350ec600ca04dd00b005500ce0a48dfd1a9220f2015c409006600ac04d80a108521eac76b827b02be304411f83df13f608ec4ef409b8f563c345ea4033806631f40818cb7109a1fcc3b287b50fda1e8c0158c1707da07cc11b82a703de026c05d4103806631f41f6802b182e26fc05d900d1926081c4f087b5024d00ce01581030065080e11b86ca83df081c7d880050b6e0a1c32b82f305820ed4170403387be00cc0f7815f181e15d47f641ef87da21343f687f31aea1e8c3da804d013602ec0f7812b027a053c2a2884d0fe61ed410389e1192e08dc14c828e83df0254722807704a208cc14181ff13b5026e04a8145013639141508076809b306c4fd8237040e177c14380b3000a1ae41d28c1104860afc0a7837c8067013415b83ed082608640f7809701760fb41038033056507be10389ce820700ac806843b07da040c0a280bb1e1e1fcc3f787b50ee207bc10a87f30f6a081c4f0820283df08a41f680cb0175040e806843708760fb40f78e5520a202ec6078c111e1e081c08141ef9eba10ec1f6804d012e02ec78787ef0ee207bc114c9a917bd07be21d8f0f0fde1dc43f987b5201a032e4d48065840e27845f2404d981e106c5ea402b80ca0134015803103de201c1ef81f319723c345f580a10852287c649862504760a7406541ef80ca013401583ed05163c5405d8ecd027a31144ff87790ee226a47658bfe80cb00ac026806482071fcc3da89e080cb32dc5da8c7d03e621343ba82370f62283c3f687f301a20e2c06582531aea1e8c3da8765016607ba026c02b07da10dc02689a71c5a3b5c78a813d00ca10ec081411184c60ab4672861682072fac619802102b2082c2f940e9840e2782026c02b18fa403464983ed040e3a7c3df814501d230cc4f08f0313fd00ae0268111005608a442687ed1aea36fc01580a108520fb471f80bb0a8a3fdc2ba828d020630aa114c04d0062201c08883ed004e330c5e28229028a04f405d8ff7186d08a6050843b07da01e420e842304d21fac7878f97017614d407e8229039107062ba81ef019500ae018880707da0ad442687750f62283c01587ed0fe6055c068838b0d0209442c1858d1b7e35d43d187b50eca070405d85451dfe3fdc2ba828d055e08cc11b80931f6a309a157c5750bbe17642dc81ef19062e5c63f41ef840e0a1c00285b705f20abc52741c187be051407e809f038607040f7904e856b00c440383ed004e330c4268a0f00561fac128858319e63bb42e58b9704d232f420e81631caa02ea026c2b500620fb471f80bb1dfe26ac7fb804d02ae2fb478d8bd6856b086415a82b79e1a2f7a15ac11107da081c3b382b388262fbc149c3df159d04461598031100e403421b843b07da3b5c72a80bb0a8a3c3c77f89ab1fee1fcc3f581570f6a1f9c67987d919ea14241288583056a31dc14985c118fe1154088861f03f6321437c872c856b00c4403900d040e278464a82b50f7e30b215ac437037230aa159c43707da0acc4d38e2d1e2a04f40328ff7009a2f5a159c07f03cf3a7c0a281e68553051472142a788362faa151c4db031d0a861198e6c853b275c65d42998fea1e7c3f987b508b200da149cc291e36323210bc21717ad0a3e21d83e118563f7464c428d8d8e175c111428b886e32da142c46509e6196c2b5427f85d20b8c0bf8d9684fb134422c81b084db116421a84d10361066621a85cb0331099e11989f5012507c621a81f084bb08144f041fb83f632141d78c7684b30ba4171817f203107a63728478831b08ec36381330bb90586363854507a61fb46df8d751c6102b624880ac828302840a04037812a00dc6e08db504a2055c141866303450506124814100ed057e60d87ab1901) (q (ReplayFast.packedGroup 6 0xb862dc80be82233eec3f5802b0992044403f8095110622047b7885105cd04461ef843d022230244fd8a51046e0bb458841119f761fb43d187eb099210f414682e105de104408842ef98be077676c823703b904467dd87f30f6a1fb43d18d750fd6132429b85cb08a202fc6d681111eb6033c62942e19f761fb43d180bb05c23b6414e81dc8293034c0ce814903210bb61218c1085cf329c3e88c128293027c441888102923f1429b8a1907be287c2e98a2f0ac21bca170c0bb0056090c7ad818105c2300c11b815d15590b860b182e084471bcc517419d8322034c0ce8cab18ae14ec11b84c907be15d458882231f110676655809f046e0f7c2ba819d16223f1464886c716d60c0c07e8145206a2a6c0988c3085c71ddc04242238446203c80442e1846e2ab2168c2d105190b7e1ef819c857b0094102820305790b6e10c820715c90b4666c85131c5d0b3e1c085b0859b081c2ba8e0083bb081c2ba800b00020772163c5751df5060e1688182833b15d47c1419b875634ea069cc7f197a034c0c8c2070321034e656802b01a60b3404f83df209d034e65e8c5b01a62fb4106819187be08641dd40d3995a0b3c1ef8575143e0b7c16d82c7162201c454d8191033606745598a3701a62ca216fc57516ba0b6c2ad8cc085b7306465a8a89183232d4034c0690ff630d2167c02b012a214465142cd9c563332002d0090f4e0012163c233047227d464a42c184ae17f215cc06918690ade2ad8f84856b114406dc0db03610ace2268ece855f091c0a18d7c841f12042c18402823b058c70a8ead023907ee1ed81fb164d033622980430df610f429e87eb019a083c3f182510b0635747b68404819b114c021853d08921bec3f987eb041e20d43f185831c4e101420c80cc854f00ac63c42a39dea027c0df42a197e21d9c60e40bd817a3d5c202429d84f6024a145c4450fbd03be21780ee83d310cc0f441af886a0a2a069c1af01a506561b58194851b01b43e24285802e2e5a10ec43f1fb9074638b89d6831301b41c340f183a20622030c3d707b60c2410e806101e107be05d8c62833f032c6028c0a826f044460c8c5b02b230d2088c0cb1812057460040e181c214fc64540f183863e4c0e440ed88fa032205ec6891f7d01ee59585a91651005e806807b002e091c4d987bf022206fa03dc01701da02f403d80f101d902f61b280bc81db40340f7900d06ca10dc228824d1422067c7348e83026e0a14146407b886e091c03d80ed014d02f621b8e8308a202f42e08623049a28447b989f71c0e163c6a842999eb630ba0e9c3ad1b3d04de21b85c108aa063c0e98623049a3dcc09b416982d238ca088c6230222384a142c24d0371018e4ea8abb158a01c452e8335065e0cf45608ac915f20c0403141f582ea1c3c29641ef9366005c0f341bf886e35f44f9807a826f04dc2f68d431d0d06e609e8d7c836708344ea4187887a3b1c22e40cd8902145a05fc44119e61f8c42a8f788173009402fcd0b081e02e200bc6a31cf6005c0c384bd017a060402f8b8319223b5c05f8c7b195a30c411a815d0199061e05f805f002e170421b8ed71c1a31ec60a8cab098e081c0d98c31030e40346484187830e04bc0ac844b0a76023c7f541b39dae31ec21b80e3037232446568133046a0eac0b1853b034a3c043ce41879dca32b205fc05f1cf6315a047c7990f2e1e2c6798f6880bf005c76b8e7b00be023c25e8b83017a30046088c191812303c11a853f02ba081c7d890011fcd023e76b8437007a302460b8c0f040e02fc60081871822093c04741878a8a27843d9879b1fd63b9460c40bf9dae303c21b80e30372304460c89e11b323eea02fd00b002e10dc01e805f049e038c047d03d1dca17047068451051e3c842f8819f06c2138c23384050c12076a02fce7b002e017c2e084371c1a131c76b803d011e274c77280bf080e35fc2408187186a1fec65a40bf817e06cc61a8ff7196906ce3fa879f0fd6058c29f8d11034a30ac1d58c26811f39ec00b805f0882170421b8e0d098e3b5c01e81b9011e101c6bf8481030e325465a8c7f040e27846cc83d2830f11040c38819102e1ed43f881b307a603a464941b39f7631f2047ced71cf6005c02f8437037202fc3f587e30fe61ed42e08e0d098e00f42088d7f0902023c0c3c44102c614fc28c40bf9786371c65a408f992a03a463f405fa01a3b9402f8c2518b2274c62d8d11030d017e2e084371c1a3b5c2e8857f08a2038c0dc84e109be31645c68c4718a6316c11a820700be3eec20387f30c0e1ed42c780bf0c9a318436c82471efd017e76b8c47040e08d40478c610c42091c77a8b0100be2aea00bc1b3002e327a0d9c0171826403473d81bf002e110463c8e9f0256091c05d8207191e08d47d887ad0f6a1fcc1e98ca1017a280c0d98ca2837f188c1318241055a3a042b681cf1a1a185c22a8f271cde34b436c857c824b0b541ea4119824a046204dc251013506ce6888c2e835b04241e641698fda36fc0f741378b8211540df818e815b05bc056411d8a823bca00bd00b002d03c63b189b2819b033474f40ed829a3a7a066c2471dea27dc6b382851551032e0b180ec809b3ddc0264059815e04dc711405782ca037a00bc0170b8210dc1268e69142219b4078401b814638b200bc017005631ea00bc27b00560fb406680cb086e) (ReplayFast.packedGroup 6 0x93421b806f099a03ec60f8627087e0ff43f687ef0fc21dc40068d0a832f052c0358545087e0924806814f183630dc01282b3099a05640978777011e069406f8dbf074a0de2035c5451f6e1fb46df8d75032e01ac82d824b1855065e124814f085201f421187670a8a3edc3f585bb087e300410e812f1c3222dc18a82950459064635e87ce82971eac3b3814b10c6306a0a5c7ab087e3d6c3b38c0902c2304202fc7ab00be2fc471f801717de2f542208bdb02962f940b0c23b02c1052e3fd81f6821b132473f405f8f560a843d5805f002e02e63b38c1a80bf1eac02f8767002e028c27283df13f608fc7298e5904c607340a582ab18221894363823b0de62c5202fc7ab00be02e40868c5e8223171c5c5410d983a009472481108173005c0c88c1b017232f202fc7ab05421eac3b38c09021a30640cb8fef00be04dc60087ed001204bc3c58eb6821b30240cb8c011fde1fb46df810d1bee307a0cbc5450ba227ec7f787ed031a0ac46084191802e306c62e819120b630da0c8c01709ba306c2078ee71b4905d612081da82d31d9c604411189e2307207ec437048a171c0fe85f10dc20372078cafb14d601c44f240d99ff6095c41687b701b1027e099853b013d02b610385751ac5027e0b1842701a901e6227819680c3027c77a80611d26027c77a806101ba03c43158109013e01e403080dd0ac2042404f8fc50b960d941e781451bb202b46c983d102ea09c47118e411a2a0a1203cc561028a37641e8807881bb18c400b862e80c339ec03040b7816e105420c89af08b501ae60881c7180101860308d1d013e3f1438b81d10445018603580dd0aae027c08481451bb201dc0e48175149203040098e571cce3f14030406b80d60372078c09f022101ae2ac809f01fa05140e483cb0212156404f8dd913820f3c6e980ad028a01ac0ba841d0846364c0e483d100ee363c72081ed03d608c414b8e951e9620343aa40ed858a03b206ece7b01a700040038c8080f307241e180f0806f08a47eb400781a6000464280dd000e31ec0c88c470a7e10f41b28b9b18fa156c21a816900ba010c7b5897d0fd61f8c03c8c27099e3f5c01b84811906054479484d480f32e6c03c419d890200a20b4c4110ab6054415b810520460c1c74840399eb6309a003c0dd0002034c0b48c7b033a311c7f48bdf087a13241e987eb0072320c003805e807310f41e987eb0fc6010c01c419d81a6000406e816918f6067463b8c4703fe303c76c800d099214dc0368fe30ff63e020ffc1ff181e2f7c0b1840f1b4907fe228843d0822303c6d6905c833b1b1c0ce8c070266049a0cecc471c2236fc1d9402f889614ec2648e11005e20242dd8e7e82d305a400082a6805f058c2648e11026620244088cf30fc639fc3cf8ea71362021428d85bd034a00bc13b838d075105a60008c7a81bb03740008c8518f60d940c88169173631f40a681ff012e3d1c135819c83ff2f7c0d6c767181d05a60698001190a037463d816917be06b42b085371c661fac67981ff012e28620ffcc0f13d63d6c6c641ad881e2f7a0cec09710b20f446bd416998ee2f7c20786c70a6e132471981690fda11ac6df81c709e6309c0958d9083230a9c63d40dd81a6000406e8c8480d7027c0a280fd00d503762b08c7b1c56027c68e80dc82ab102463c40dd805603746434111829606b2078c0591c46006407840dd8a6e2862016c68708050006000876301a600040168caf192e044462e83ab1fbe30dc0ae812d02a20372088ccc5005632943d48097183634745f784e5035e0ad415e8cc280f3135c21a807881bb29d46fd8a4680f3114c6f280dc80bb029c3d4403792fe3f8a016c19102220004069802d012a10d468e8bbb00f209d409581550466361404a802b1102220c02e853f1ed61fcc3fa87b50f3e00dc2298c8f1fd630ba02ec43d184a317c267901f0f8d00b60008763022200ac0008d1d086a034c14e805d030204dc0ce8aad00e2291c0ff8221005a3024608812d180100b614e8d1d087a00b423087eb0fea33cc3cf8e2f18be30e47f38c98805b347429f802c8443172c2288e0d07be131c55989fb203e14fc7b580bf0fd507fe05d8c8f025a30ba02ec0011a3a01720cec181026e2712088c0010222377460a41118002034c088807f07be15d40ce40558a7e01520f2c1ff1d5102060658080833f112c267812d011e3f9a0cec05d0302067c55941119a3a00060698001196e33146578111033a317429b8bef041a103c6d887ef0ee2014407287f30f6a086416d8ad313c212a464b8fd1029e30dc0978a5c833b32bc2b0853705b505b671d877f1f6d04466578111183632bc0158ca5082232dc29b843d099211843f587e3012a0ec2088c02b194a32dc29b843d0992044462e816300aa330c22884610fd60b8473f4111805638ac652405580aa3eda005cec11fa10006069819d022205b462c8f6b0fd61f8c67987f30f6a00ac6508a7f087a08dc0008beb1c2a081460b8fff0086324c7ad8243186623ec47c84cf1ede206c65c400198b200ac65080011fd2305a000cf6b0fda1e8c76c800b000207cc6fc416d805632845db823705322fac01082050872305c04b845300863d1c42c89e313aa148c135822103ca05b41218f2513e2324a14cc02b1c5632820a4ca510ff60a64647411181a606740a481110321)))) (q (q (ReplayFast.packedGroup 6 0x56c70b40b584a2160c1304051800e0144026827b1eee104c10685d104320a4a028c007016a10d4068814d019a1104106840f08be1fcc3f587ef00fa1ed4679877104660a1c7b28051074a055c072855d0389033605a80d1086a033403c8451000e0834026827b0ba208641ef89fb15d6036c06e40d1816a001c13d80cd00b902d63b380cd182e03342078007041a013413d85d104320f7c4fd89d1046e02d40538ab91f7601c41218c1914b630447c381311801033606680e7081e001c03c804d01a203f40b6843500f2040c62d40d1800e03340738435081e010c03c804d0abe02d40268007053a103c6e3845f192a105c0688fd319dd05b621e80b508bd03f621a80430abd039e02180cd000e083403c804d04f6174410c83df01ce405c14e8c530aea316436389d11572001405680710682296a073c40f000e013405a804d000e0a7420785d11fde117c0f98c93082e17647e980d0819b001c106827b009a174410c83df0aea08dc05cc243157102d63f787710fda1e8c106823700420b1a035c23900d501e602685d1000e09ec31582190ba20b7a002c237000901ae52881330829018e65c8fbb197d0136015804d00c62f9a026c02b00c6329480580070056018c00b804d19961d9c0358079081e081400b802b10561fcc3da89e1201a3272026c063000e09ec10c820d002e00ac65080b51eee104c026867d15a6304c31780970aaa026456640b58056328465185371f7605b43f98c130f6a00ac80689bf191e097405d4079937e02ea032c0971e31018e0318bef00ca05fc003406580ca018c5f74065a016018c03c8bed000e09ec4df8bdb1ed61fcc3da80fd00c901e603c8ef117d501e60038fa7002e2fc421f8bdb07a61fd43cf87f30f6a151413d80b517ca08d40bc406380c6033405c4063800e09ec10c820d019a0fb401383df0366103c575809715a6407c2bb80e715ca06442a48545091e33140d78cb70a5601e426881d703e20c9c64b820300c5039e25484b7093a2b745198ae101ce1194244880108e10336003827b048e06fc12389ed000e09ec0c380cd01fb114c0dd8f5b051e03f2066c2470372114c0dd8247000e09ec066418788a610dc12385c7002e001c13d8ffd00f22e2c05a8186832309ec0138cbd0a7a0002011c823135a008c2c18d031da20b02066c28f0199061e2bd8f7081df171c72540cd886e114c00b85c7019a06ec07785f082ff09ec0f34179875638da077c6ab0086114c07784e308ce3ad20afced11c35043611d8a6881f702bc09e8ecd084239741c48eea81a7043482e40c79d020a5406340778c56034a02dc13d13d201dc210805a819b005c0218457091e10142bd84370382091c2e38f71016b091c4db8457002e010c24784051ce203f2022c43d18fd01063428040803f123c2994007800e01145ef4007808a001c00b8c81019a31fc05a801f18fa08641ef857504162bac4e880dd012e156c623853f15c5033605a8045000e007c1368c7c800f01141538045016a007c63e800719020d945cd80fb18fe320c6d08c470a7e103c23180cd190a05440af4007990617441d38c7f1b42311c0db8006806f113c369814d006d02d60d68045816a007c82c8bea806f011401b417180562f9a05ac7ab003e416410940458286135c05a8435089e123c2a78b8b044a360c77081bc806f10d4227848f09a209fc0eb8037031e35b41d1804502fe0b94246412782b23abc76740fb8866114c26881e903ae00dc0e0818f1d1e05f4129871080bf055c0b181d7197d00de2a786dc805b1a24016401f80be2f7c00f805f054d007e02f812708a6007c00b8c81081e00dc63f8fa71ffa311c2c180fa828f114c0bc84dd1aba184c2994037881e005c6408e330fda1fac6df878b0fc600dc6238e1118ee09cc7ad82431bda3f946134037899214dc21e801719022e6c1b28097009e05c41d88c27038e051c63b401f824e114c021805f190610fc01b8fa7091e311c7fe854507fa160c2bd87ed0fe636fc3c58835030e309c266812f09e61ae40c881571f5e02a400f41918b06320c247843f1aba094468986110bfa180464086f914f614b42aa862e830f114c0bc84dd1aba14cc1288fbc806f320c5cc8c7f0322311c0e48c2702ba132429b843f081e0ff40c387ed0fd60c8437e8dbf0f161f8c2df8036839331fc0c88c47190610fc229804307fa1fac3f181c902ae0d3c24084050af609a20e4c043039235720dbc0cd036d07267e6822704d1064663f84c90a6e320c2298043012e26fc64085bb10621bec003c62b000d049e02f81ac805f04cc093802e821b33cc0b181910219065e2e3855283233b4c7bc41399ac204e20b0c1d50fb503ee7f787f30eca03ea093c6bf024d04e621e85371dc503ee10585b280d7308c00b8c2080bf017c03580fb014604e47168bee8273017c03580fb027208fc0b08be5026208ec12588251fe2051445141619e6603ea09cc23f01462f5c09c807681f71eac5ed8bd50ff608fc2a28b7316ee2f5c10b813302c22fb426483b301f636fc5f9802f09e62fbc35c84370b8e373a0b0c02b17ce10fc26e844f037605845f7406b9c7e1eac03541698aaa32a2035c06b02d1052e2dd84cd087e3edc7f187ed0fd60f941f18dbf1c3213cc69086c5032101ae02f814b032e1d9c27289d300d6151460d8c011822) (q (ReplayFast.packedGroup 6 0xa600080070d4600a40118001000e00d476b802f00561fcc3da803701d2304201bd00d000100d60118001000e3b5c607402f800e018401180010d463022015c02b000e08447b5802d99423b9465a4027937a2a9a011c023005a00d401780270002005c6418cb90a8a000400b8cb9197e018c3fd81630fea30e43cf80e31f82326201ac037005e00b4011802b0002005c6538cbf1706017c29f8034806f00b40138001002e320a01acc99033e0abc61c402f805a00ac0008017000e3b94653402d805a009c0118007005e095c01a8ee500aa32d42a28044806b00ac220800119420f4c05f87f301c61ed45038050805f00bc01c402d804e008c0c5844100fe0004016825717060e9c02a8c95075608d450b82af026d00b600085d10afe2e6c00b807f005631e401b8c7f02c614fc0038411007a11047b58ed90fd600b40068cf30df63de464285f70dbe156c7dc8035184d011612b844108c201543f98cb50f6a1fec50382b88073110463e80d318fd00be015800118fa31e43fd84370222309a016c7f30fd620d43f19047005d008e01180cd004e00a4000801718be316462d8c4704ae11fc3df8c248053402c000402780023b5c0034023800e3b9406680ba800300b401c800704f6018462e802b194a009c7728fe9197a00040c88c1b02c60154661802907be12040118cb71426081c1da8717000e09ec0308329046a074c0fd83db093e01ea01cc007005a00ac6528655190100d621a84d700b900be2fd820f0a3900b601a802f000e09ec03083df00723fa42088045005a014c7b580470fda1e8c059806713f608dc7ad8243030204dc55540679ed61fb43d181dc80a7001c01e827b00c22e2480f8c59181208dc10380891f76317c3f687f308a235d43da8765080240242ef8283050e160c167402d800e00e47f483df082201140168f6b0fda1e8c05a80479ed61fcc3da800703ca3ffa016c435000e00e47f483df0822011401e802d012609ec03081851712407c60482370112317c22881d9008e06c43b18cfd09ae314c0c0813700a62aac630807109a9011601c800704f601845dc85751832316c11b8089197e011c0228cb500d601a2022c5cb040e316c13d87631e2632540c0813707562a9474e8aae8073001c13d8061017600ac65182370aea14fc7b58f5f0fda1fcc6538d750f461ed43e8809900e61d8c650402f806a001c03c802b019a00bc63f8c47008a038463e8c791ed615d47f487ed0fd60634607878b007231da017c007005603341ef80670caa001c3d580bb18262e945d48ca1017e00bc0a08c8e80cf001c050802b18b6328c2ba8cb50a8a00f42088a1f142a019c14d821f1dbd033600380b78552018203cc0071a3a00ac03c8c7f188e01141338c791ed614fc2ba8fad1fd21fac7af84190b72303c3f18c831e26032c0ce8518816b1d8c059c1dd182102660678050807333cc6758038812710f42208c1880f30b74003406b8a8a01aa039c02b182601e40a4403587be001c05a8061030a0e9c0598ee501760264049840702aa10245d58237040e15d47af8fe1194e32a401a855518262c2c50a85cb017e01cc0c94093800e0184772809901260a9c231802b0fda35d411b85751cb6090c0b48b0a8127001c03080990176024c02886c7026602da05fc7fb005630ba05ac0070f560e9c01580b3016a3b9405d809900f2304c2ba87fb08c230bc3f68141031a323a05ac0b30056001c13d82bb0f563ccc0528ee5080e01e4647845f0aea08ec08d40b38056001c7728ca080f310ec6e1405d82861412028c02b191d0136729885f0559008e09c8fba800f01440b8805100f2008c21a805d01662fb4003853d056a2fca003c05101662fb402e8023086a01345ea8441000e09ec03c845108c21fac2e582b503623c4c2638bd702ca037405f405d809a001c13d805d0045013603c80fd009a001c11b805117b6013400380b517da3dac3f68d750fe61ed43d1827b0ba208641ef8575040e033c1df8ab8816b008c21a827d00f102ce1d3802380a22dd45bc800704f601342e88beb016614d429b85450a862fb45ed8bf3089e123c0118bf10e1637c424581f509da05bc0798d8f05d61a5c26087590b020b0c10c83128047014405a8bd50882001c5f580b30a8a2f6c29b8bed1f0e2f5c266804d051a008c3f58f1e816b01445f580b30a6e2fb4247844f0a8a2f6c02680431386404480e8405080e02d45f840b380a22fac06d8bd501660134003844108c21fb43c587eb19e601443f987b501ce2fc45f680d7099201445f28217048639f423f81650012094408c40b380a22fac028804d000e033413d85d10aae08641ef80b3040e2b8a073c44100a22dcc0268007021e0a34266821681b701445f580cd01b6039c07ec0971ad1039e0668097009a01445f885bb17da13242298043000e09ec2e888310df601da06dc04300a22fac03280cd80a201340038bdb019a2f5422087fb14a2085a066c00700a22f6c02680db17da10f47dd8a510fda1fac0668dbf0f161f8c10b812f1bee3be430e8fa481b7114c0288bdb16ea01340668bf11386123c2038ffd0916118c0a387ed0fea2f5c6df879f025e355c6fb846b17e637c40ab8ebd04290336003805117b62ddc026843f1f6e29443f687eb0f16085c09780cc81a333cc16840cd887e16ec03781170296) (ReplayFast.packedGroup 6 0x3d6c0888ffb003e0364412813f016900c6013803100c2035c05c8f5b0f7e0af40714031804e00bc06b80b91eb61efc08880e1013e036a013c0d7017200c408880271ff6007c06c8825028e3092013c02f0062044402c80b901ae095c002807f01c2011c1238e9f028a048c0c080b5075608d455480f1004d00c602c900d006e016405c80d704ae11342dd8055007601e4018807080b3015400280590a1602e406b80830ef6205c226816501ea01da041c2571c7638bc74c803d00c2032a02cc0d701724034088809f16fe01c2004c4cd0b7611340a5818900121e448194037805e038200fc06101723fec4128cf30fca04540688e3b1ab238bc66c84c702da00dc0ab86f9003d00ee043800d0073003c759402f812602e401d87bf004a012c018900d0b8e091c2268437000a139403f89d3037e3bd40a180c7002a073c307802f045a0c540ad80df02b20162017c5c7048e01fc0258031201a06fc0a184371dea031c00a8005039e183c05880250222271c226825105220a5404181fd032e1de43bd866d0fba1e6c02c803914e200ba01cc5550eba40c2017c039005e056409a403b806202e480685c7048e1134002807f0f7e02c40518ed7011a00ec71080a58c7619142be80ee811b00c4226900d00fe02c4051808d020a1ba476b80dd03f902360e781050162271c2aa82590dd2023407740a389ca01fc77a89d30222091c4e38437022e008c01e81bf099a0564063808f026a073c0148627209a065c3369030810f05640ea82e28063155c07d8365017210dc22680930b76021c0a48099014638ac08480a501121dbc20383e10062377c0b08054810f02e407d8437012616ec2118421083a155c00280250236055c0b580550182022424785290df2040406b808704a208fc1158143002a073c3074087889a057c0434101804a040208dc52f1c521be414580888203095c2e440c1899a02e403681530eee38fc06040fb800a019c07d8f1501ad03ee13d8149028a3a7c2c88092803f113c00f40f5899214e2060c0b91c76035a05cc00500cd01f61278254809b04440498099053a019c102804c80b3343c0f7404d9ff60eac7ea4049802e024a002c04d002e001403e8093009204441d3814500c2374c00b800107be086402a807b026237aa024c061002e024c0a480d7046e08141ef82190aea02e2002c017009a040403f807d028a024c03c814901ae112c01280f500f613240028055023620dc3bb878b0f4608dc1028e4f04a236a406082bf1439001600b80930292035c03f806101ea01ec0348101138205140578fd1206a3d6c7448e9708ee0afc088864d039e09a402c820505ae0b5400280490ae215ba07ac55d08f610d409d803280fb38fc026c017009a024c03880d700b60e9c03d807d022202b61d586c7015901f602d83a700f6035c0388093029e3d6c02a812f07be15d411b824314cd016e06b8071012601fc03c816300b6044440583ab00f611ec7ef815113da01540c0819f025a28fc29a8a47032a140a02dc07100f2058c06b807f029e08dc7ad805503021d8c03d812f048628ea026c09300e2016c1d3807b01ea01540ac812f00fa044411d86c7009a026401280fb04b6037c3c784170a6238e2026c4551dca013203ec07100b60e9c03d80f500aa04bc0ac809300fe053c124842900fa0284211809907be15d41058a4514b635b40a1821a81eb0e9c03d845500e20d940348093027a3c6c26e81771d7e3d6c08881ab047604cc3638423023e01cc379891b075e29dc5348a95053e0a2419d861a80b701c4049807f00f2112c02d8099004a38543bb8dbf01ea015482c807b0a7638440938eb31aae044407280a908d61f5a02dc07100f2058c049807f014210a402d83df022206042ba823b06cd01362e58263047e013207dc315047e0ab207ac0f501f5047e385862508aa186c0fc826507821a5c08f4123824605020b6c061016505a62c081e2807708ac7b88bc9007609a209fc7e501a104e605387a90055048e0ac813881eb04fc6e2823d015e280481680f5027e0c7c21784df04be048c516822f05d23c120adcd0f0071055675780fe824f04bc093414d9eb6044204dc7891f8e026a0a5c1d50eee3c420a4c0610131051e266811481a3113406840c78482031a056c2370159020622580808287073474d40ef886e03ba02bc44b00ad0456226828c813733cc3c48087013604520a0c0cb016904961d58235050103c677483930249009e194818b02b204b40138a4301e104e60b180468003000413c413780023eaa08dc00107f504660008b7a822f00045be411180023242087c0011799040e0008bd081fb00045c740f380022e42074c0011725039e000854c81c700045fd40e18002335206dc00118d9035e0008c7a81a7000464440cf80022f3a066c00119a502fe0008cce8177000466b40b5800231aa059c00117f102660008be88127000465740898002327a03dc001195501e60008cac80e7000465940718002315a035c001182901a60008bae80cf000465840638002334202fc00118dd01760008c6880ab000461840538002310a028c001170d011e0008c40808b000461f403d80022f6201cc001187900de0008bf4806b0004663402f80023322015c00117ed00a60008bfc804700045ee400797c2000601480230002005c00386a31839))) (q (ReplayFast.packedGroup 6 0xe005800d000640540b98457001e3b6c2ab809700ca00fc7aa80070026005402080090d5e08bc08580750385003e2ab817314963a82001c003001b36ac80a81191f4e368400640038006003c0b985590936406422b801880070274007848f0ab21c5c6d581730316142c00d80010432104c7bb8ad515462b3456580e7103e207442287951f220b2416580028037003c0b985592032115c2538018801f05cc2ac901908ae003c00cc0971f51003e0b985590a5a1c3422b901901f10036094810300a2033c087840d0afd001e388817d07420242002c023000a006406b8005000e090c0068099040a01c411b89ed1eb60154121807b025e053c4fe400d801601f40074007800a01c400680990042001c00582730092035c1218f5b0ec637cc6f6805500f6072c00a831519c6055c71a878f0f4a0b32003cf5b0ec60154097807a800b0074003800508f601ea002c00b09ca006c3518004801f003c049401b80e204440568092802f08d406b40078046035c012801b046e01c40038023002e015400f807b025e01e401280270222053c0ae80110486293451d82d30305007e03880070046009400f802781ae01e400b805502ba004404c82390756202c03d81511b5e04b40ae84cf0f5e1ecc3c5879b02263aec0d040258022002c049824713da001200bc13d002e3a7c04940179fa203940d3807b01ae01e40cd814c800f002c00b800680471eac00540178016209c00b814f002e01c40088025004601340a8807a8047002c0da8004802f015400b8023004b04440248071033202b403d402380e2008c13d8011004a3a7c026862d00f610d42a8402580e204441d58a7504f602644da820514b9005e038805500463f6c00b8073004a024c13d80110132081411b824313f9009603d827b002202643708555040a08641524017802e00668068092802f008c7ed807b00d20d940058df710221e7c0d480e5016203dc06180c901da006400b4023825e04b403d801f8ec6044200ec0070015006e008820d0131000e0018166802f378c161826f00390046005800d001e1a8c049400f80161eac7f48061012a022c2e8808900ce0f7c31585750b323932006c7d10017000c03540078f56035a002c099002e019c687808908a60014123900d0f7e06ec731826b0086171c11781cf0c1e0b6422987bf0376001c35580a4800f114c02184e30c7e15ec05e400588a6171c6ae900d0376091c090822c800700140018078800b0e9c0084003801e09ec003804b000a000c03f800b00c61ea423d80a7034e00ca005c007001e002c2dd81010df609ec285800c801f000c007807a8023000c03d400fa0b2035a003c00300f6003c0a887a9000e028406b4007886a3b34003400f84f6000c03f8011001e04e2008c27b0a16002c2e8806100b5003e13d8148801b00142e880768017024c806900b0006004401a800f0eee1e2c006800b0b8e09340a1811100063b5c015805d086e001403f88631c5a274c02280c7002a073c30780bf023a3e9406683150c4e413419b81968023000c805800b1dae00ac0028d0f00c5003e001900b001a01740058ed700560014031844d00fe3b3c43180448017000c805800d00ba001403180d3001e00ac00580d51ab200b2005d00b0006034c002806304ae003402e877d0f6a281c005400f800a000c805806304ae003402e82051c761df43da900d024a0442006c01b048e01fc151400ba01a0442004c4db0d5e063a001c01f1c7e007c001800b0222053c21480a100e23d6c05c8009017211340718053005e009409780e11d663ac473280a91ba9002e005813300e1002e0388003001a002c363801f09ca003c0578329047e3a240b4810c801f02e4004c00900a9002e0068003003e002c72180e28017000c01780e10a76058c00680b9089a38540aa877701ca36fc005802f01c2058c29d8e150ef61e6c0d28025003e02e4226807f00a6060406f832d047e28ea006c13d001a0154001801f0172113403f84cd00120564047802f047e03840c0853b1a2226ec0d288090021003609e8003003e02e40508023007a038c004c009001a003a011c13d000602e422680250046014c01784cd02b20acc070808f01be1ddc29d8dbf1479008e012813d01720154007c44d00720022001c01f086e3b5c716900d022209340dc89a70256171c0a180c70032072c0e7800f0ba202e42268023004e00f4051802f099a0564047809b08ee02cc09a87a10a7600a40d18627209a03940cb8571018a3c7415f817503c209440018734804f015401080250ba202e4226807f099a056404d80df0f420c540ba8295052205ec2b881e106562aa401781808047007c21b8ed71c5a4034088824d0372269c09585c70286031c00c81cb039e003c2e8802f0172113409b8123004633cc04d80ff0079008e05c844d0f2e1e8409a8023008e02cc05d80250042413406f85710666077a011c8090f2e14ec0d28011868e37d2007c5d106ca02e4226806d00fe03cc07e80e9004630940178025004202d409181810102015c68884f50eee1dec18a83170f42003c055881702ea03d414a825f0522017c0bd8197020e15c433686cd0c9a11dc0628011057e082410081e10f820cb43c080eb1461007e05c80d704ae11340138031003e3c6c0ab80850eee35d47fd814c803f00c401380d70172) (q (ReplayFast.packedGroup 2 0x44404c8001000a007404980170006002400a820d000e01e402a806f0016019c007800d0aea112447187c68003022400280b707da104c7bb800d00022dfc1498092802f008c00b400b9ad2002a000c02300010056027800a80273684005400f804618aa006c0230431002604b800a800f04dc05f84cf0089) (ReplayFast.packedGroup 0 0x100260012000c00116fe0012000c011000200140048fc48003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22922 : (runProg 6 (evenMask 217) (s22922,get4 s22922 0) p22922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h34 h38 h52 h56 h70 h74 h82 h85 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s22922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z992 18),(R Z4861 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1814,(R (R Z7058 u34 34) u98 98),Z1814,Z1814⟩,(R Z2831 u56 56)⟩,⟨⟨(R Z322 u8 8),(R (R Z4033 u8 8) u56 56),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1222 u8 8),Z5155,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,(R (R Z7649 u34 34) u98 98),Z2170,Z2170⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4364,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1421 91),(R Z5469 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2377,Z3233⟩,⟨⟨Z772,(R Z4660 u56 56),Z772,Z772⟩,⟨(R u27 Z1558 27),Z6008,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R (R Z2593 u82 82) u98 98) u116 116),Z3432⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3763,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u85 Z1070 85),(R Z4891 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1891 101),Z7142,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2887⟩,⟨⟨(R u70 Z391 70),Z4124,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1243,Z5190,Z1243,Z1243⟩,⟨(R u108 Z2256 108),(R (R Z7735 u34 34) u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z660,(R Z4456 u56 56),Z660,Z660⟩,⟨Z1483,Z5693,Z1483,Z1483⟩,Z2414,Z3271⟩,⟨⟨(R Z798 u8 8),Z4724,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1597 91),(R (R Z6496 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2651 52),Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1125 85),Z5065,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1962 37),(R Z7372 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4196,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R Z1330 u10 10),(R Z5348 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2272 108),(R (R Z7762 u34 34) u98 98),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3173⟩,⟨⟨(R u70 Z705 70),Z4532,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1512,(R Z5775 u56 56),Z1512,Z1512⟩,Z2445,Z3300⟩,⟨⟨Z824,(R Z4772 u8 8),Z824,Z824⟩,⟨Z1641,(R (R Z6558 u34 34) u98 98),Z1641,Z1641⟩,(R u101 Z2729 101),Z3572⟩⟩,⟨⟨⟨Z187,Z3886,Z187,Z187⟩,⟨(R u85 Z1177 85),Z5086,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7452 u34 34) u98 98),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z558 91),Z4296,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),(R Z5393 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2322 101),Z3199⟩,⟨⟨Z732,Z4588,Z732,Z732⟩,⟨Z1536,(R Z5853 u56 56),Z1536,Z1536⟩,(R u108 Z2480 108),Z3317⟩,⟨⟨(R u18 Z908 18),(R Z4808 u8 8),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6821 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2790,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1003 18),(R Z4866 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u52 Z1824 52),(R (R Z7072 u34 34) u98 98),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2839⟩,⟨⟨Z334,(R Z4044 u8 8),Z334,Z334⟩,⟨Z1229,Z5165,Z1229,Z1229⟩,⟨(R Z2194 u44 44),(R Z7661 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u108 Z609 108),Z4404,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1425 91),Z5479,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2381,Z3241⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨(R u27 Z1566 27),(R (R Z6309 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2600 52),Z3441⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4895 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z7341,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,⟨Z1247,Z5211,Z1247,Z1247⟩,⟨(R u108 Z2260 108),(R (R Z7740 u34 34) u98 98),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z670 u69 69),Z4472,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1500,(R Z5739 u56 56),Z1500,Z1500⟩,Z2429,Z3280⟩,⟨⟨(R Z803 u8 8),(R Z4746 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1618,(R (R Z6535 u34 34) u98 98),Z1618,Z1618⟩,(R u52 Z2661 52),Z3539⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨(R u70 Z1135 70),Z5070,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u37 Z1972 37),Z7425,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4228,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1363 27),(R Z5369 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2278 37),(R Z7775 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3180⟩,⟨⟨(R u74 Z710 74),Z4548,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1516,(R Z5779 u56 56),Z1516,Z1516⟩,Z2455,Z3304⟩,⟨⟨Z829,(R Z4786 u8 8),Z829,Z829⟩,⟨Z1647,(R (R Z6562 u34 34) u98 98),Z1647,Z1647⟩,(R u101 Z2738 101),Z3579⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3984 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1184,Z5100,Z1184,Z1184⟩,⟨Z2112,(R Z7462 u104 104),Z2112,Z2112⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4308,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1392 91),Z5403,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2342,Z3203⟩,⟨⟨Z752,Z4604,Z752,Z752⟩,⟨Z1540,(R Z5857 u56 56),Z1540,Z1540⟩,(R u121 Z2523 121),Z3337⟩,⟨⟨(R u27 Z954 27),(R Z4823 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2797,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1021,(R Z4874 u8 8),Z1021,Z1021⟩,⟨(R u108 Z1853 108),(R (R Z7118 u34 34) u98 98),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2845⟩,⟨⟨(R Z350 u69 69),Z4068,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1235,(R Z5174 u56 56),Z1235,Z1235⟩,⟨(R u108 Z2203 108),(R (R (R Z7689 u34 34) u98 98) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z621,Z4420,Z621,Z621⟩,⟨(R u91 Z1429 91),(R Z5495 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2392,Z3259⟩,⟨⟨Z781,Z4692,Z781,Z781⟩,⟨(R u91 Z1580 91),(R Z6319 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2639,Z3449⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3822,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4926,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4164,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5276,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2264 108),(R (R (R Z7746 u34 34) u98 98) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z681,Z4496,Z681,Z681⟩,⟨Z1504,Z5758,Z1504,Z1504⟩,Z2433,Z3292⟩,⟨⟨Z811,(R Z4758 u8 8),Z811,Z811⟩,⟨Z1623,(R (R Z6545 u34 34) u98 98),Z1623,Z1623⟩,(R (R u52 Z2669 52) u56 56),Z3547⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3874,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1148,Z5077,Z1148,Z1148⟩,⟨(R u101 Z1996 101),Z7431,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u27 Z531 27),Z4256,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),Z5377,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),(R Z7806 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3188⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4564,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1527,(R Z5785 u56 56),Z1527,Z1527⟩,Z2464,Z3309⟩,⟨⟨(R u18 Z894 18),(R Z4793 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1651,(R Z6622 u104 104),Z1651,Z1651⟩,Z2753,Z3613⟩⟩,⟨⟨⟨(R u70 Z287 70),(R Z4004 u8 8),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u85 Z1189 85),Z5138,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R (R Z2141 u10 10) u34 34) u44 44),Z7474,(R (R (R Z2141 u10 10) u34 34) u44 44),(R (R (R Z2141 u10 10) u34 34) u44 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4328,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1397 27),Z5409,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2351 u38 38),Z3207⟩,⟨⟨Z758,Z4628,Z758,Z758⟩,⟨Z1544,Z5986,Z1544,Z1544⟩,Z2541,Z3353⟩,⟨⟨(R u91 Z971 91),(R (R Z4834 u8 8) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1785,(R (R Z6846 u34 34) u98 98),Z1785,Z1785⟩,Z2804,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3755,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4885 u8 8) u56 56),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 Z1885 37),(R (R Z7132 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2855⟩,⟨⟨(R u70 Z382 70),Z4100,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1239,Z5178,Z1239,Z1239⟩,⟨(R u108 Z2252 108),(R (R Z7695 u34 34) u98 98),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z644,Z4440,Z644,Z644⟩,⟨(R Z1469 u21 21),Z5548,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2404,Z3265⟩,⟨⟨Z789,Z4708,Z789,Z789⟩,⟨(R u91 Z1590 91),(R (R Z6455 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2645 u116 116),Z3470⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1110,Z5057,Z1110,Z1110⟩,⟨Z1958,(R (R Z7360 u34 34) u98 98),Z1958,Z1958⟩,(R u121 Z2930 121)⟩,⟨⟨(R u74 Z497 74),(R Z4176 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5321,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2268 108),(R (R Z7757 u34 34) u98 98),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3158⟩,⟨⟨(R u70 Z699 70),Z4516,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1508,Z5771,Z1508,Z1508⟩,Z2438,Z3296⟩,⟨⟨Z820,(R Z4766 u8 8),Z820,Z820⟩,⟨Z1629,(R (R Z6549 u34 34) u98 98),Z1629,Z1629⟩,Z2700,Z3563⟩⟩,⟨⟨⟨Z174,Z3881,Z174,Z174⟩,⟨(R Z1170 u21 21),Z5081,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2000 101),(R (R Z7447 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z550 91),Z4280,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z5381,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2313 101),Z3195⟩,⟨⟨Z726,Z4580,Z726,Z726⟩,⟨Z1532,Z5796,Z1532,Z1532⟩,Z2471,Z3313⟩,⟨⟨(R u18 Z904 18),(R Z4802 u8 8),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1655,(R Z6771 u104 104),Z1655,Z1655⟩,(R (R Z2776 u38 38) u56 56),Z3642⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),(R Z4020 u8 8),(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨Z1199,Z5148,Z1199,Z1199⟩,⟨(R u108 Z2155 108),(R (R Z7643 u34 34) u98 98),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z2998⟩,⟨⟨(R u108 Z598 108),(R Z4353 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1401 27),(R Z5413 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2368,Z3211⟩,⟨⟨Z765,Z4652,Z765,Z765⟩,⟨Z1550,(R (R Z5992 u34 34) u98 98),Z1550,Z1550⟩,(R (R Z2588 u98 98) u116 116),Z3385⟩,⟨⟨(R u91 Z980 91),(R Z4854 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1791,(R Z6858 u104 104),Z1791,Z1791⟩,Z2824,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z999 52),(R Z4862 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1815,Z7059,Z1815,Z1815⟩,Z2834⟩,⟨⟨(R Z323 u8 8),(R (R Z4035 u8 8) u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5156,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2181,(R (R Z7650 u34 34) u98 98),Z2181,Z2181⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 Z605 74),Z4380,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1422 91),Z5470,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2378,Z3234⟩,⟨⟨Z773,Z4664,Z773,Z773⟩,⟨(R u27 Z1559 27),(R (R Z6130 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2594,Z3433⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u85 Z1073 85),(R Z4892 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1892 101),Z7143,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2889⟩,⟨⟨(R u70 Z393 70),Z4131,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1244,Z5198,Z1244,Z1244⟩,⟨(R u108 Z2257 108),(R (R Z7736 u34 34) u98 98),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z665 u69 69),Z4460,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1487 85),Z5700,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2416,Z3274⟩,⟨⟨(R Z799 u8 8),Z4728,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1598 91),Z6510,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2655 52),Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u70 Z1129 70) 85),Z5066,(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R u37 Z1969 37),(R Z7374 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4200,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u74 Z1345 74),Z5352,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2274 108),(R (R Z7766 u34 34) u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3174⟩,⟨⟨(R u70 Z706 70),Z4536,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1513,Z5776,Z1513,Z1513⟩,Z2449,Z3301⟩,⟨⟨Z825,(R Z4778 u8 8),Z825,Z825⟩,⟨Z1642,(R (R Z6559 u34 34) u98 98),Z1642,Z1642⟩,(R u101 Z2732 101),Z3574⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3891,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 Z1178 85),Z5093,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7453 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z2956 57)⟩,⟨⟨Z560,(R Z4299 u56 56),Z560,Z560⟩,⟨(R u91 Z1389 91),Z5397,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2325,Z3200⟩,⟨⟨Z733,Z4592,Z733,Z733⟩,⟨Z1537,Z5854,Z1537,Z1537⟩,(R Z2485 u104 104),Z3319⟩,⟨⟨(R u18 Z909 18),(R (R Z4809 u8 8) u56 56),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6823,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2792,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3743,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R Z4867 u8 8),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z1825,(R Z7074 u104 104),Z1825,Z1825⟩,Z2840⟩,⟨⟨(R Z347 u69 69),(R Z4048 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1232,Z5169,Z1232,Z1232⟩,⟨(R u108 Z2197 108),Z7673,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3052⟩,⟨⟨(R u108 Z610 108),(R Z4408 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1426 91),Z5488,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2382,Z3245⟩,⟨⟨Z777,(R Z4680 u56 56),Z777,Z777⟩,⟨(R u27 Z1570 27),(R (R Z6310 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 Z2601 52),Z3443⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4896 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R (R Z7343 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1250,Z5216,Z1250,Z1250⟩,⟨(R u108 Z2261 108),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z671,Z4476,Z671,Z671⟩,⟨Z1501,(R Z5747 u56 56),Z1501,Z1501⟩,Z2430,Z3283⟩,⟨⟨Z806,(R Z4748 u8 8),Z806,Z806⟩,⟨Z1620,(R (R Z6536 u34 34) u98 98),Z1620,Z1620⟩,(R u52 Z2662 52),Z3540⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1136,Z5072,Z1136,Z1136⟩,⟨(R u37 Z1973 37),(R Z7426 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z512,Z4236,Z512,Z512⟩,⟨(R u27 Z1365 27),Z5373,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2281 37),Z7785,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3181⟩,⟨⟨(R u70 Z711 70),Z4552,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1518,Z5780,Z1518,Z1518⟩,(R Z2458 u44 44),Z3305⟩,⟨⟨Z830,(R Z4787 u8 8),Z830,Z830⟩,⟨Z1648,(R (R Z6564 u34 34) u98 98),Z1648,Z1648⟩,(R u101 (R u85 Z2742 85) 101),Z3589⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3988 u8 8),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 Z1186 85),Z5104,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2117,(R Z7463 u104 104),Z2117,Z2117⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4312,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1393 91),(R Z5404 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2345,Z3204⟩,⟨⟨Z754,(R Z4608 u56 56),Z754,Z754⟩,⟨Z1541,(R Z5858 u56 56),Z1541,Z1541⟩,(R u121 Z2525 121),Z3339⟩,⟨⟨(R u91 Z964 91),(R Z4827 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6842 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2800,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z4880 u8 8),Z1032,Z1032⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z7128 u34 34) u98 98),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,Z2850⟩,⟨⟨(R Z352 u69 69),Z4080,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1236,Z5175,Z1236,Z1236⟩,⟨Z2222,(R (R Z7691 u34 34) u98 98),Z2222,Z2222⟩,(R u108 Z3090 108)⟩,⟨⟨Z640,Z4424,Z640,Z640⟩,⟨Z1446,Z5496,Z1446,Z1446⟩,Z2398,Z3260⟩,⟨⟨Z783,(R Z4696 u56 56),Z783,Z783⟩,⟨(R u91 Z1584 91),(R Z6320 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2641 u116 116),Z3456⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R Z4948 u56 56),Z1095,Z1095⟩,⟨(R u101 Z1939 101),(R (R Z7356 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z443 65),Z4168,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5299 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2265 108),(R (R (R Z7747 u34 34) u98 98) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z687,Z4504,Z687,Z687⟩,⟨Z1505,Z5759,Z1505,Z1505⟩,Z2434,Z3293⟩,⟨⟨Z815,(R Z4759 u8 8),Z815,Z815⟩,⟨Z1625,(R (R Z6546 u34 34) u98 98),Z1625,Z1625⟩,(R (R u52 Z2670 52) u56 56),Z3548⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3875,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1154,Z5078,Z1154,Z1154⟩,⟨(R u101 Z1997 101),(R (R Z7434 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z544 91),Z4264,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),(R Z5378 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),(R Z7807 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3192⟩,⟨⟨(R u74 Z716 74),Z4568,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1529,Z5786,Z1529,Z1529⟩,Z2465,Z3310⟩,⟨⟨(R u18 Z896 18),(R Z4794 u8 8),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1652,Z6664,Z1652,Z1652⟩,Z2758,Z3616⟩⟩,⟨⟨⟨(R u70 Z289 70),(R Z4008 u8 8),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u85 Z1190 85),Z5141,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R (R Z2143 u10 10) u34 34) u44 44),Z7477,(R (R (R Z2143 u10 10) u34 34) u44 44),(R (R (R Z2143 u10 10) u34 34) u44 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z592 74),Z4332,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1398 27),Z5410,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2353 u38 38),Z3208⟩,⟨⟨Z759,Z4632,Z759,Z759⟩,⟨Z1545,(R (R Z5989 u34 34) u98 98),Z1545,Z1545⟩,(R u18 Z2548 18),Z3359⟩,⟨⟨(R u91 Z973 91),(R Z4838 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1786,(R (R Z6847 u34 34) u98 98),Z1786,Z1786⟩,Z2805,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z4886 u8 8),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7134 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2856⟩,⟨⟨Z384,Z4104,Z384,Z384⟩,⟨Z1240,(R Z5179 u56 56),Z1240,Z1240⟩,⟨(R u108 Z2253 108),(R (R Z7696 u34 34) u98 98),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3105⟩,⟨⟨Z647,Z4444,Z647,Z647⟩,⟨Z1470,Z5550,Z1470,Z1470⟩,Z2406,Z3267⟩,⟨⟨Z790,(R Z4712 u56 56),Z790,Z790⟩,⟨(R u91 Z1591 91),(R (R Z6456 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2646,Z3472⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3835,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1113 18),Z5058,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u37 Z1959 37),(R (R Z7361 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u74 Z498 74),Z4180,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5323 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2269 108),(R (R Z7758 u34 34) u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3160⟩,⟨⟨Z701,Z4520,Z701,Z701⟩,⟨Z1509,Z5772,Z1509,Z1509⟩,Z2439,Z3297⟩,⟨⟨Z821,(R Z4769 u8 8),Z821,Z821⟩,⟨Z1634,(R (R Z6550 u34 34) u98 98),Z1634,Z1634⟩,(R u37 Z2703 37),Z3564⟩⟩,⟨⟨⟨Z184,Z3882,Z184,Z184⟩,⟨Z1173,Z5082,Z1173,Z1173⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z7448 u34 34) u98 98),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z554 91),Z4284,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z5383,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2316 101),Z3196⟩,⟨⟨Z727,Z4584,Z727,Z727⟩,⟨Z1533,Z5805,Z1533,Z1533⟩,(R u108 Z2473 108),Z3314⟩,⟨⟨(R u18 Z905 18),(R Z4803 u8 8),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1656,(R (R Z6783 u34 34) u98 98),Z1656,Z1656⟩,(R (R Z2777 u38 38) u56 56),Z3644⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),(R Z4024 u8 8),(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1201,Z5150,Z1201,Z1201⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 Z600 108),(R Z4355 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1402 27),Z5420,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2371,Z3219⟩,⟨⟨Z768,Z4656,Z768,Z768⟩,⟨Z1551,(R Z5998 u104 104),Z1551,Z1551⟩,(R (R (R Z2590 u82 82) u98 98) u116 116),Z3386⟩,⟨⟨(R u91 Z982 91),(R (R Z4855 u8 8) u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,(R Z6860 u104 104),Z1799,Z1799⟩,(R Z2827 u56 56),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u18 Z1001 18),(R Z4863 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1817,(R Z7060 u104 104),Z1817,Z1817⟩,Z2837⟩,⟨⟨(R Z324 u8 8),(R (R Z4036 u8 8) u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5159,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2188,(R (R Z7651 u34 34) u98 98),Z2188,Z2188⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4384,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1423 91),Z5472,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2379,Z3239⟩,⟨⟨Z774,Z4668,Z774,Z774⟩,⟨(R u27 Z1560 27),(R (R Z6254 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2595 52),Z3434⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1077 85),(R Z4893 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1894 101),(R (R Z7297 u34 34) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2894⟩,⟨⟨Z396,Z4140,Z396,Z396⟩,⟨Z1245,Z5202,Z1245,Z1245⟩,⟨(R u108 Z2258 108),(R (R Z7738 u34 34) u98 98),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z666 u69 69),Z4464,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1493 85),Z5716,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2418,Z3276⟩,⟨⟨(R Z801 u8 8),Z4732,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1606,(R (R Z6533 u34 34) u98 98),Z1606,Z1606⟩,(R u52 Z2656 52),Z3495⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1130 85),Z5067,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1970 37),Z7385,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4212,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u74 Z1352 74),(R Z5359 u56 56),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2275 108),(R (R Z7767 u34 34) u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3175⟩,⟨⟨(R u74 (R u70 Z708 70) 74),(R Z4540 u56 56),(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1514,Z5777,Z1514,Z1514⟩,Z2450,Z3302⟩,⟨⟨Z826,(R (R Z4780 u8 8) u56 56),Z826,Z826⟩,⟨Z1644,(R (R Z6560 u34 34) u98 98),Z1644,Z1644⟩,(R u101 Z2734 101),Z3575⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z3976 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1181,Z5095,Z1181,Z1181⟩,⟨(R u57 Z2067 57),Z7455,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2973 121)⟩,⟨⟨Z565,(R Z4300 u56 56),Z565,Z565⟩,⟨(R u91 Z1390 91),(R Z5399 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2329,Z3201⟩,⟨⟨Z739,Z4596,Z739,Z739⟩,⟨Z1538,Z5855,Z1538,Z1538⟩,(R u57 Z2493 57),Z3326⟩,⟨⟨Z936,(R Z4815 u8 8),Z936,Z936⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6829 u34 34) u98 98),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2794,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3746,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u52 Z1008 52),(R Z4869 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1828 52),Z7076,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2841⟩,⟨⟨(R Z348 u69 69),Z4052,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1233,Z5171,Z1233,Z1233⟩,⟨(R u108 Z2198 108),Z7680,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u52 Z3063 52)⟩,⟨⟨(R u108 Z611 108),Z4412,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1427 91),Z5492,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2388,Z3247⟩,⟨⟨Z778,Z4684,Z778,Z778⟩,⟨(R u27 Z1571 27),(R (R Z6312 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u52 Z2604 52),Z3446⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4897 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1899 101),Z7351,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4156,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1251,(R Z5218 u56 56),Z1251,Z1251⟩,⟨(R u108 Z2262 108),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z674,Z4484,Z674,Z674⟩,⟨Z1502,Z5754,Z1502,Z1502⟩,Z2431,(R Z3288 u56 56)⟩,⟨⟨Z808,(R Z4752 u8 8),Z808,Z808⟩,⟨Z1621,(R (R (R Z6538 u34 34) u98 98) u104 104),Z1621,Z1621⟩,(R u52 Z2663 52),Z3545⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3866,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u70 Z1137 70),Z5073,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u37 Z1974 37),Z7428,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u27 Z518 27),Z4244,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1372 27),Z5375,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2285 37),Z7788,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3186⟩,⟨⟨(R u70 Z712 70),Z4556,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1519,Z5782,Z1519,Z1519⟩,(R Z2460 u44 44),Z3307⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4788 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1649,(R Z6570 u104 104),Z1649,Z1649⟩,(R u101 (R u85 Z2745 85) 101),Z3595⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3996 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1187 85),Z5107,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2138 u34 34) u44 44),(R Z7465 u104 104),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4320,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1395 27),Z5405,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2348,Z3205⟩,⟨⟨Z755,Z4616,Z755,Z755⟩,⟨Z1542,(R Z5863 u56 56),Z1542,Z1542⟩,(R u121 Z2529 121),Z3341⟩,⟨⟨(R u91 Z967 91),(R Z4828 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,(R (R Z6843 u34 34) u98 98),Z1765,Z1765⟩,Z2802,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u82 82),(R Z4883 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1879 37),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2853⟩,⟨⟨(R u70 Z380 70),Z4084,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1237,Z5176,Z1237,Z1237⟩,⟨(R u108 Z2250 108),(R (R Z7692 u34 34) u98 98),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z642,Z4428,Z642,Z642⟩,⟨Z1447,Z5497,Z1447,Z1447⟩,Z2401,Z3262⟩,⟨⟨Z784,Z4700,Z784,Z784⟩,⟨(R u91 Z1585 91),Z6332,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2642 u116 116),Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3824,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1106 18),Z5020,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 (R u70 Z1940 70) 101),(R (R Z7357 u34 34) u98 98),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z450 65),Z4172,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5316,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2266 108),(R (R Z7754 u34 34) u98 98),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z694 u10 10),Z4508,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1506,Z5760,Z1506,Z1506⟩,Z2435,Z3294⟩,⟨⟨Z817,(R Z4761 u8 8),Z817,Z817⟩,⟨Z1626,(R (R Z6547 u34 34) u98 98),Z1626,Z1626⟩,(R (R u52 Z2672 52) u56 56),Z3550⟩⟩,⟨⟨⟨Z172,Z3879,Z172,Z172⟩,⟨Z1156,Z5079,Z1156,Z1156⟩,⟨(R u101 Z1998 101),(R (R Z7444 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z546 91),Z4272,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),Z5379,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),(R Z7809 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3193⟩,⟨⟨(R u70 Z717 70),Z4572,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1530,Z5787,Z1530,Z1530⟩,(R u108 Z2467 108),Z3311⟩,⟨⟨(R u18 Z898 18),(R (R Z4795 u8 8) u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1653,(R (R Z6738 u34 34) u98 98),Z1653,Z1653⟩,Z2771,Z3619⟩⟩,⟨⟨⟨(R u70 Z293 70),(R Z4012 u8 8),(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1193,(R Z5144 u56 56),Z1193,Z1193⟩,⟨(R u108 Z2144 108),Z7486,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u74 Z593 74),Z4348,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1399 27),Z5411,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2361,Z3209⟩,⟨⟨Z760,(R Z4636 u56 56),Z760,Z760⟩,⟨Z1546,(R (R Z5990 u34 34) u98 98),Z1546,Z1546⟩,(R u52 (R u18 Z2554 18) 52),Z3382⟩,⟨⟨(R u91 Z977 91),(R (R Z4845 u8 8) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1787,(R Z6848 u104 104),Z1787,Z1787⟩,Z2806,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1040 u116 116),(R Z4887 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1889 101),(R (R Z7135 u34 34) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2857⟩,⟨⟨Z387,(R Z4108 u56 56),Z387,Z387⟩,⟨Z1241,Z5180,Z1241,Z1241⟩,⟨(R u108 Z2254 108),Z7703,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z650,Z4448,Z650,Z650⟩,⟨(R u85 Z1475 85),Z5616,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2407,Z3268⟩,⟨⟨Z793,(R Z4716 u56 56),Z793,Z793⟩,⟨(R u91 Z1592 91),(R Z6462 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2649 52),Z3473⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3841,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1123 85),Z5059,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1960 37),(R Z7362 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u74 Z501 74),Z4184,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5330,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2270 108),(R (R Z7760 u34 34) u98 98),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3166⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4524,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1510,Z5773,Z1510,Z1510⟩,Z2443,Z3298⟩,⟨⟨Z822,(R Z4770 u8 8),Z822,Z822⟩,⟨Z1636,(R (R Z6552 u34 34) u98 98),Z1636,Z1636⟩,(R u37 Z2708 37),Z3569⟩⟩,⟨⟨⟨Z185,Z3883,Z185,Z185⟩,⟨(R u85 Z1175 85),(R Z5084 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7450 u34 34) u98 98),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z555 91),Z4288,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),(R Z5386 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2317 101),Z3197⟩,⟨⟨Z728,Z4585,Z728,Z728⟩,⟨Z1534,(R Z5839 u56 56),Z1534,Z1534⟩,(R u108 Z2474 108),Z3315⟩,⟨⟨(R u18 Z906 18),(R Z4806 u8 8),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1657,(R Z6785 u104 104),Z1657,Z1657⟩,(R Z2778 u38 38),Z3645⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),(R Z4028 u8 8),(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨Z1206,Z5151,Z1206,Z1206⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R Z7646 u34 34) u98 98),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z602 74),(R Z4356 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1403 27),Z5457,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2374,Z3225⟩,⟨⟨Z770,(R Z4657 u56 56),Z770,Z770⟩,⟨Z1552,(R Z6000 u104 104),Z1552,Z1552⟩,(R (R (R Z2591 u82 82) u98 98) u116 116),Z3388⟩,⟨⟨Z985,(R Z4856 u8 8),Z985,Z985⟩,⟨Z1812,(R Z6862 u104 104),Z1812,Z1812⟩,(R Z2829 u56 56),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u52 (R u18 Z1002 18) 52),(R Z4865 u8 8),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1818,Z7070,Z1818,Z1818⟩,Z2838⟩,⟨⟨Z326,(R Z4040 u8 8),Z326,Z326⟩,⟨(R (R Z1227 u8 8) u56 56),Z5162,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2193 u44 44),Z7654,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4396,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1424 91),Z5474,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2380,Z3240⟩,⟨⟨Z775,Z4672,Z775,Z775⟩,⟨(R u27 Z1565 27),(R Z6262 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2597 52),Z3437⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1079 85),(R (R Z4894 u8 8) u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1895 101),(R (R Z7333 u34 34) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2900⟩,⟨⟨(R Z404 u104 104),Z4144,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1246,Z5208,Z1246,Z1246⟩,⟨(R u108 Z2259 108),(R (R Z7739 u34 34) u98 98),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z669 u69 69),Z4468,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1496,(R Z5734 u56 56),Z1496,Z1496⟩,Z2427,Z3277⟩,⟨⟨(R Z802 u8 8),(R Z4745 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1614,(R (R Z6534 u34 34) u98 98),Z1614,Z1614⟩,(R u52 Z2657 52),Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R u70 Z1131 70) 85),(R Z5069 u56 56),(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u37 Z1971 37),(R (R Z7424 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4216,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R Z1355 u82 82),Z5361,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2276,(R Z7770 u104 104),Z2276,Z2276⟩,Z3178⟩,⟨⟨(R u74 Z709 74),Z4544,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1515,Z5778,Z1515,Z1515⟩,Z2451,Z3303⟩,⟨⟨Z828,(R Z4782 u8 8),Z828,Z828⟩,⟨Z1646,(R (R Z6561 u34 34) u98 98),Z1646,Z1646⟩,(R u101 (R u85 Z2736 85) 101),Z3577⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3980 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1183,Z5096,Z1183,Z1183⟩,⟨(R u121 Z2102 121),Z7458,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z570,Z4304,Z570,Z570⟩,⟨(R u91 Z1391 91),Z5401,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2341,Z3202⟩,⟨⟨Z749,Z4600,Z749,Z749⟩,⟨Z1539,Z5856,Z1539,Z1539⟩,(R u121 Z2516 121),Z3331⟩,⟨⟨(R u27 Z941 27),(R Z4821 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6839 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2795,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3747,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 Z1009 52),(R Z4871 u8 8),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u52 Z1837 52),(R (R Z7108 u34 34) u98 98),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2843⟩,⟨⟨(R Z349 u69 69),Z4060,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1234,Z5172,Z1234,Z1234⟩,⟨(R u108 Z2201 108),(R (R Z7688 u34 34) u98 98),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u52 Z3070 52)⟩,⟨⟨Z618,Z4416,Z618,Z618⟩,⟨(R u91 Z1428 91),Z5494,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2389,Z3257⟩,⟨⟨Z780,Z4688,Z780,Z780⟩,⟨(R u27 Z1572 27),(R Z6317 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2632,Z3447⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4899 u8 8) u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R (R Z7353 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4160,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5262,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2263 108),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z675,Z4488,Z675,Z675⟩,⟨Z1503,Z5755,Z1503,Z1503⟩,Z2432,Z3291⟩,⟨⟨Z809,(R Z4753 u8 8),Z809,Z809⟩,⟨Z1622,(R (R (R Z6540 u34 34) u98 98) u104 104),Z1622,Z1622⟩,(R u52 Z2667 52),Z3546⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3868,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u70 Z1141 70),Z5076,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u101 Z1995 101),Z7429,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2946⟩,⟨⟨(R u27 Z522 27),Z4252,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),Z5376,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),(R Z7803 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3187⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4560,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1520,(R Z5783 u56 56),Z1520,Z1520⟩,(R u108 Z2462 108),Z3308⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4789 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1650,(R Z6606 u104 104),Z1650,Z1650⟩,(R u101 (R u85 Z2746 85) 101),Z3596⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4000 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1188 85),Z5135,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z7467 u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z590 u44 44),Z4324,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1396 27),(R Z5408 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2350 u38 38),Z3206⟩,⟨⟨Z757,Z4624,Z757,Z757⟩,⟨Z1543,Z5970,Z1543,Z1543⟩,Z2537,Z3351⟩,⟨⟨(R u91 Z970 91),(R Z4831 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1773,(R (R Z6845 u34 34) u98 98),Z1773,Z1773⟩,Z2803,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z4884 u8 8),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 Z1880 37),(R (R Z7131 u34 34) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2854⟩,⟨⟨(R u70 Z381 70),Z4096,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1238,Z5177,Z1238,Z1238⟩,⟨(R u108 Z2251 108),(R (R Z7694 u34 34) u98 98),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z643,Z4432,Z643,Z643⟩,⟨Z1450,Z5500,Z1450,Z1450⟩,Z2403,Z3264⟩,⟨⟨Z787,Z4704,Z787,Z787⟩,⟨(R u91 Z1586 91),(R (R Z6454 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2644 u116 116),Z3469⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z1108 18),(R Z5043 u56 56),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R (R Z7359 u34 34) u98 98),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u74 Z488 74),(R Z4175 u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5317,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2267 108),(R (R Z7756 u34 34) u98 98),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3155⟩,⟨⟨(R u74 Z698 74),Z4512,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1507,Z5767,Z1507,Z1507⟩,Z2437,Z3295⟩,⟨⟨Z818,(R Z4762 u8 8),Z818,Z818⟩,⟨Z1628,(R (R Z6548 u34 34) u98 98),Z1628,Z1628⟩,(R (R u52 Z2673 52) u56 56),Z3551⟩⟩,⟨⟨⟨Z173,Z3880,Z173,Z173⟩,⟨Z1158,Z5080,Z1158,Z1158⟩,⟨(R u101 Z1999 101),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z548 91),Z4276,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),Z5380,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),(R Z7811 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3194⟩,⟨⟨Z724,(R Z4576 u56 56),Z724,Z724⟩,⟨Z1531,Z5788,Z1531,Z1531⟩,(R u108 Z2468 108),Z3312⟩,⟨⟨(R u18 Z901 18),(R Z4796 u8 8),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1654,(R (R Z6769 u34 34) u98 98),Z1654,Z1654⟩,(R (R Z2774 u38 38) u56 56),Z3620⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),(R Z4016 u8 8),(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨Z1194,Z5146,Z1194,Z1194⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z7633 u34 34) u98 98),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4352,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1400 27),(R Z5412 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2367,Z3210⟩,⟨⟨Z763,Z4644,Z763,Z763⟩,⟨Z1548,(R (R Z5991 u34 34) u98 98),Z1548,Z1548⟩,(R u52 (R u18 Z2556 18) 52),Z3384⟩,⟨⟨(R u91 Z979 91),(R Z4853 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1788,(R Z6857 u104 104),Z1788,Z1788⟩,Z2821,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3760,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4890 u8 8) u56 56),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 Z1890 101),(R (R Z7136 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2858⟩,⟨⟨(R u70 Z390 70),Z4112,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1242,Z5181,Z1242,Z1242⟩,⟨(R u108 Z2255 108),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z656,Z4452,Z656,Z656⟩,⟨(R u85 Z1481 85),Z5671,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2411,Z3270⟩,⟨⟨Z796,(R Z4720 u56 56),Z796,Z796⟩,⟨(R u91 Z1596 91),(R (R Z6494 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2650 52),Z3475⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R u70 Z1124 70) 85),Z5062,(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u37 Z1961 37),(R Z7371 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u74 Z504 74),Z4188,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1307,Z5341,Z1307,Z1307⟩,⟨(R u108 Z2271 108),(R (R Z7761 u34 34) u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3172⟩,⟨⟨(R u74 Z703 74),Z4528,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1511,Z5774,Z1511,Z1511⟩,Z2444,Z3299⟩,⟨⟨Z823,(R Z4771 u8 8),Z823,Z823⟩,⟨Z1640,(R (R Z6557 u34 34) u98 98),Z1640,Z1640⟩,(R u37 Z2712 37),Z3570⟩⟩,⟨⟨⟨Z186,Z3885,Z186,Z186⟩,⟨(R u85 Z1176 85),Z5085,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z7451 u34 34) u98 98),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z557 91),Z4292,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z5388,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2320 101),Z3198⟩,⟨⟨Z729,Z4587,Z729,Z729⟩,⟨Z1535,Z5841,Z1535,Z1535⟩,Z2477,Z3316⟩,⟨⟨(R u18 Z907 18),(R Z4807 u8 8),(R u18 Z907 18),(R u18 Z907 18)⟩,⟨Z1658,(R (R Z6819 u34 34) u98 98),Z1658,Z1658⟩,(R (R Z2779 u38 38) u56 56),Z3649⟩⟩,⟨⟨⟨Z300,(R Z4032 u8 8),Z300,Z300⟩,⟨Z1212,Z5154,Z1212,Z1212⟩,⟨(R u74 Z2162 74),(R (R Z7647 u34 34) u98 98),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z603 74),Z4360,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1404 27),Z5467,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2376,Z3232⟩,⟨⟨Z771,(R Z4659 u56 56),Z771,Z771⟩,⟨(R u27 Z1554 27),Z6006,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2592 u82 82) u98 98),Z3390⟩,⟨⟨Z989,(R Z4857 u8 8),Z989,Z989⟩,⟨Z1813,Z6871,Z1813,Z1813⟩,(R Z2830 u56 56),Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22922 ok22922)
