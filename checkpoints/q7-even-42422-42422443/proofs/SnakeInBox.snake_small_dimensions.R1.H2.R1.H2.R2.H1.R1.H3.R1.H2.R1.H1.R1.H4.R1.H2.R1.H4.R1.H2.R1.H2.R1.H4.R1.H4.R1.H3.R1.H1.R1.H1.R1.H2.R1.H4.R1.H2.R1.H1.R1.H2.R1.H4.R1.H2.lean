import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s24657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264898035527627112476) (lf 57349) (lf 57349)) (node (lf 12819243183) (lf 8781442887394336833544) (lf 12819243183) (lf 12819243183)) (lf 16711868617) (lf 70926889361469)) (node (node (lf 918820095555379332) (lf 9371810779537410097204) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711688377) (lf 9445624755439914237964) (lf 16711688377) (lf 16711688377)) (lf 105784551419033653416149022) (lf 9482770506747171569856)) (node (node (lf 1946378253) (lf 1112510063367127048) (lf 1946378253) (lf 1946378253)) (node (lf 1581121) (lf 8707854084876131860516) (lf 1581121) (lf 1581121)) (lf 8120999977) (lf 3342675)) (node (node (lf 810740302977712260) (lf 1062947930162167856) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1941709) (lf 999920069864292432) (lf 1941709) (lf 1941709)) (lf 140753663541424) (lf 1035913685866692636))) (node (node (node (lf 872488965) (lf 9371810766343270563868) (lf 872488965) (lf 872488965)) (node (lf 106114751733905) (lf 1062924286098538504) (lf 106114751733905) (lf 106114751733905)) (lf 8255152219) (lf 141304224653501)) (node (node (lf 11879456905) (lf 9371954901322555981888) (lf 11879456905) (lf 11879456905)) (node (lf 1548349) (lf 738675006653104154) (lf 1548349) (lf 1548349)) (lf 70925010329681) (lf 3260685)) (node (node (lf 103914386186381) (lf 891789700019830796) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118384) (lf 990888681219424304) (lf 869299194305118384) (lf 869299194305118384)) (lf 16846266603) (lf 3309929)) (node (node (lf 1384489) (lf 108863664291910) (lf 1384489) (lf 1384489)) (lf 1827023) (lf 1859763) (lf 864793392700719162))) (node (node (node (lf 4764917767) (lf 9372062967922403770396) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 8191048000041778364428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9224371956933029675162) (lf 141304358985967)) (node (node (lf 10182981059645553131524) (lf 1144046260975550548) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 106115557187765) (lf 8781541976481743814682) (lf 106115557187765) (lf 106115557187765)) (lf 15772442787) (lf 3277089)) (node (node (lf 122606218076311) (lf 1153019920293822476) (lf 122606218076311) (lf 122606218076311)) (node (lf 125358554316932) (lf 8191246184813662093372) (lf 125358554316932) (lf 125358554316932)) (lf 1135039063399416036) (lf 3219847)) (node (node (lf 792726454291169416) (lf 6051162634893771505672) (lf 792726454291169416) (lf 792726454291169416)) (lf 981902380739747986) (lf 16443547829) (lf 1144037460319125600))) (node (node (node (lf 79791760605869319544422404) (lf 1080989266169593896) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466519) (lf 8191147079233580695564) (lf 1466519) (lf 1466519)) (lf 123709890928797) (lf 70927023611969)) (node (node (lf 1269787) (lf 630578718045208584) (lf 1269787) (lf 1269787)) (node (lf 4362592315) (lf 8191201135623248773156) (lf 4362592315) (lf 4362592315)) (lf 61029808365639) (lf 3162439)) (node (node (lf 1297089473536049176) (lf 1112510065246175268) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 5436416009) (lf 8781713131959281877052) (lf 5436416009) (lf 5436416009)) (lf 140203907735759) (lf 756688309945958424)) (node (node (lf 499725) (lf 8707556831907562078216) (lf 499725) (lf 499725)) (lf 14430134471) (lf 8389615675) (lf 8486258962213521129496)))) (node (node (node (node (lf 548871) (lf 9150368772665060474908) (lf 548871) (lf 548871)) (node (lf 16040583343) (lf 8117414143935113560072) (lf 16040583343) (lf 16040583343)) (lf 15101239449) (lf 114852675792889672658288700)) (node (node (lf 10671497351) (lf 1080990366486544436) (lf 10671497351) (lf 10671497351)) (node (lf 9150449853405299277976) (lf 1071933684510752780) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 140202699612319) (lf 3162371)) (node (node (lf 6241361947) (lf 1071955126732570632) (lf 6241361947) (lf 6241361947)) (node (lf 70922862567473) (lf 846773492338098224) (lf 70922862567473) (lf 70922862567473)) (lf 1621361843396739112) (lf 3178845)) (node (node (lf 1026919682161262724) (lf 891816092325429308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906480269) (lf 1062971565098647632) (lf 15906480269) (lf 15906480269)) (lf 2056437) (lf 1008898685172187176))) (node (node (node (lf 2483134469) (lf 9150485866255372320796) (lf 2483134469) (lf 2483134469)) (node (lf 1080969475564880040) (lf 8707854069482969071624) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 6376087579) (lf 139104664395965)) (node (node (lf 221203) (lf 8412724213885960978504) (lf 221203) (lf 221203)) (node (lf 4094124085) (lf 792718202181648410) (lf 4094124085) (lf 4094124085)) (lf 6510321745) (lf 3195157)) (node (node (lf 103364630364300) (lf 990868890009886732) (lf 103364630364300) (lf 103364630364300)) (node (lf 1153027620231119024) (lf 1153018270220681264) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1941613) (lf 3285391)) (node (node (lf 3825606697) (lf 1062958375723958342) (lf 3825606697) (lf 3825606697)) (lf 184723389923400) (lf 8121131061) (lf 1008911879311720512))) (node (node (node (lf 11208302727) (lf 7084360459103108497438) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 6936714439023520940044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12839492374438441861204) (lf 140204578824383)) (node (node (lf 10671546515) (lf 1117024664016584800) (lf 10671546515) (lf 10671546515)) (node (lf 139100906021045) (lf 8707854079378573721626) (lf 139100906021045) (lf 139100906021045)) (lf 15906676963) (lf 3375413)) (node (node (lf 14966579351) (lf 846775146571595802) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 990895278289190972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1135039063399366860) (lf 3539325)) (node (node (lf 483375) (lf 630578719991365640) (lf 483375) (lf 483375)) (lf 1531287651155091538) (lf 1040503) (lf 138554572406908))) (node (node (node (lf 110510650499207) (lf 9298275998224501112872) (lf 110510650499207) (lf 110510650499207)) (node (lf 1368215) (lf 7305757406889440149516) (lf 1368215) (lf 1368215)) (lf 9298167940976811344076) (lf 70926620958785)) (node (node (lf 10404369013426366930962) (lf 806229004821676040) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341871) (lf 891802891542118436) (lf 8523341871) (lf 8523341871)) (lf 131407143297191) (lf 3342663)) (node (node (lf 11208532131) (lf 846775148047990832) (lf 11208532131) (lf 11208532131)) (node (lf 1646729) (lf 999907975236288582) (lf 1646729) (lf 1646729)) (lf 9372026984762366017742) (lf 954846693550620696)) (node (node (lf 3288637453) (lf 7305649318299359805448) (lf 3288637453) (lf 3288637453)) (lf 14430036119) (lf 16980599003) (lf 8264925054926368129048)))) (node (node (node (node (lf 1106053) (lf 8264952078723155656732) (lf 1106053) (lf 1106053)) (node (lf 4362477609) (lf 891787498379329544) (lf 4362477609) (lf 4362477609)) (lf 16711950489) (lf 141304224768189)) (node (node (lf 13892968593) (lf 1080969476167958586) (lf 13892968593) (lf 13892968593)) (node (lf 105016045559963) (lf 8781641047976964751372) (lf 105016045559963) (lf 105016045559963)) (lf 9371954918371161194654) (lf 3178761)) (node (node (lf 499741) (lf 738667308125552652) (lf 499741) (lf 499741)) (node (lf 96718788228421268288241712) (lf 8781496952580097933360) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 893035) (lf 3293533)) (node (node (lf 11342766215) (lf 103362079621180) (lf 11342766215) (lf 11342766215)) (node (lf 7449747535) (lf 1153051255569743952) (lf 7449747535) (lf 7449747535)) (lf 2056439) (lf 1116985076229275688))) (node (node (node (lf 1122437) (lf 9298167905236374257692) (lf 1122437) (lf 1122437)) (node (lf 434227) (lf 8781713103371979554824) (lf 434227) (lf 434227)) (lf 14832853203) (lf 9445872513900345000124)) (node (node (lf 14161240211) (lf 9298167929425630068808) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 8781442897289941483546) (lf 8389107771) (lf 8389107771)) (lf 141302345490653) (lf 3162395)) (node (node (lf 990895282651873420) (lf 999897532962947084) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 811075) (lf 9445723854422925869104) (lf 811075) (lf 811075)) (lf 132507057873125) (lf 3424627)) (node (node (lf 92919941079177) (lf 122057803939920) (lf 92919941079177) (lf 92919941079177)) (lf 5839167571) (lf 16980582645) (lf 1144019868133081152))) (node (node (node (lf 1630343) (lf 7084360464600666636328) (lf 1630343) (lf 1630343)) (node (lf 93696104730989123072213014) (lf 8191093036038052151308) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 12839492372788973043740) (lf 9445881521099733975230)) (node (node (lf 7895918115861830975622) (lf 9372063005305799114848) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472861) (lf 7305703376888051138596) (lf 139101174472861) (lf 139101174472861)) (lf 134706081079461) (lf 3408183)) (node (node (lf 6509813785) (lf 135800021450778) (lf 6509813785) (lf 6509813785)) (node (lf 963883583378350214) (lf 1153024867290447932) (lf 963883583378350214) (lf 963883583378350214)) (lf 13503516619794991923246) (lf 3309953)) (node (node (lf 1342130966965370914) (lf 8781280757807751200776) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 1810645) (lf 2023639) (lf 6198808653873847435288))) (node (node (node (lf 110512261177481) (lf 7084387492795500675124) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362543157) (lf 8707709956493916209164) (lf 4362543157) (lf 4362543157)) (lf 9298154428528259072156) (lf 141304358969537)) (node (node (lf 120409073901723) (lf 806241099449761800) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114341567) (lf 8781541981979301953572) (lf 17114341567) (lf 17114341567)) (lf 1108016365720617126) (lf 3260747)) (node (node (lf 3557105701) (lf 891809491229130800) (lf 3557105701) (lf 3557105701)) (node (lf 1695949) (lf 8191345269503022563398) (lf 1695949) (lf 1695949)) (lf 9372026984762097385646) (lf 1116976280136253464)) (node (node (lf 4093943821) (lf 8707601867903835865096) (lf 4093943821) (lf 4093943821)) (lf 9076798001593970114710) (lf 17114816699) (lf 1080969473886257176)))) (node (node (node (node (lf 1335431) (lf 9297996768450533867548) (lf 1335431) (lf 1335431)) (node (lf 132503030849705) (lf 8781541966586139164680) (lf 132503030849705) (lf 132503030849705)) (lf 1117015867253129368) (lf 141304224719085)) (node (node (lf 113261375897744) (lf 1080973874617188416) (lf 113261375897744) (lf 113261375897744)) (node (lf 1126004373065261234) (lf 8781713105571002810380) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1843297) (lf 3326217)) (node (node (lf 6241624093) (lf 806241099718197260) (lf 6241624093) (lf 6241624093)) (node (lf 106115557171377) (lf 8191246178216592326704) (lf 106115557171377) (lf 106115557171377)) (lf 876643) (lf 3277151)) (node (node (lf 11745419399) (lf 1062952878165819452) (lf 11745419399) (lf 11745419399)) (node (lf 14966972615) (lf 8781713149551467921500) (lf 14966972615) (lf 14966972615)) (lf 2056419) (lf 837768496401563700))) (node (node (node (lf 1105927) (lf 1117024659453181980) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 6936669403027247153164) (lf 1466531) (lf 1466531)) (lf 16846151899) (lf 2089087)) (node (node (lf 5704687645) (lf 9298194951023394340936) (lf 5704687645) (lf 5704687645)) (node (lf 8389140541) (lf 8707709964190497603610) (lf 8389140541) (lf 8389140541)) (lf 15504023779) (lf 3293467)) (node (node (lf 6375596055) (lf 1062926485860220940) (lf 6375596055) (lf 6375596055)) (node (lf 125358554317000) (lf 8781713125362212110384) (lf 125358554317000) (lf 125358554317000)) (lf 132507057823949) (lf 3408249)) (node (node (lf 101716168319113) (lf 130853897093200) (lf 101716168319113) (lf 101716168319113)) (lf 14295916691) (lf 16980549861) (lf 1026943870007279712))) (node (node (node (lf 40134926082057) (lf 1080987067146305576) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515671) (lf 6936768482219049484300) (lf 1515671) (lf 1515671)) (lf 139103053766869) (lf 70927023841401)) (node (node (lf 466969) (lf 1135043461646352504) (lf 466969) (lf 466969)) (node (lf 9298023808194401697948) (lf 8707655926492527198244) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1892455) (lf 3375425)) (node (node (lf 6510092313) (lf 1112497970618089508) (lf 6510092313) (lf 6510092313)) (node (lf 1646665) (lf 9445723861019995635772) (lf 1646665) (lf 1646665)) (lf 140203907735787) (lf 131956428505155)) (node (node (lf 892977) (lf 7305604282303086018568) (lf 892977) (lf 892977)) (lf 1761367) (lf 16712114361) (lf 8264843990133075312664))) (node (node (node (lf 7379454317793297612932) (lf 8265006135112823734324) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416622745) (lf 8117459182130410602508) (lf 12416622745) (lf 12416622745)) (lf 69825364451415) (lf 141303956250817)) (node (node (lf 981886983818403986) (lf 1112497968739041288) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819226783) (lf 1062939679261327396) (lf 12819226783) (lf 12819226783)) (lf 8121016393) (lf 3244369)) (node (node (lf 125906229436579) (lf 990890336124108848) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925327) (lf 8781650087062056714310) (lf 1925327) (lf 1925327)) (lf 141303419363505) (lf 864776900026302492)) (node (node (lf 1433647) (lf 792708306576998408) (lf 1433647) (lf 1433647)) (lf 14430150809) (lf 2072701) (lf 8264852999531353325596))))) (node (node (node (node (node (lf 155653) (lf 8412471988117571960860) (lf 155653) (lf 155653)) (node (lf 131404458762415) (lf 9445525674049088651272) (lf 131404458762415) (lf 131404458762415)) (lf 16711868569) (lf 68727329366109)) (node (node (lf 112159850864772) (lf 8486403092794760036404) (lf 112159850864772) (lf 112159850864772)) (node (lf 12416524441) (lf 990868890010124300) (lf 12416524441) (lf 12416524441)) (lf 105785658228184424664121374) (lf 9482770506746634698944)) (node (node (lf 4093878299) (lf 999897532694511624) (lf 4093878299) (lf 4093878299)) (node (lf 4362592317) (lf 8781641061171104284708) (lf 4362592317) (lf 4362592317)) (lf 6778593321) (lf 3391829)) (node (node (lf 1026919682362613922) (lf 1112518862144634928) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1679501) (lf 1062970465587003472) (lf 1679501) (lf 1679501)) (lf 140753663525040) (lf 131951865495580))) (node (node (node (lf 73733) (lf 8265042150715703230492) (lf 73733) (lf 73733)) (node (lf 132504104607913) (lf 1071931485487497224) (lf 132504104607913) (lf 132504104607913)) (lf 6241869851) (lf 141304224522429)) (node (node (lf 97316510998665) (lf 1117024661869101120) (lf 97316510998665) (lf 97316510998665)) (node (lf 35738222026805) (lf 8117306067439661121562) (lf 35738222026805) (lf 35738222026805)) (lf 6510338129) (lf 3293453)) (node (node (lf 121506572230797) (lf 1112497969007476748) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933595545776) (lf 999895880608383024) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040943843) (lf 3195245)) (node (node (lf 26940786647049) (lf 135802974240838) (lf 26940786647049) (lf 26940786647049)) (lf 1958095) (lf 9224480056518695862450) (lf 1008908580776837178))) (node (node (node (lf 4765048839) (lf 9372080982320913285148) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447589) (lf 8707556834106585333772) (lf 103916265447589) (lf 103916265447589)) (lf 1810525) (lf 141304358887647)) (node (node (lf 10182981059645553180676) (lf 1144046261109768278) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 106115557187741) (lf 990876586591518746) (lf 106115557187741) (lf 106115557187741)) (lf 1053968771944571042) (lf 3326241)) (node (node (lf 12819095707) (lf 806234503587856410) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 8707755018878469062716) (lf 1630279) (lf 1630279)) (lf 1080994218402152652) (lf 3375485)) (node (node (lf 828755251310133384) (lf 6493884492663606050824) (lf 828755251310133384) (lf 828755251310133384)) (lf 1744981) (lf 16443416757) (lf 131956697333860))) (node (node (node (lf 9740205152083657170950) (lf 1080990365681238056) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1564839) (lf 8707655913298387664908) (lf 1564839) (lf 1564839)) (lf 139103322218701) (lf 70926889590881)) (node (node (lf 10404224882845128286226) (lf 806221308240166920) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592287) (lf 8707709969688055742500) (lf 4362592287) (lf 4362592287)) (lf 131407143526599) (lf 3211591)) (node (node (lf 1297089473536032792) (lf 999897534573559844) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1646791) (lf 9445795918614033694780) (lf 1646791) (lf 1646791)) (lf 140203907735727) (lf 810731505474502680)) (node (node (lf 892989) (lf 8781343808202534502408) (lf 892989) (lf 892989)) (lf 14430134423) (lf 8523833403) (lf 1080956279746527256)))) (node (node (node (node (lf 548883) (lf 9297942725255005323292) (lf 548883) (lf 548883)) (node (lf 1071961176731410598) (lf 8191201120230085984264) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 16711852233) (lf 114852565098911132447113276)) (node (node (lf 11745239175) (lf 9298194940028278063156) (lf 11745239175) (lf 11745239175)) (node (lf 4094124059) (lf 1152998479011381260) (lf 4094124059) (lf 4094124059)) (lf 140202699579551) (lf 3195139)) (node (node (lf 51129237069837) (lf 1153019920025387016) (lf 51129237069837) (lf 51129237069837)) (node (lf 8657575997) (lf 8117414165925346115632) (lf 8657575997) (lf 8657575997)) (lf 1621361843262521384) (lf 3195229)) (node (node (lf 1026919682362613892) (lf 1112497972228702268) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1695823) (lf 1071978764487606352) (lf 1695823) (lf 1695823)) (lf 2007267) (lf 1026913083681701928))) (node (node (node (lf 303109) (lf 8412724189696705167388) (lf 303109) (lf 303109)) (node (lf 1080961229026295952) (lf 8707863076682223829000) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6107586587) (lf 139104127525053)) (node (node (lf 679955) (lf 8486511190180933402696) (lf 679955) (lf 679955)) (node (lf 33539064504349) (lf 8117360110635189665818) (lf 33539064504349) (lf 33539064504349)) (lf 8657838173) (lf 3227925)) (node (node (lf 120956816408716) (lf 990890333708189708) (lf 120956816408716) (lf 120956816408716)) (node (lf 1153027620096901296) (lf 8191345257408394657840) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 68726792478821) (lf 3309935)) (node (node (lf 3288670217) (lf 1112518863621029958) (lf 3288670217) (lf 3288670217)) (lf 184724396580942) (lf 8389566549) (lf 131954281414720))) (node (node (node (lf 13355786375) (lf 7084387480700872769566) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675520925874) (lf 7305649320498383061004) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 12839366271999406669852) (lf 140203773386943)) (node (node (lf 14429642899) (lf 1135039062526099552) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 8781641055673546145818) (lf 139100906021021) (lf 139100906021021)) (lf 130307497681061) (lf 3391797)) (node (node (lf 14966841503) (lf 891811142845382682) (lf 14966841503) (lf 14966841503)) (node (lf 127008023060679) (lf 999902477678149692) (lf 127008023060679) (lf 127008023060679)) (lf 1957999) (lf 3359103)) (node (node (lf 876591) (lf 8117197971152999383048) (lf 876591) (lf 876591)) (lf 14832804051) (lf 2040055) (lf 139654084034686))) (node (node (node (lf 110510650499205) (lf 9372080988917983051816) (lf 110510650499205) (lf 110510650499205)) (node (lf 2023591) (lf 846753701128798220) (lf 2023591) (lf 2023591)) (lf 8265136760400524181660) (lf 14167680482238152835136)) (node (node (lf 102815008792731) (lf 1112473779482869768) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575611) (lf 8117459195324550135844) (lf 12953575611) (lf 12953575611)) (lf 1108016365720846534) (lf 3162443)) (node (node (lf 15235063971) (lf 1112492473865175088) (lf 15235063971) (lf 15235063971)) (node (lf 745551) (lf 1062958370958999622) (lf 745551) (lf 745551)) (lf 9372026984762366017710) (lf 963853892805378072)) (node (node (lf 4094042125) (lf 738665111048454152) (lf 4094042125) (lf 4094042125)) (lf 122609976631495) (lf 16980598971) (lf 6862999526919656341528)))) (node (node (node (node (lf 1204357) (lf 9297969746852769595420) (lf 1204357) (lf 1204357)) (node (lf 1369129474381430824) (lf 8117459179931387346952) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 1117015867253227720) (lf 139105067180253)) (node (node (lf 95668115996806) (lf 9298023806540972556346) (lf 95668115996806) (lf 95668115996806)) (node (lf 138001528627387) (lf 8707863078881247084556) (lf 138001528627387) (lf 138001528627387)) (lf 9371954918371161129118) (lf 3211529)) (node (node (lf 761885) (lf 806234502648332300) (lf 761885) (lf 761885)) (node (lf 106115691421873) (lf 9445579739234849751088) (lf 106115691421873) (lf 106115691421873)) (lf 7449960547) (lf 3342685)) (node (node (lf 15503532199) (lf 135802303152188) (lf 15503532199) (lf 15503532199)) (node (lf 6375989319) (lf 1153052355081388112) (lf 6375989319) (lf 6375989319)) (lf 2023651) (lf 1134999474738790440))) (node (node (node (lf 11074117765) (lf 9371954881531346681884) (lf 11074117765) (lf 11074117765)) (node (lf 483379) (lf 9445795890026731372552) (lf 483379) (lf 483379)) (lf 16846135515) (lf 9445872513899808129212)) (node (node (lf 945853788618670227) (lf 9371954905720602493000) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4362575925) (lf 9445525683944693301274) (lf 4362575925) (lf 4362575925)) (lf 17248821471) (lf 3195163)) (node (node (lf 120958896808076) (lf 1112511163147206668) (lf 120958896808076) (lf 120958896808076)) (node (lf 15369609417) (lf 8707863098672456384560) (lf 15369609417) (lf 15369609417)) (lf 139104396091627) (lf 3506547)) (node (node (lf 97318121824393) (lf 135804584968272) (lf 97318121824393) (lf 97318121824393)) (lf 102157552558725185994768402) (lf 16712114405) (lf 1008916277358231624))) (node (node (node (lf 13355901063) (lf 7084387486198430908456) (lf 13355901063) (lf 13355901063)) (node (lf 1515699) (lf 8707601870102859120652) (lf 1515699) (lf 1515699)) (lf 12839492374438441811996) (lf 9445881518900173848766)) (node (node (lf 1253401) (lf 9372081019704308629600) (lf 1253401) (lf 1253401)) (node (lf 139100905971869) (lf 792723699739787300) (lf 139100905971869) (lf 139100905971869)) (lf 15906676901) (lf 3424567)) (node (node (lf 6510092319) (lf 1071955127940530202) (lf 6510092319) (lf 6510092319)) (node (lf 1035941177416278150) (lf 8191345264005464424508) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 13503584176538449985582) (lf 1008889885857701912)) (node (node (lf 401445) (lf 9445363544462503018504) (lf 401445) (lf 401445)) (lf 16443482325) (lf 8658034805) (lf 6641530511643681980440))) (node (node (node (lf 6198790635083801870468) (lf 8264979113515059462196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8120639541) (lf 8781496932788888633356) (lf 8120639541) (lf 8120639541)) (lf 9298167940976408625308) (lf 141304358904001)) (node (node (lf 837756402579759250) (lf 1112485874110955528) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325103) (lf 9445624768634053771300) (lf 12819325103) (lf 12819325103)) (lf 9076870067985174806694) (lf 3342667)) (node (node (lf 6778331173) (lf 1112497971423395888) (lf 6778331173) (lf 6778331173)) (node (lf 1794253) (lf 8707854103567829532742) (lf 1794253) (lf 1794253)) (lf 9372022478413690945710) (lf 756690508969213980)) (node (node (lf 7315365925) (lf 8781388844198808289288) (lf 7315365925) (lf 7315365925)) (lf 15101255893) (lf 16846250171) (lf 1080973871932833816)))) (node (node (node (node (lf 1335443) (lf 8265006121918684200988) (lf 1335443) (lf 1335443)) (node (lf 106114751783057) (lf 9445624753240890982408) (lf 106114751783057) (lf 106114751783057)) (lf 1117015867118911640) (lf 141304224719069)) (node (node (lf 113261375897734) (lf 1080987068756918336) (lf 113261375897734) (lf 113261375897734)) (node (lf 9224227824150620029082) (lf 9445795892225754628108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 53332690051153) (lf 3178765)) (node (node (lf 6241361933) (lf 846775145632071692) (lf 6241361933) (lf 6241361933)) (node (lf 141300197728441) (lf 8707755012281399296048) (lf 141300197728441) (lf 141300197728441)) (lf 1007723) (lf 3293535)) (node (node (lf 15503581351) (lf 1112518862949941308) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 9445795936206219739228) (lf 16040714439) (lf 16040714439)) (lf 2056403) (lf 864790094165835828))) (node (node (node (lf 1543577607) (lf 1135039057962696732) (lf 1543577607) (lf 1543577607)) (node (lf 1466515) (lf 7305604284502109274124) (lf 1466515) (lf 1466515)) (lf 14967070875) (lf 70927023726687)) (node (node (lf 10182836931263069306884) (lf 1117024662405972040) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 4094074909) (lf 9445579727140221845530) (lf 4094074909) (lf 4094074909)) (lf 15772459235) (lf 3440927)) (node (node (lf 6375858207) (lf 1112518859728715788) (lf 6375858207) (lf 6375858207)) (node (lf 116561924391044) (lf 9445804919216218685488) (lf 116561924391044) (lf 116561924391044)) (lf 139104396091597) (lf 3424633)) (node (node (lf 101716705222793) (lf 135805658841168) (lf 101716705222793) (lf 101716705222793)) (lf 14698602707) (lf 16980549845) (lf 131956428898400))) (node (node (node (lf 9740061028098481635332) (lf 9150593959243499175976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2023609) (lf 7305703363693911605260) (lf 2023609) (lf 2023609)) (lf 121510733455517) (lf 70927023841345)) (node (node (lf 10268893321) (lf 1144050660901109880) (lf 10268893321) (lf 10268893321)) (node (lf 1135012671898730652) (lf 8781442902787499622436) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 6913024071) (lf 3408193)) (node (node (lf 1297071879068287000) (lf 98417297195044) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 5436416071) (lf 8707863105269526151228) (lf 5436416071) (lf 5436416071)) (lf 132507192090799) (lf 1144037459110920259)) (node (node (lf 499749) (lf 693629114774667272) (lf 499749) (lf 499749)) (lf 52232641470535) (lf 17249018041) (lf 1080950782188306456))) (node (node (node (lf 1155085) (lf 8486367063997741006900) (lf 1155085) (lf 1155085)) (node (lf 16711622837) (lf 8191246158425383026700) (lf 16711622837) (lf 16711622837)) (lf 69825364451359) (lf 141303419248833)) (node (node (lf 981886983952621714) (lf 98415418146824) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325167) (lf 1071946878650286116) (lf 17114325167) (lf 17114325167)) (lf 8121016361) (lf 3260753)) (node (node (lf 125906229469349) (lf 1112510066051481648) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925339) (lf 8781713137456840015942) (lf 1925339) (lf 1925339)) (lf 141303419347121) (lf 900805697045331996)) (node (node (lf 7449485359) (lf 8117360100739585015816) (lf 7449485359) (lf 7449485359)) (lf 15101255881) (lf 68727732019293) (lf 6862945485923151052828))))) (node (node (node (node (node (lf 548869) (lf 1080956280014962716) (lf 548869) (lf 548869)) (node (lf 16040468655) (lf 7305757404690416893960) (lf 16040468655) (lf 16040468655)) (lf 15101239497) (lf 68726792364093)) (node (node (lf 112160656195725) (lf 8486511179185817124916) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622825) (lf 999876089399083020) (lf 16711622825) (lf 16711622825)) (lf 105785658228184424395685918) (lf 9482770504547611443392)) (node (node (lf 6241361947) (lf 1112511162878771208) (lf 6241361947) (lf 6241361947)) (node (lf 4362592305) (lf 8781650068370359042084) (lf 4362592305) (lf 4362592305)) (lf 8120770601) (lf 3424597)) (node (node (lf 1026913085091496068) (lf 1071955129416925232) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906611405) (lf 1071977664975962192) (lf 15906611405) (lf 15906611405)) (lf 111830139851395718072385586) (lf 1116978479159509020))) (node (node (node (lf 2483101701) (lf 8412616103305648078876) (lf 2483101701) (lf 2483101701)) (node (lf 132503030800529) (lf 1152996279988125704) (lf 132503030800529) (lf 132503030800529)) (lf 6376087635) (lf 139104664527069)) (node (node (lf 96766755176584) (lf 1135039060378615872) (lf 96766755176584) (lf 96766755176584)) (node (lf 4362575931) (lf 8707601877799440515098) (lf 4362575931) (lf 4362575931)) (lf 8657838175) (lf 3326221)) (node (node (lf 121508719730843) (lf 98415686582284) (lf 121508719730843) (lf 121508719730843)) (node (lf 1153027620231151800) (lf 1062946276331094064) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16846282987) (lf 3309933)) (node (node (lf 3288670245) (lf 1112510067527876678) (lf 3288670245) (lf 3288670245)) (lf 1513262256791076936) (lf 8121131109) (lf 1035930178541109306))) (node (node (node (lf 1122439) (lf 8264925058224903012382) (lf 1122439) (lf 1122439)) (node (lf 134702591025317) (lf 8781343810401557757964) (lf 134702591025317) (lf 134702591025317)) (lf 68725987057749) (lf 141304358887615)) (node (node (lf 10671562903) (lf 9371972933313251541088) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472891) (lf 1062934181703188506) (lf 139101174472891) (lf 139101174472891)) (lf 1876069) (lf 3309867)) (node (node (lf 14966579355) (lf 806241100657721370) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848834) (lf 8781541995173441486908) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1135039063399416012) (lf 3416479)) (node (node (lf 828759099802173576) (lf 6936606350433440595976) (lf 828759099802173576) (lf 828759099802173576)) (lf 6241820755) (lf 9298276040562678857908) (lf 131956831551590))) (node (node (node (lf 9740205152083657170948) (lf 1117024660258488360) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1564823) (lf 8781442889593360089100) (lf 1564823) (lf 1564823)) (lf 139103322218653) (lf 70926889590849)) (node (node (lf 10404368998033204142098) (lf 630578722608611336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228341791) (lf 8781496945983028166692) (lf 4228341791) (lf 4228341791)) (lf 131407143526567) (lf 3227975)) (node (node (lf 1335331) (lf 1062947929356861476) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 9445804925813288452156) (lf 13490512009) (lf 13490512009)) (lf 140203773485231) (lf 837753103238774808)) (node (node (lf 892941) (lf 6493992579054663139336) (lf 892941) (lf 892941)) (lf 14967038151) (lf 17114833147) (lf 9150341748868272947224)))) (node (node (node (node (lf 548899) (lf 6862999529118679597084) (lf 548899) (lf 548899)) (node (lf 1450033) (lf 8707709954294892953608) (lf 1450033) (lf 1450033)) (lf 16711950537) (lf 141304224768237)) (node (node (lf 11745353873) (lf 1144046258828066868) (lf 11745353873) (lf 11745353873)) (node (lf 8254873627) (lf 8191345237617185357836) (lf 8254873627) (lf 8254873627)) (lf 9371954918371161194702) (lf 3318163)) (node (node (lf 51131384569883) (lf 806229005090111500) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543153) (lf 8191201142220318539824) (lf 4362543153) (lf 4362543153)) (lf 1925227) (lf 3244381)) (node (node (lf 11342766243) (lf 103359462211635) (lf 11342766243) (lf 11342766243)) (node (lf 5436465223) (lf 1153043558988234832) (lf 5436465223) (lf 5436465223)) (lf 2007251) (lf 1035920282936459304))) (node (node (node (lf 9463472261) (lf 1080987066340999196) (lf 9463472261) (lf 9463472261)) (node (lf 1080969475564830864) (lf 8781650052977196253192) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 8255135771) (lf 9445872513900345131228)) (node (node (lf 10403111059) (lf 1080987069293789256) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860085) (lf 8191147086930162090010) (lf 68723570860085) (lf 68723570860085)) (lf 8657838161) (lf 3277077)) (node (node (lf 120958896808090) (lf 990868891822161932) (lf 120958896808090) (lf 120958896808090)) (node (lf 581699) (lf 8707854091473201627184) (lf 581699) (lf 581699)) (lf 8389501035) (lf 3359091)) (node (node (lf 3825541129) (lf 1112519963132674118) (lf 3825541129) (lf 3825541129)) (lf 1513262256791076936) (lf 8389566517) (lf 1116998270368809024))) (node (node (node (lf 1237127) (lf 8264979101420431556638) (lf 1237127) (lf 1237127)) (node (lf 1098979476296319140) (lf 738667310071709708) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 105181121531399715726983196) (lf 9445881521099734106334)) (node (node (lf 14429708439) (lf 1144046261780856928) (lf 14429708439) (lf 14429708439)) (node (lf 106115557138589) (lf 9445723842328297963546) (lf 106115557138589) (lf 106115557138589)) (lf 15369789605) (lf 3424565)) (node (node (lf 999903581552459926) (lf 1112497969947000858) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127007083520135) (lf 1062952873400860732) (lf 127007083520135) (lf 127007083520135)) (lf 69826438291503) (lf 3383707)) (node (node (lf 483363) (lf 8190984947447971807240) (lf 483363) (lf 483363)) (lf 1745107) (lf 2089207) (lf 1135043455203901560))) (node (node (node (lf 92919001391241) (lf 1080987067548958766) (lf 92919001391241) (lf 92919001391241)) (node (lf 2023575) (lf 8117414146134136815628) (lf 2023575) (lf 2023575)) (lf 9298167940976811344028) (lf 141304359002305)) (node (node (lf 120407194837147) (lf 806234502379896840) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575599) (lf 8191246171619522560036) (lf 12953575599) (lf 12953575599)) (lf 1108016365720846502) (lf 3195211)) (node (node (lf 1017911383462019235) (lf 891809487940640816) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876635) (lf 1071965570347958342) (lf 876635) (lf 876635)) (lf 8855513644349823500462) (lf 1008889889079164952)) (node (node (lf 7315365937) (lf 8117306057544056471560) (lf 7315365937) (lf 7315365937)) (lf 122609976631447) (lf 17114816747) (lf 7084387477402337886232)))) (node (node (node (node (lf 1335429) (lf 7084387479601361141788) (lf 1335429) (lf 1335429)) (node (lf 106114751783081) (lf 8191246156226359771144) (lf 106114751783081) (lf 106114751783081)) (lf 1117015867253227672) (lf 139105067180221)) (node (node (lf 113260302041222) (lf 1080987068354265146) (lf 113260302041222) (lf 113260302041222)) (node (lf 138001394393243) (lf 8781650055176219508748) (lf 138001394393243) (lf 138001394393243)) (lf 9371954918370892693662) (lf 3227913)) (node (node (lf 4093878285) (lf 738667312688955404) (lf 4093878285) (lf 4093878285)) (node (lf 141300197744829) (lf 891809488611885104) (lf 141300197744829) (lf 141300197744829)) (lf 8255299691) (lf 3162463)) (node (node (lf 11745419427) (lf 999902483382517820) (lf 11745419427) (lf 11745419427)) (node (lf 7449731143) (lf 8707863122861712195676) (lf 7449731143) (lf 7449731143)) (lf 2023635) (lf 1008901983707070510))) (node (node (node (lf 1155205) (lf 1080989265364287516) (lf 1155205) (lf 1155205)) (node (lf 1482931) (lf 6051225687487578062860) (lf 1482931) (lf 1482931)) (lf 14832853147) (lf 9335178535360133824700)) (node (node (lf 5704491033) (lf 1080989268317077576) (lf 5704491033) (lf 5704491033)) (node (lf 68723839311925) (lf 846761397710192666) (lf 68723839311925) (lf 68723839311925)) (lf 17248821469) (lf 3244315)) (node (node (lf 1302559) (lf 1062926485121556492) (lf 1302559) (lf 1302559)) (node (lf 15369674953) (lf 8781650074967428808752) (lf 15369674953) (lf 15369674953)) (lf 139104127639781) (lf 3252619)) (node (node (lf 101716705222821) (lf 129754385449040) (lf 101716705222821) (lf 101716705222821)) (lf 14430150867) (lf 16712114389) (lf 1035937875122503752))) (node (node (node (lf 13356032135) (lf 8265042157312772997160) (lf 13356032135) (lf 13356032135)) (node (lf 1564857) (lf 8781388846397831544844) (lf 1564857) (lf 1564857)) (lf 123709890978005) (lf 9408965512754617893054)) (node (node (lf 204823) (lf 1117024664285020260) (lf 204823) (lf 204823)) (node (lf 864795044787683484) (lf 8117360116132747804708) (lf 864795044787683484) (lf 864795044787683484)) (lf 16443547813) (lf 3359035)) (node (node (lf 4362313753) (lf 806241101328810020) (lf 4362313753) (lf 4362313753)) (node (lf 1035945575462789254) (lf 8707854098070271393852) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 13503584176538181550126) (lf 1008892084880957468)) (node (node (lf 499761) (lf 6051225685288554807304) (lf 499761) (lf 499761)) (lf 2007253) (lf 13872528070710259515448) (lf 6862891440528599253016))) (node (node (node (lf 7379382255801213173892) (lf 9297996781644673400884) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953526453) (lf 9445579719443640451084) (lf 12953526453) (lf 12953526453)) (lf 1826911) (lf 141304224751857)) (node (node (lf 981871590655615122) (lf 846775145363636232) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325087) (lf 990882084149657636) (lf 12819325087) (lf 12819325087)) (lf 8121016421) (lf 3178833)) (node (node (lf 6778429477) (lf 98418102501424) (lf 6778429477) (lf 6778429477)) (node (lf 1925325) (lf 8781641079862801956934) (lf 1925325) (lf 1925325)) (lf 141303419363565) (lf 810733704497758236)) (node (node (lf 7315169293) (lf 6936768480020026228744) (lf 7315169293) (lf 7315169293)) (lf 14430150857) (lf 16846119099) (lf 1080987066072563736)))) (node (node (node (node (lf 89070240841860) (lf 9150449837458353291292) (lf 89070240841860) (lf 89070240841860)) (node (lf 132504104607919) (lf 990866690986868744) (lf 132504104607919) (lf 132504104607919)) (lf 1794139) (lf 141304224719037)) (node (node (lf 9731940489) (lf 9150593972437638709312) (lf 9731940489) (lf 9731940489)) (node (lf 1126003273486450842) (lf 6493992588950267789338) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 70925010329693) (lf 3195149)) (node (node (lf 6241624093) (lf 891789696731340812) (lf 6241624093) (lf 6241624093)) (node (lf 141300197728433) (lf 8781541988576371720240) (lf 141300197728433) (lf 141300197728433)) (lf 16040960235) (lf 3318163)) (node (node (lf 15503515783) (lf 1153024870713393212) (lf 15503515783) (lf 15503515783)) (node (lf 1695943) (lf 9445804943405474496604) (lf 1695943) (lf 1695943)) (lf 2056371) (lf 900818891184865332))) (node (node (node (lf 2617319431) (lf 1144046257217454108) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 693631313797922828) (lf 1482805) (lf 1482805)) (lf 14698569883) (lf 115457138711704186634747966)) (node (node (lf 10182981046451145162756) (lf 1144046260170244168) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 8389107765) (lf 891797393983979546) (lf 8389107765) (lf 8389107765)) (lf 15772475619) (lf 3178785)) (node (node (lf 10551960982613777399830) (lf 1071955127001006092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125358017413252) (lf 891816085681651772) (lf 125358017413252) (lf 125358017413252)) (lf 139104127590605) (lf 3449251)) (node (node (lf 6789194545579406164104) (lf 140749501890640) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14430134419) (lf 16980549813) (lf 1117015862554853472))) (node (node (node (lf 9740205143286557491204) (lf 9298167911833444024360) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1564851) (lf 792710505600253964) (lf 1564851) (lf 1564851)) (lf 139103053766813) (lf 70927023808609)) (node (node (lf 12416393353) (lf 1144052859924365436) (lf 12416393353) (lf 12416393353)) (node (lf 1135011022429913244) (lf 7305757420083579682852) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 7449927751) (lf 3522881)) (node (node (lf 1297089471254331416) (lf 135800692539428) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 44535120453641) (lf 8781650081564498575420) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735783) (lf 702645114417414168)) (node (node (lf 303117) (lf 8117261021547782684680) (lf 303117) (lf 303117)) (lf 52232641372183) (lf 1153058410315284664) (lf 6420223625954293252120))) (node (node (node (lf 147336437276676) (lf 1080969475765305396) (lf 147336437276676) (lf 147336437276676)) (node (lf 12953526441) (lf 8707754992490189996044) (lf 12953526441) (lf 12953526441)) (lf 69825364418591) (lf 9482770506747171700960)) (node (node (lf 1286173) (lf 135798813491208) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 1153011673150914596) (lf 17114325151) (lf 17114325151)) (lf 6912811049) (lf 3293521)) (node (node (lf 125905424130181) (lf 999897535378866224) (lf 125905424130181) (lf 125905424130181)) (node (lf 128657491869900) (lf 9445795924111591833670) (lf 128657491869900) (lf 128657491869900)) (lf 140753663541484) (lf 1008892088102420508)) (node (node (lf 11879702695) (lf 8191147077034557440008) (lf 11879702695) (lf 11879702695)) (lf 16711950551) (lf 70926889492573) (lf 7084306414808068325404))))) (node (node (node (node (node (lf 155655) (lf 9150341751067296202780) (lf 155655) (lf 155655)) (node (lf 16040452263) (lf 846751502105542664) (lf 16040452263) (lf 16040452263)) (lf 16711950549) (lf 114852675792889672658419772)) (node (node (lf 112160656171140) (lf 1080987067951611956) (lf 112160656171140) (lf 112160656171140)) (node (lf 16711622809) (lf 1062926485121794060) (lf 16711622809) (lf 16711622809)) (lf 140202833862815) (lf 9482761497348356702400)) (node (node (lf 1946378253) (lf 1062947927477813256) (lf 1946378253) (lf 1946378253)) (node (lf 4362575921) (lf 7305757426680649449520) (lf 4362575921) (lf 4362575921)) (lf 1621351947657871400) (lf 3490133)) (node (node (lf 8412526037914533249156) (lf 1153019922709741616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832738445) (lf 1153042459476590672) (lf 14832738445) (lf 14832738445)) (lf 2023669) (lf 900812294115098664))) (node (node (node (lf 106501) (lf 1080973872201269276) (lf 106501) (lf 106501)) (node (lf 132504104607889) (lf 8191345235418162102280) (lf 132504104607889) (lf 132504104607889)) (lf 8255168603) (lf 139104664527037)) (node (node (lf 1204243) (lf 1144046259633373248) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 7305703371390492999706) (lf 68723839311931) (lf 68723839311931)) (lf 70925010313297) (lf 3178773)) (node (node (lf 121508719730829) (lf 135799081926668) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151792) (lf 1071953475720052784) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1126030764565946594) (lf 3162479)) (node (node (lf 2751766537) (lf 1112511167039520838) (lf 2751766537) (lf 2751766537)) (lf 1513262256791076936) (lf 8121131093) (lf 1135009370343440442))) (node (node (node (lf 10134560903) (lf 6862999530218191224862) (lf 10134560903) (lf 10134560903)) (node (lf 134702859460773) (lf 6493992581253686394892) (lf 134702859460773) (lf 134702859460773)) (lf 68725987057693) (lf 140204578824415)) (node (node (lf 10268893319) (lf 1080990369439334496) (lf 10268893319) (lf 10268893319)) (node (lf 103916399665309) (lf 1071941381092147226) (lf 103916399665309) (lf 103916399665309)) (lf 7315693605) (lf 3309873)) (node (node (lf 122608365592731) (lf 1112485875318915098) (lf 122608365592731) (lf 122608365592731)) (node (lf 98530627489893313900199942) (lf 9445624781828193304636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1135037413930598604) (lf 3441021)) (node (node (lf 828759099802157192) (lf 7305541231908302716936) (lf 828759099802157192) (lf 828759099802157192)) (lf 7852499029) (lf 991351) (lf 136355549151352))) (node (node (node (lf 92918464454791) (lf 1144046258022760488) (lf 92918464454791) (lf 92918464454791)) (node (lf 2023615) (lf 9445525676248111906828) (lf 2023615) (lf 2023615)) (lf 139103053717661) (lf 70926889394241)) (node (node (lf 10404369013426501156891) (lf 1112466082901360648) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341883) (lf 9445579732637779984420) (lf 8523341883) (lf 8523341883)) (lf 127008828350631) (lf 3293511)) (node (node (lf 303139) (lf 1112519960850972708) (lf 303139) (lf 303139)) (node (lf 13490512009) (lf 990900775847329862) (lf 13490512009) (lf 13490512009)) (lf 140203773452463) (lf 900803498022076440)) (node (node (lf 4094042149) (lf 6936714436824497684488) (lf 4094042149) (lf 4094042149)) (lf 14967038103) (lf 16980599019) (lf 9371702677753190219800)))) (node (node (node (node (lf 9518817198302440767492) (lf 7084360458003596869660) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4362477615) (lf 9445579717244617195528) (lf 4362477615) (lf 4362477615)) (lf 15101141145) (lf 141304224768221)) (node (node (lf 13892837521) (lf 8265006138411358617658) (lf 13892837521) (lf 13892837521)) (node (lf 94905178124558541550665754) (lf 8707854071681992327180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8265145767599913156766) (lf 3383707)) (node (node (lf 237581) (lf 1112473779751305228) (lf 237581) (lf 237581)) (node (lf 8657575985) (lf 8707709976285125509168) (lf 8657575985) (lf 8657575985)) (lf 7449976939) (lf 3277149)) (node (node (lf 11745435815) (lf 103366106153020) (lf 11745435815) (lf 11745435815)) (node (lf 6376005711) (lf 1071986461069115472) (lf 6376005711) (lf 6376005711)) (lf 2007219) (lf 131952670801960))) (node (node (node (lf 11074084997) (lf 9150593952646429409308) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 9445732839631948070920) (lf 1466419) (lf 1466419)) (lf 14967087323) (lf 9445872513900345131196)) (node (node (lf 14161207443) (lf 9150593976835685220424) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 8707655920994969059354) (lf 4094124061) (lf 4094124061)) (lf 15101321437) (lf 3326229)) (node (node (lf 990895282651873420) (lf 1112510063635562508) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 680003) (lf 8781641067768174051376) (lf 680003) (lf 680003)) (lf 1639378441399517284) (lf 3391859)) (node (node (lf 97318121824421) (lf 120958292295760) (lf 97318121824421) (lf 97318121824421)) (lf 184724396580936) (lf 7852433461) (lf 1135012668878323776))) (node (node (node (lf 1368199) (lf 1144046257351671838) (lf 1368199) (lf 1368199)) (node (lf 1098981675319574692) (lf 8117306059743079727116) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 12839492374438441861148) (lf 9445881521099734106302)) (node (node (lf 14429642887) (lf 9298276029010826690656) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472885) (lf 6936768495413189017636) (lf 139101174472885) (lf 139101174472885)) (lf 16443613413) (lf 3359031)) (node (node (lf 4362330141) (lf 98416626106394) (lf 4362330141) (lf 4362330141)) (node (lf 1035945575865450695) (lf 1071960072789819452) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 13503584176538450182222) (lf 3441023)) (node (node (lf 876603) (lf 8707493781512778776584) (lf 876603) (lf 876603)) (lf 14832804051) (lf 2023655) (lf 1144052853481914492))) (node (node (node (lf 110511187435657) (lf 1144046258425413678) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076653869361316282518) (lf 8191201122429109239820) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9298167940976811278492) (lf 141304358969585)) (node (node (lf 120407194820755) (lf 1112479277041090568) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953575583) (lf 8707755005684329529380) (lf 12953575583) (lf 12953575583)) (lf 1108012517094375590) (lf 3244363)) (node (node (lf 1351717) (lf 891811144321777712) (lf 1351717) (lf 1351717)) (node (lf 1486246157188972610) (lf 1153030364848586822) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 9372026984762365821102) (lf 131951597060120)) (node (node (lf 7315267597) (lf 8191093033839028895752) (lf 7315267597) (lf 7315267597)) (lf 118211661586583) (lf 17114816731) (lf 8264979098121896673304)))) (node (node (node (node (lf 1204359) (lf 8264979100320919928860) (lf 1204359) (lf 1204359)) (node (lf 97318524493969) (lf 8707754990291166740488) (lf 97318524493969) (lf 97318524493969)) (lf 1117010369560772760) (lf 139105067049149)) (node (node (lf 113261375783046) (lf 1144046259230720058) (lf 113261375783046) (lf 113261375783046)) (node (lf 855787295844221082) (lf 9445732841830971326476) (lf 855787295844221082) (lf 855787295844221082)) (lf 9371950412022486253726) (lf 3260681)) (node (node (lf 6241361933) (lf 1112479277309526028) (lf 6241361933) (lf 6241361933)) (node (lf 141300197744817) (lf 8117459201921619902512) (lf 141300197744817) (lf 141300197744817)) (lf 909419) (lf 3211615)) (node (node (lf 15503515811) (lf 1112511166368432188) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 9445732885811436437596) (lf 7449862223) (lf 7449862223)) (lf 2023603) (lf 131953073455150))) (node (node (node (lf 1351813) (lf 9150611967044938924060) (lf 1351813) (lf 1351813)) (node (lf 1532083) (lf 6493947545257412608012) (lf 1532083) (lf 1532083)) (lf 14967070931) (lf 9445872510601273245884)) (node (node (lf 5704687641) (lf 1080990367828721736) (lf 5704687641) (lf 5704687641)) (node (lf 4362575901) (lf 8117414153830718210074) (lf 4362575901) (lf 4362575901)) (lf 140752589668572) (lf 3277083)) (node (node (lf 6375596059) (lf 1062947927746248716) (lf 6375596059) (lf 6375596059)) (node (lf 15369576581) (lf 9445732861622180626480) (lf 15369576581) (lf 15369576581)) (lf 139104396091621) (lf 3375481)) (node (node (lf 97318121808009) (lf 135805524607056) (lf 97318121808009) (lf 97318121808009)) (lf 14698586323) (lf 16712114357) (lf 131954818285640))) (node (node (node (lf 1122313) (lf 1080973873006575656) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 9445471633052583362572) (lf 1515687) (lf 1515687)) (lf 139103322218715) (lf 2105473)) (node (node (lf 204809) (lf 1117024664419237990) (lf 204809) (lf 204809)) (node (lf 1135012671898730676) (lf 8191147092427720228900) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1099008066820260004) (lf 3350935)) (node (node (lf 6510092317) (lf 891811143516471332) (lf 6510092317) (lf 6510092317)) (node (lf 1035945575865442438) (lf 8781641074365243818044) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507192090855) (lf 131954817695811)) (node (node (lf 401421) (lf 6493947543058389352456) (lf 401421) (lf 401421)) (lf 16443482325) (lf 17249018101) (lf 7379400274593406222360))) (node (node (node (lf 7379454313395251101828) (lf 7896071253637961613364) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416622761) (lf 891789697402585100) (lf 12416622761) (lf 12416622761)) (lf 53332690001951) (lf 141304224751809)) (node (node (lf 981886983952629915) (lf 891811141637423112) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 999889283538616356) (lf 17114325179) (lf 17114325179)) (lf 6913040425) (lf 3211601)) (node (node (lf 125905424130211) (lf 135801497845808) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794255) (lf 8707863110767084290118) (lf 1794255) (lf 1794255)) (lf 132507192107185) (lf 837755302262030364)) (node (node (lf 7315365901) (lf 7305703361494888349704) (lf 7315365901) (lf 7315365901)) (lf 16711868629) (lf 9372081034554964132026) (lf 1144046256949018648)))) (node (node (node (node (lf 1089541) (lf 9298023790048298139676) (lf 1089541) (lf 1089541)) (node (lf 132503030849681) (lf 999873890375827464) (lf 132503030849681) (lf 132503030849681)) (lf 6376104027) (lf 141304224653533)) (node (node (lf 11879456909) (lf 9298167925027583557696) (lf 11879456909) (lf 11879456909)) (node (lf 1126004372998078618) (lf 7305649328194964455450) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6510338141) (lf 3244301)) (node (node (lf 51131384569869) (lf 891811141905858572) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197695665) (lf 9445624775231123537968) (lf 141300197695665) (lf 141300197695665)) (lf 15906726115) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 1153057306910392380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845519) (lf 8781713150650979549278) (lf 16040845519) (lf 16040845519)) (lf 1859795) (lf 1008905282241953844))) (node (node (node (lf 4764803079) (lf 9298275991627431346204) (lf 4764803079) (lf 4764803079)) (node (lf 4094074917) (lf 8117261023746805940236) (lf 4094074917) (lf 4094074917)) (lf 16846119067) (lf 115457138711704186634616894)) (node (node (lf 10182981059645553180690) (lf 1080987070099095636) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 8389107741) (lf 8707755000186771390490) (lf 8389107741) (lf 8389107741)) (lf 15504007331) (lf 3211553)) (node (node (lf 10671579287) (lf 1112519959240359948) (lf 10671579287) (lf 10671579287)) (node (lf 125358554284164) (lf 8117459208518689669180) (lf 125358554284164) (lf 125358554284164)) (lf 9298240007368016167116) (lf 3187075)) (node (node (lf 828759099802173604) (lf 5682227753418909384712) (lf 828759099802173604) (lf 828759099802173604)) (lf 14698569875) (lf 16443547861) (lf 1135030261064368224))) (node (node (node (lf 9740205152082650513412) (lf 9371954888128416448552) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466535) (lf 8117360102938608271372) (lf 1466535) (lf 1466535)) (lf 123709890928845) (lf 70927023808577)) (node (node (lf 101165338640520) (lf 98418102820912) (lf 101165338640520) (lf 101165338640520)) (node (lf 1135012671898681500) (lf 846766895268331556) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 6912794663) (lf 3547567)) (node (node (lf 1297089473536049180) (lf 990890335318802468) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4899528713) (lf 9445732868219250393148) (lf 4899528713) (lf 4899528713)) (lf 132507192058031) (lf 711652313672171544)) (node (node (lf 892965) (lf 8191047997842755108872) (lf 892965) (lf 892965)) (lf 14967038163) (lf 8523849851) (lf 7084306412609045069848))) (node (node (node (lf 85771571798148) (lf 9298023803242437673012) (lf 85771571798148) (lf 85771571798148)) (node (lf 12953526425) (lf 8781541968785162420236) (lf 12953526425) (lf 12953526425)) (lf 105785658228184424664186958) (lf 9482770506747171700928)) (node (node (lf 237595) (lf 990890333439754248) (lf 237595) (lf 237595)) (node (lf 9371810785588751483038) (lf 8191345250811324891172) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8121000009) (lf 3342673)) (node (node (lf 125906229436549) (lf 1112511165563125808) (lf 125906229436549) (lf 125906229436549)) (node (lf 1810637) (lf 9445804931310846591046) (lf 1810637) (lf 1810637)) (lf 132507124990128) (lf 1026906486611935260)) (node (node (lf 131403519221927) (lf 8707655911099364409352) (lf 131403519221927) (lf 131403519221927)) (lf 15101255833) (lf 70926889492541) (lf 7379454319987958022172))))))
set_option maxRecDepth 524288 in
private def p24657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c35746d18e821b42007c741001d1c1e38f87068e2b1d1439747018e3a1d42372c7350dc91a2e39f868a8d131cfc34446f18e7e1c9a377c73f0e29161639985848ddb1cc42c243b38e020eca1b7c6f106dd1bae377836e8da31bb41b7468b8dd60dba128c6d104a1003e345800e8d131a240074c2b80620cf2429c5cd10a52f3e2e78bce8327173c0c9464d8b9a193214fc237053d0a7611b829c8cab173432a464f8b9a193a329c5cd0ca502ce11d80b289df173c27744f38b9e13ca275c5cf09d52e8e2e78ba289db173c27644f18b9e13c20b6c23902d90fc62e883f08e530e8c65045978b2e30aa38cc7290e31330e01b837f07ae13541a04cc187360df264ec433193931261bf8c48980b0e64602419f83fa067a65fc1fd04dd1cae38e872a997b0dfc65dc3d1068132e631d8552996f0e8c102856c996b00c41bf83d100930da419d4047808e01241374cb1804232c2659c05d0d331b5c34c4cb1995232be37b8cad8d3a01f2655c35b075132a61ae83a8994f179c652c5b90c5d328e1bf83d1006e0cea613c605089d2ede01f8c26831712cc342418384a216145db86d0802b062c00a81829943013c1038096993f04fc1374c9d8862168a63bc0b118b918d634186350d091ace3a086b28d8331dc3604c9b84fa0c82648c43b028a324251ccc9b147204145364c9b8202045c55b4c998356018a64bc6930d3b1d0434e4c95806e0cf2649c0211913322403e4c9181ea30a600b809490d717bc3284869804230a242ec86910ba19744354c8f8c8a08242b7429b846e0bd414d4c8d822a040c08c8a3e991712ac22746b1846e0a6a353c6b1017a1cfc3534c898d3a1d043498c80990f0ed42d14c3998720e340ea8c8583b22d32641c1ab00b532060d58bbc8e5f1cbc2c24c7f820604645614c7d802e03ea63dc019030931e600c818098ef1ca434b4c75889631ce38586f698e30f0c1a047238e461d0437b4c6986fe31a2354c69300cb1d04354406380ca00040314c6998d211a2637c3d7079e316a636c3d108d131ae3508c4702c531a61eb83cf18b91aae39a86aa98cf02a40744c65831e082a14cc2370531318e0ad8c618d621cfc35e4c5f808a027404b4c438c86310a361c6d70d8531761be8c5b8a4a148c2d14c4586c2311262cc30702bd315e0188369067931560a2812898a708f406b802318a302a405d464b8c96124a627c6430add18d62d88634989b17ac14c4c4b84fe0c82352c6d70d4931261e8846a988f1ca4360470b8e821c2a622c1ab00bd310e2598492988310bc2494c3f813630f602280a4987710bc32184b1092530e60ea81d9168530de022809d012930d608c844e98670d841d74c318ba2173424b4c2f86e60dc4616c5d10b9a1232615c25f0b4213b2614c07d0d361a7439f87410d621a4c072800700bd2e5e2568b96984f008402f4c1f8202307c60b46b78e521ada612c5790add308e02883508c3b00c403c46118c2218742d14c2180960d941a94c1f8d361cfc3588c0a983b08ec11c801c8d8f1c743634c1b8dfe1c4c1d3836b089530661c48086982f009c087807c982b12a41d747258e3a1c92609c383010d125601b833e892312541bb84908ac30de41bd848e8ab315842ac837c8ca31734328428580620da419f4279850a0712125c23504f2092a14bc237052d1bce379836e98230e9c607c6a50dae1bfa14bc2f5052d1a5639a86948e9b1d04391467385e219cc194428f87fe125a119c233051d1d2e3a6874a981b09941944c0b81520392604c3691405301e34d807c8e932ebc34d46df8e2a1cfc37a46dd8dba1b7c3a446cd8e7a1b3236ac74d0da92f9e2e58be6980b0f942474c038796168a600c5b90a6e18b25ffc59b0c612ff62e5828517cd2fee17d856c97f3098c12a81c48bbb172c14285dc8da7172c2ee46bb84a21b4c35d4bf78b9a179432647038e8a1c0a5fac10f01fe044c51f4bf3846a0b3c13a85bd04951b6e2e786da8e771cf439d424f846a093a5f8c23504ea092a5f7c15d0d3a1d0435f4bed8b7a18c25f5c5c317d308d4125472d8b9616dc13d85dc8d1f1a3c39685848db712e427746cb8db61d1436546cf8d1e1b3c1284be78b6217725f2c59d04dd2f8e2f285a297c317041264249846a0922126c23504992f7e0ee81df14c52f7656c81e5148d214e2f2864e90a307944f8419f82d2067a356c7290d5918de21a80f48c6718dc2c4863285571ff442882ab10a52f6e2cc84d68657173c0cb84bf09d90c9e1958255064d236645188d90cb6236a5ecc28303892f5e18f831704dd1c861f283508d1b1a343904bd587122f4e019808297a309f40e2832384c60c8a5d2c03517491b4e39e86d2838f00d41c180828327064c27841c18382095c0e34bcf833612e42764bcd812a025c03b8075019a0be41418baa977b0d7c5de4bcb8d421c3e394870e979314745e4801502da13bc2698569068214fc2f785bb076e168a5e4c197032a15b25e3c5b90b452f1601281a700bd1b1634686c4978714741be4bc1886e168a5dfc43b06f92ef601f805e97770a0c0df4bb984fe0ca25dbc7450e5d1b8639f86e08d93090412886c90e9a1b3a5dac1b700ed2ece06b815c97631a445d7c73f0d612eb61cf85709757173c0c9826e97530e8c04d4ba782ee05f400e4ba587060cf25d1c19309d92e8613882a30621) (q (ReplayFast.packedGroup 6 0x1ab467546bb887e10f46bc46ad807e1c3434a8ba08bf72efc292852319d9136e01f80d700462ad405480bd0d5a1a5c5d0444d8706027c0a2843b012a02641be801704021cf407d40ab967a02ac6b5413d8d7604f2055c35900462cf401f8d2f0d2e311c34886e10d261c2c34c832d01ae320c5a4838b006a0e0c4c7898d1322264c6ba8707179a2c246bb8b4b0726107c24f8347048202ac0ae816307ba04ec187830d16a2137c26d82510bf62d3428e857506fa10fc21e8d79068214fc1e185f9089935e626484cf0b4517ee24f841f19d6113c1e385fb0e2935de1c58bcd16122efc28e8c84979b027c5e64d7599060e2c01a8383025a021a6b5cb4f1a1f00fc011835f1a1d34fe25d852519d9329e59e8a0719062d2469f8ca68d4f107c06b8023015204dc3538cd29a7f0e8c5a78359007e008c687cd2f199f1a443708c8e994f0e2c1c1803506760f0c01f802306be34bc34986910e161b846758c8f199d320e1c58383006a35c465a8d3f071600d41c1898f1326320c55a8123086a0df41e88c4906760d0423884b51a1e329a641ca071ad62c2459e80d7004634fc054803f071600d41c1898f13260f44641833b06821a4c34883590d661b846aa8c8f16962d3c257842f18d20df42dc85e70a6a316c31783df19a935ce09180869a7f0e2c01a83831a7e35c61e88363067534fe1c58d3f156a35be0918d6d806a304a69fcb3d1ada34fa667cccf169d35b66b68d6b161135b601f80d70046320c05486930d6635541d08b4a9ad70e2c6b4c0350706027c0414d67895e11a2535c41d08950e2e53581dd0715337e018838118560cec2648cef19be33b206ec0dd01b609ba6b2c42f070a12bc23583d3079635426b1ccef1a0533162118d55093e2ebc6624d61826e307a6afc5b909ad35761cb868a997f08040494adf812a32fc04b438b87162b7a6a7c149029609ba65fc2f9197d0e2e1c58d13169a07945354bb5805e01140508bb499d7127c675438b86d20e2a66fc43f06f91f5e1d0837c8e7b17cc14c43ed87da0f021c5c38b03ba29aa383c135028a057424f8b4a87172b7c5358a070042337c08b807d0d3e1a5439e8cdf14d6281c010811700fa1a6c3838d13169a0e2c350870f188e1f5c1af8b3d0baa0d4c5a5849f083e112c1e184951a9e04d45d94d4f8e7e026c0528205179d1f5e5358021022e01f434d8d13169a0e2c34f8695088634bc01f8b3d0baa0d445a5849f01ae04cc3eb83ff104535260bc801c8e7b00e40288d4916790e2e1c5873c99bf281c3838d4f167a2d2402885d516960e74535837f19462b7c6ae8ab5086a0df40fa8cde9abb29ac09b8429183d356e06b8c4d0d3e1a546acc1a700c5337e66f8b4c9aaf09540a64d55826e10a40724d4f86be353a6a9c4b508d1353e5358d41821e353a684c10f1a1234ba69cc04d009e09ba39ec3a31a821cf2699c3811a71327e0a18c9e8e0f34cc1b18b3c8b0b1c1c2c24d519a4a0df2699cd33140d353e0108d09007e34ba699ca6b021e29ac010807d14d60d64010803f1a653536286837c9a9731840ae4d4986be34ba6a3c05504dd351605480bc9a870f7c1e04d418a1e2d3a69fccb5140d34f628e8bbe8e3f0bd438f4d3b81ae1d7269cc4d319e134de0d38bbc9a6b1a7460b4d338d3e34c634a8d2f81ae0172696c3891a5700cc0434d298a3a3302693c39509ba0d12692c5211a47147c2d14d218a8a0df42fc841d08a1347e64e85a30a420df268ec5211a31346e28e83a31a31201e27f88069a330e041be4d178a2e1b4268ac6db0ad9344e1c08c949a23006c0c24c9589a63252687c3810992133c19a8c9d08e214d41be4d0d887a168a685c625193a0df2659ccb30dd1342664b807c9a0f00dc2698cbc9a0b0e8c61b4d03867a0cec1be84c9099e0edc21c85a299b300c466c4d0186d201d267fc61f0a7d2fae13b8bea99fb00dc269834099f733b419c4cf98d0e1a142f2865499ef0bdc2f8865499eb12e42764c8f872a323a679c5f908a133c628e85770a850dbe35b836e99df148428f8ced879a0f542d14ceb883e112a674c6a500f903461f480d099cf0e0426785470b760d02672c57b0a8e338e2dd863099c30f0c05e4cdf8702263c4c985210a3e077456f80371986134c2d183cf068133762a384670681336e1dc80b299b30d94025807499af0d8c5d24cd58c861232669c0a919a30424072429b8bea0a6a65dc035070e32ea263c4c70a0d2efe1cf8bbe999f0e7c5a54ccd8b7e135a665c04b003933261f2834e998f14443684cc58e12112a658c383006a020239ec3a1073a2d2c59e841f0e7932ae1ce805103f2026a1d9c4cd09aa168a055c3c507b602ac1d94ca98b6612e426b4ca1975e108c65080e481d32ebc21180e91943002c3454c918846319a647c4dd04813136010807c987714443454bcd840a02625e4c39b06a12e861af805c8dbb1b743044751873a014404d47458be20bdc14c4741836606ec137473f873a014404a473d865a1a2a39ac37717911cce0228bcc8e630e34658472f871a32aa390c38d1951192e1d18c8e8c7f0e7c325463d83a62f7a2eac3990e41171e2e385d48b93172431f43498b9218f21a2c32d068909061968348846308c41204347865a0d1a393c2e117411c7e11b8c4c8e3b0e846484705873e30ea376c73d0dd91b5e39e87048d5f) (ReplayFast.packedGroup 6 0xa0e141826e9ce7049c6954e618c363982314c6290b451b3e01d86ce9ce3014400e4e6f87d213a41374e6d98b636c2735c361075139a625483aa9ccf0d746974e658dfe1b0c731c1131765398630785a28e4300fc1ae87209c8f0e74028873f06a204d41ec84808e43391c3904e5f814a36d272ec3af1cb71be434a8e5981ae018a2aac0510dfa1554395836d0a9d33261cc8cc89caf081404f8db49cab0a2c28b80e898e731cc2274e53840a36d2728cd35075136fe1028dbe9c9f34d41d7407f802201fa69acd350ded31ee0088c7a9c9b006419583529c97009469b4e4980960d4a275c4b909d5391e6c4805e9c8b345c37c4e43807e0d7c6678bbc9c831a746e14e3f870e048c7004e0d8a2e383271ec4d10996168a71dc3a1012938e66e28dc28aab0e7437e86f50e561bbc241847f026a0f6404d835703f213642aa4e37893638d61c783aa9b3b0dcc6ce433f80620cfa719c3a300a2138c1a94e3187220eaa717c4d109963272716c185002a05ac12385a299a3108c6684049805a0e0c0244c278232127c20f8c269c57011404e8c5f16923722714c38506f614cc2384e27807e0902712c5f90a5d388e31581289913008408b8c889c432f3c19c4e1f822e33a62278ce90e25387621d83eb1c3702c41e04e1986c617523a4c74900f9385e31085409b4f0c640da822c9b0f10bc2588d869a8f0e146d345c7870a361a139c2730b8d014e0298d469c2b0e0c19d4e13804e01f46078dd89b37048c6cd4e1184d20712707c06d0506037a706c63b0a9d382e25683ae9c1300d41a04d939b260172367c03d0d9d381e37d83a69c0b0bbc0a6825906493046608807c9c07043c0888a708f0b01441ce835084ff09fc192477f8f0a1dfc28087729c0300b40404dff86c60ce26fec37f068137ee01883409bf30dfc19c4df785fa194a6fac387024e021a6f9c3b31be300dc1a04def856e0aec15788709bdb08fc4aa4deb9bc2298a6f4c6b70df5379e2ba8db29bcb032c00e4de383ee07d45674de19bc22c3c0f88ad89bc307ac0f48ae29ba7079c52948119022205c156883089ff13fc6e94ddf835606944f84ddd86f60dcc2ba853e9bb71b543a14dd9871a0ea26ebc37b06ee23562e785cd0ad12186029835289ff13fc432850311a913fe28284ff10c1375602380789ba7215c45a85011175374602885d4984b143c1c8868a9797190c6124485826a0f6424240e58216108c072411b8236370c5e5844a9b9f0fa45d54dcd883e0e3c368447387ee0d42236c46d06e611ca6e5c2f904152eee03a8077031e2eea6e4c07500ee063c06e45fb805a17ea6e3c63b090502160938084961300c45844cd38846334a6e2cc0f0755370e0138d949b8300fc1a3474180ea01dc06287409b7f0e8c04b45fb871217ea6dec3a318bd15261b3807908060d422a0c54106ea15226ddc43b01ed065600e8c1d032a09ba2f4c5e70bd20df209cc0110032062206ac13901aa05726dcc37f06f936de16683249b6b01441ce80968693177c1a445598ab2193a6d9c51d0a8917962f286509b6310bc1cf837c9b5f0e441d44dad89360e925d6c643175936ae01f8c8f1afa1c826d4c2fd0ca9369e25a8d869b4b17e42344da38a1a17e42a24da186f215862b0848d05fa193a6cfc46b01620fec1e04d9d86f6150a6cdc43508d534be0118d2e9b33365c6078d8e9b2f00846cac11700f9364e6c483a699ab0e7c66a4d238a92150c2f38d229b23148428f8d8387ae300a650cca10de90cde19b8d831ad22c1a6c1c3371b0635a44fa4d8f89520e9a6c6c0251a6e1cbc6c4c6990dfd360e1ac8d82967f2d845b18b5b16aa190c1cf842f09191ba63218490866f0d640558b3f003e00dc19b8d8914b227145248a69007e077c5388cf114e6323c37486991a6d36266c48d8b83ba279a6c4cd6b03ba2b726b5c10f0e612cfe6b58359167d34260108d08967f02ac59f8a5914d22714538838d007e008c6978d0f0d2229cc370851d0aee090426c8cb69b0f187c2344b3f81562cfc5028d85982e1a7437b872e967f02ac6c18b4303ba305c56e869d09a62cfa6c1cd310155360626983411aff33bc2a14d7d8dca1be268ac51d0aee08141d187291a2a150a6bdcc7308a535de1d0848e9ad70d646b54d7588461b426b5cd6b01552cfe37b8cbd182a2cfa6b5c1e514d22714698c023007e1cbc69886f89a2f008c6984c13805a0274040438b8a3a15ba055c38b006a02ac07e8c12994f0d6419d4c85872a345a641cadf177f052404a4ba18972168a5a7c439086e35e2375c6e50dd52d361f483509697126420d4b49986e0be462f4b3d8736317238fc0f90e3e03d2584c3670e670e7402583530e660d4255ac04b06ce1752503c575064d264e1c38123010126462fe84ab08a5263e134820a931b02a439ec167001d1b0636080bc8e0f11bc23585bb0bce168a360c00700b917c60548d5485ef17c417b864e81570e2c1c1803501561ab604e80828d4f0e840a28c368bf7028c04140ab815601441ce8a0701ae320c5a4838b006a0e0c4c789930bf62e9419d835106a60f0c2df83b50972168c2ea83f907e62d2c24f86a70eda2ad404f843f16120df46928c848bf70d8c05544db8d820572055ca07071600d41c18b3d194e02ac19d83c301ae008c6418b4907160e0c4c789931a1e2d3c26d85fb1696))) (q (ReplayFast.packedGroup 6 0x3a341d441038206035c11f8c509e0b040c62c86bf0d663c12631c13718c617c2788c50f072a1b42787c2f10ca53c361ec8dc09e17107c6634e6d8c3639b21fbc46907ee19f2784c4e906ad3c1e0818f058516039a781c16b09853c060828d549dff0f7c66a41cb8396084a64cc6f90d2a035c64c4efd80a23bee1f283569df3191c2fb498f84ca263a0c3c2350472061a77bc38d071e2c6277ac4a91655062e321818a9de714043e34ef18df6358a777c4dd1da502d6182813b02be02d40b04eed837206c41374eeb89ba22da62cc13718b13ba6179820a9da7145c7694cab826a32aa773c01b030131660818c589dcb052c761c2090ea130a61ce8ec298170e840a28c2901f518de07f8c0a8113108c082844a8103005c1c381230c6e02240404ed59daa12d4307861b18060a6a6b9c3871ae53b8e5d785f09dc308240a58ba89dbf0c3c252815e9dbb108c7348c250de93b6e2578387085e049c2354ca1994239a276cc0ad01f53b5e09b842909010dbe214836f0be13b561c3812307a712d41e947078e0e0df26e5c73f1b9636d2769c1fb0aa13b46092846c986f0e1c61b4ecf87a6186c64e43d388de11b41e98c9c9d9b12ac185815e9d9701140178c1c9a9305fc6a44d1180263442764c235047206225dfc04d177d31f60a28c7d17513b1e1b9837b0a893b1610080989d87173c2e8805106ad38a61c285411c52151a760c1dd03c22b9275fc423083e277a75ec391071a286275dc62b0a813ae6243848b08293ade2e783569a3f0e1468f4eb5944e37445094eb3822e33aa758c3850a7e0dec2344dc786e2371a757c3910749313e2bd83a1040a14746274ead93b617c450f4eab88521a2a10cc0150272089410c80969d53287c5118d5d883e145c6ae4ea781ae34bc00380ba9d4b06d47484ea38376320e1d080450142320a073c429026e039a750c235046e0b7274fc23b046e03e25cbc4a3172d3a76236843502513a6e09a86390905343621f8d0c9c6b128c71a4e9986e60dec2a34e978dee38da6e2c4a3071e37122dec5bd17d13a566e2807c9d270f842d14e9184860052747c4ad1c9d3a1e72a83569cef03241e04e558ba2033413740eb85ae03ac16f4107874a1bc437a40e3820e038a65cc3971971303e6078e689c1b043472a4de3872e38322a4c04b0a9136ae1b08daa998b0414662444d874211326dbc1ef1bc5172613a8db681070e2404142e785ce1722042c3870109350e21b8d42979b0e8c5e64c9182123242739c3a102960bec04d4e15870e39ca124c2cf0491382601a8e149b930e0c7044dc786f215126b3c3851ced017e344869100bd30de21a8cc0985718ac4cf4bfb883e12025d1c6df09052d9624e8dc696c72fec2b44b5f89722e8a5acc38317a52d46254844a968f035c05d4b1386ca30aa55dc4331af129d61c6835d1c4d283e2178d66933f10d40928470933b107c08d43ad875a2d42399c0dd00f10eb64cf8a750e662c4c55d8359075a283c1ad8b47073a2ad465a803116be2d645b28e8703de2d8a399cabb06b20eb4507899d01420d6c5a380310e652d961d68a0f093632d45ac4abb95762d644cf8a75075a283c60b869d0dee358c6c78b5f071a30da55dc3ad196a283a4cfc99f075a0da4507499f96a237245b28abb075a283c016899f133a38ac1d08b5f1bd3358c6f485f09b930eb4507809d01562d941d68a0f005a0d6c5a38d71025a32c262fc6f71cd130de55a8b4696cb0eb45078b65186e00b404e8045133a267c62f83691b912d961d68a0f005a02743538b5f06e20e741d1808101562d1c5b28123065a2d6420f8e37190a1bda746ccc70ded36b61c78dac9a6f107c227468f8d1e1d0c30445f181fe17c260dc09f1b7d1abe089869998361a6435786c0875b02ac1b08d37075a3a3404f8b129d1b3a3406b80ab07521be434a8c989d1b02ac1c7838d16be333c5a34e8b801234ba6a2c0ff1a893a2601f8d2e9d0b0d843db4d37838e0eb222ac3cf08aa3172681c49f1cc5333e0288e18875b0eb45b181e514e93256196841f07261a2a573c56d0ad60bf429284870ca10eb66678d03075a2d1c01f838100ae008c02f8d3703562b9c19b8c94999f0eb45a3803f1a0602ac34a86f9071a0e046678b650a3a363c5ac8db116be358e25183ae9a070eb41af8b46875b0e7405583611d0a29d401a83ad16b202ac6b18381133e26741b1833b078633bc744837d1a0610745af8e0788960e3c3878e069d1303f47428a750702021e01a80869d0b02ac1d68b591ac60d8c74380111b861a7437b8e849d0f0e044cf899d06760f0c677837d083a046a6b1c381133e267424d8b5f06c638640088d6306753a160558e1916be0e3c1b083a6875b0f441c08dff075a0e044cf899d099e13246928c9d073a0df21d6cb51079e33f457381a708620e041b0839d1a520df45b283911d0a14d423484991cb60eb2742ce0903ba29d267ec38119f9366e0188365067535c61bf8d7085370e1c6cd40f181e20a6a741c03507a23852740c41f1ab939fe1af8c8e8ae301140508dbe8ad715c41bc856a991b0f9c2474a398bc218222d4cc8d1471092613a85bd049109ce2d4827286931d2c1a445e385f6194a2e4c5e30b9139f62bb8db29cf709dc2e0817b049909ee13d8be89cf315ec31085449cef18ac2a24dc985f2372273ac5b30bb9) (q (ReplayFast.packedGroup 6 0x3abc2fc8d7a918f12d430f83851d62364429f4629870a18a2213c427118e024c68789ea91c3131471248c786b6024c6d58e5113811e061e884b50af6187c6a38eb10ba710c455d4585807e39fa10bc09b042e0252289c1370be210a47b34427837624cc213809303ba272c25484dd06b63abc37b86fd0dea1cac3708d2707b20e541968517190a35742a7841d0846273431c89bf0742051424b4427926629141c083950686152c04981dd07a213741ad84270c56267c50789bf139a03fc25187810a261bd454b4427812600ac4e2823f084d144e463837b1a8d109e08883d106b60e042a58b790dee1bf437a80650d661cac38086e1191e349c00383d90182109c4e683a1085e12bc5078d191a8e184c2b0442786b61b8469383b109ba23944708443072a0cb425185f1084e26fc21a8d4713a60c2c31d866b0a9e174c289858507912de67578d63095a27346c389d295bf12a471c4a4581263614512c1df139d259e5078d430c2d24ce04981dd13911ed61c0809311f623f41e18cef1d66287c1d08d191a4210742bd844b095628922cac1f10155164e3958de28ae3108c0828c8a837700940d38e42820f17f479d40db8c0a114a050c63b0fed024e04983691769024e04980a10ae2041c49f81dd12cd028608380310142011404985950b2609ac13680db03761ed44998f4902da02cc00e47b59852248c28b835b065a358c37b8cb51b9a24ba083c0930b26161c08341bb812630a40dd81dd12b106ee06d80a10126173c26e835b06d21ed206dc0930b26161c06d8927020f17ec1c184d718ad036e04981dd12b9024e0228f2d012602842b880db020e2c240e38a7e820f041c06d8093008a028458481bb1eea2de20ddc0a1161200c402280a10ae2305c34d869d175e1bdc2f88d6315820d64641410781b6024c050857116122db206dcf7b0126036c0188045014215c40838369152a3a8c03b40db9ef600c40498045014215c47be810706d232d4522807700ea2a4405481bb01b6331456f83c306e20cea7bec031008a02841b48c8380ee01d40dd81b319053dee049857103ba2bec1c68c1706b61a7437b8d8f1ef332d45814f7584ae09547b8409381263da60228f2d8062307273dcdc500f91e065d786e11efa35523a0cf2d1c69024e08380928a4f12ec293858909ad041e05081c681273dd40508781012629345848a4b06b613747c180a11612292c26e835b1ef20e440fc8517020d024e3c08f75008a02847b48f7b012e36d4049837114fa00c41b480770e820cf47b6814305ea0bbc73d8f7e9ed31e047ba83431ed213741ad8f7b1f070284022809707420de41bb8371012615c47c1803106d201dc3a0833d0676064c17a82fd099233b445b85370bed3e0e549803106d2128c03b80750676064c20488aa9eff0b5c16a862b0255041e08385509ed301140508a8700620e047bd809701260ddc1bc8369067a0cec3a084c919da0bd417e8f690c2a17da3c0c0a103ba1e047bf83911612305c34e86f71cd232d45754f81895a0eaa7bfcb0915d11e0626e8f7b0f013df60038c8e8f030284022809706e2024c58480310ae20da465a833d0e82043c275814302561e027bdc0a1008a07f41008f7180620da47b848c78af6187c25a853f09d6231a7bac0450142143c58481df1eea0e440f28a4b065a0d6c26e8f791d5e1bdc37e86f50e561b842a8854f1a4e07e404b8f11074211e45284f7989523dde65a8a4e9eeb07945264f739b8a305a6eccdd91afa323a7b8c0dd00e93c561ad8f1486df0cb41b74f6f8c7212325dfc3a1177d243e487890d04dd3db60ed8a689ed712a453c4f6983b602aa7b3c6b30e2e120a7b2cc950dea358a7b1c391071e2a5254bc3a51ac612b454b4f6185be03ac0954bff8b1a2ffa7afc5d108293d7622e85469eb712d430f86829eb31bbc5fd4f318e56153a071c0a901c5384e0878e128c5318ac79846178c2e18a25cbc4a9172d3d5e2558b809eab206c418865b10652f962c88be495c707945714f53822e04044ee4857917622dc27d885695c7078457143cb87960f027a8c1b5035e09ba0ccc2c301f506560ca819904dd362e0f08d8a9e9f078405543e387c60f027a6c14104dd3d1e1bd847095c707745714e298c560e142a34cbf8c5638a2641c0dd193e32fa5bcc57116f226b464141ff83fe3d1a7a5c235047206027a4c3a1028a02527a3c20304dd3c9611a8f249e8b188c0944f439a9e067e02881af09d2067a7a0c0c501bd1706220837c849717041254f3f80960d5279ec3c1002e0d4279dc50f0a5d3ce62fe852e9cdf17342b54687883e1122342c5cb0b9a1a12322c39b0d0e1a0c2ed864500a60d4473783529e6f014c2ea4f35840619142b54e77819a39da799cd8308d1322e2fe8c8a9e6310d4092846e934b30a44d24f2f847a0602796c101195d34de24f8d369da3188c7684c7d887631f2795c1ab1c853c9e64f87508e9304043a48f269dc73b8c34d4f29861e058a374c16b0039145625986e8884f1454213868a9e4f04046aa428984860a2278ec3911e3939461c88e509e4b09d41374f23871e2e7a790c38f1ca13c7e028839d06a6372e6da819b1b953aae1cb8eaa9e3b143c2a84f1b826a1cfa78cc3d9026a2fea371ccc70dc53c5e2e885cd09213c5626e8506821b1814086844e9e27107c7468dac98a3) (ReplayFast.packedGroup 6 0x25a411c8261046e08d411d85610f321e8c3d08ded02b200cc3b2801d008a037a2b0c08b04ba094c0ab832112d2044426d81230516251226dc237046a1ddc3ba82a30ef1055e045825304c2055c093838709ee38044a288f101be03fc69d415792f212a40a98239047600d4022801c82a7022c129826111e2037c06b876c8117094c11c8261046e08ec0a989790952055c04e88f101be035c3f78035003a022c0e487e882af3da4052415382a6055c4be84a30d9e049c27b894501fe136a27bc4351d3d136e4be825d04c225140a681370ff1055e0a986cf085e049c624415392d2136c251897d09ee055c0a98159054a25a411b82350566211c3f5880d18aa094c130809d01bd13de26d84a912f20974129832109ee08dc1298261196a23c406f80d70fd913de26d84a912f212b44c3896909ee15840f189808d9f32d4052456184ba094c19082350c3e0ac443f44f7855225a226dc96904ba094c1908237046a136c43c82a9111d136e11b8235054a0acc4394173820205ca240c105194110960048c2483e7136c03140d580a20e7461481af036a03520b9cbaf1d56002c6aa40db8232036a06acd4f042d034e494873e8143143c21380930d9e0e4406980a1138e305c56f86a30d3a284c39286f71c6a36bc50a835903e5028606986cf084e028423a83110722035453c8f6b022639a437b870b02e628ec0958edd08461d5464584b3150105ce08980d7072239a437f86c302ba058c17186f90d2a247449080e106c234bc031803d007606b409e40d587420c4406b891f12460e44287854b06fe10bc1e88a0f1b7217e42f480d5150215847c08df30dee1be4525874d0d2a07cc297835902e6018a06ac37f07a2283c2fc842f095e11ac1d083910a1e188c0948361028a0ea424986f70dfa1be431c874d0e561a542a7852f09ee018a050c0d3084e1b3c1888a7b1c6a1bdc37c86950a1e028453c83611a5e00246e640a194f638d437b86b30be228ec3a680d70a1e14a42a5837f07a210d406a80fd1a8611ac23884b5081e2fdc540857d014103562218e350dee1bfc36186f90d2a019437a84a30046035c48e892102c6057406a82e306c234bc0318ea70d82002401e81ad0b5e309412884250e050ba66078d9683e70dfc1e888e1141d034e0288e1905d21b3c21383630126034c4e684a303e6272c20f8e3100a20e741a984d918460f641c886fd0dea1cac3778f1d195612020f9c093073a0d8c61183e900a20d4c294854b06fe0f446518df9138212e467a8bcf09ae098c3a885b9029a267c0f989c481a70d8c1c88093182e009c56f869d0dee38d40698eb49253087c3a840d3873a0d8c61183e900a20d4c294854b06fe0f446518d771bf2034c67a8bcf0972135c13187510b6616e40a6841b086a12642388e3101fa32ba174c0511c321b3c18880d700a20e74049820d06c60d4c26c8d77169638c467c86fd0dea1be437f81130e561a543618a8d125a24a41b08d2f00c600240d682e9184935de028839d06c60d4c26c8c2307d214a42a5837f07a2328c6fc8cf5179e12e426b825704c61d442d985b901be053420d8435093211c407e8cf89a870dfc23888e191c237e267cce310dfa1bfc361872b02ba32ac78e4b4b89521f6e2518a8c8e071c0c1e446cf81261b3c0f289c88de300dc6b846cf884e1b3c0f28a768d9f035c0288b4b0d9e38645418113150a2494028839d1852152c1b18c2306a60fa426c86f115161f6c09a81370e7e1d4410b8a3d03fa087c5e788e50bb613fa3edc39d18460f6424f83970fb51b3e5a580511c3201441ce8c2901ae152c1b18c2306a639341f483e10b2e07d467c873f0ea2085c10f821b179e13fc20183fd0d9e1fd267ccc170d42311c34f86ab021e008c06b813502ba33e401b801d014e02cc05d8143047a34867a8818099f32bd424f8af69697035c294854b01262d2c028839d1ae20f441b180371bf2308c1a98a4d16be0fa425c8cf5034e135c12b85b301be106c3f184b50af92d2e06b85290a96024c0878c170d42311c5a54cbd897a13b25a5c051073a35c41e88363006e37e46118353179e12e426b83e919ea1d442d98257026a037c5a5815c8fb705745fd86ef0d791bc620f83970a1e18ec645854f0de21c22367c7f102a61f6a23dcb87093e2e32188c3611ca10ba625180d70722143c78e854f05d211ec31d86cf02ba058436c81110621323e1f083ca91cb327c137820101350cae5eb8cf88327064c275832b03091b9e79886e68f6b0f0c70444279ad2024c47284271a1e27221e5c0b10795109e47284271a1e024c3da8a1d1a0e323a3dac093021e1ed4647c1e51441320e24983f3092d2ed60a2809a8f6b024c26e8395065a152c6898cfd0a2e1ed420283f50e221c24395868b1d52153c20e83a11edd2de601b8cbc8ac30de425783df0ac12a5e21d81451aed239621380931b0a36ac1ad88e5139e0d6c01b88e311ce2a5c7578d63093212b425489cd13a6272c1d0842f06fe0f446248db91bfa283c31185e702520ecc55dc0b11a852a5e28784dd072a0cb437b86fd0dea1acc39586e10a9e349c31c83d91e22107423c89cd0742123424b84af026a05144e58cd3137d239647188e709a633f41c083c307a233bc4e58547022612a44724a4586fe330c01b8dfd098a13342978c9d1b4924ce2fc845291cb)))) (q (q (ReplayFast.packedGroup 6 0x15ae01181ab0e41158601c870d0d2a011402888ed1cce255a270c42b008a1384215856100a226222b0c4e105ca23d2270c1d500b910b601a80e6885700d460e42e586ba34c2139c6f51c61039e11c823509a6062206cc0351ae1017602e809301b2039c139805105ca386448142e584e6014470c8361047208ec1398051003a00dc4988963021e356a139c27306c20b94139c239047609cc215891f182e035c684869f00721a5400e8063006e069c4ab442b9a6209ce049890311c609cc47b810f071a08bc24c84ad0952242c47f870506fe0f442178c49028a3d145074237870a34a2079c579063a190c259868281cf35a402e40d980ba0974130847501b20534073809f179a1cfc079813712a6109c4a540f38e7e09cc049825304c2037c06b875e81cf03cc12e826108ea0534251838f012608e411d84e1046e238c0738273085a014400f801c81cf0404214813709460e3c049820507461d4447b832d0ac210ac2b7863909061c5c35986d1039e039a215c51d085515862bb842b83ca241a11bc429026e128c1c784750b3a097427b892b0856158448f832d084e24f410283a3046e19442b58577075e3a3449b456b865a15bc2b5851d09b224dc3718a74846f08dc25a884d039221122b0c4750b3a097439f80d30ea2081410d8655127a028449b85611eb625022b0c63b109d13de0808dc518991386049890d11d2043c26dc361045d10b63a088e284e7024c484842711ed03ce20f825d04c211d40a6809301e623a409b85f1183e1adc47186fb013e358c39f84da81e735a4049826104a6037c22184a3046e08d409580f30d7e1bdc6b18e63026e243408784e101ae25240b187d305461f52079c25f04ba094c130869d0d66305c2f8890e81b3128c02e827301b203cc6d686f70df21bfc34e870b00ca1a543618c1709ee1584089802301ae34bc7318ea71a6e058c01f8135056a17e448f842d1235158634e8c1709ee00d460e80391a5d13de0498d6911c513ce10283a30a3a15dc2b640f39ad203ca172c09309b503ce04982e501260d6413984a3071e08dc11d811709c204cc079813509e6305c3508c471cc6136a279c23904761e1402883d9003a2fec00f8cad0e2d138608b809306b2128c1c78361182e1a6c35086ef0e1e34dc2fc84db0f0a3c6421644db86b623da216c237046a1cfc3a8821b05ad09ce0498237047610d427b80fb01fa048c09a8273085603f40138e7a8857024c172c36111c509ce251838f045e238c06b815d188e3bc2117c0271821036602e809301b23c84495809f045e23fc251847504a6098411a80d701be1db43b184b70cae101420683fb0ed21dc43b585af076209cc3818738845f23fc129826101be035c3b341759a6a0e9a06cc09306c223fa02ec05d1ed223c2045c2390476332a02ec0d912fa08e411d805d06ba25bc04580351ce1022e045849901b225f402e835d12de035c02b8919014a056660b810f0d42311c78d815c80bb0174790891880bb035c0118239047600d400e803900ba1a4c34a86b30df217c46d68945010225e20abc12309ed036606c89791ed223c4667896f02a70e341ae803f022b39146c740e38876302a06cc4af011501ae40f82ad102901a6034806b1839022e12e8253046a022c0ab8919022a0c840a984a912f2043c60b80270d3e1aac06c8775024a25140548b47196a23c206cc1571232097412981150642022c0a98329095225e431184a312fa10bc60b869b175e043c32b82a111be168412f822f046e03643bb87a7024a16b44a280e318ce04d4215842d0e0a3014347898512de13cc27087a481b3022c0ab811502a612a44bc825d04a60ca419086230cae0a8406c87370e8609cc0ac87cd0cf21f2206cc1571232097412981150642022c0a98329095225e431184a312fa10bc60b869f0d56195c150874b05ce03643a381590f9e19cc3e441598b5a28e206cc6570d9a1cec139862302b20a84750812501b225120acc7cf0ce21f3206cc0a9004e043c2d681e503ba26041188d4701b233820a9c25d04a60ca432b832105420c0448c8237046a1e8c3cf81530f7e17842d6815901fa182429486070e8e1d0c39d86d50e9605d460b812b0d420384623823305ca057a0bac159046a1e7c11b87a30cae04944a280a9004e1d2417387c10ce209cc3de41598efa045c080897909ee25120a9c62305a225e408b877c822b055c48c808b022a25a40ac84db12f212a42b087bf02a605d44c386210c1307944c041758b3a163c32b862d0a6e1eea0a9c4db12f212a404582350f3e08e43dc817512aa062401781528ac308d43cf82370f460b8448c8979022e1df42c782530ac2182439345618bc21b6436a823301c204aa26dc08b022a05644b48237046a110c26d87a30f3e15842f085ad0cde1b74393466f8b1e094c304c6570cca1b4c3de45618f7e188c31585830f75136e4b48237046a12b44c3862305ad05664b48237046a1e843cd87a9095a12a4251898712f2188c3d785e10b5a18243a387430e761d2c13982e70f5a1ec433787aa822b055c48c808b046e08d408a84db02b21e84154879a82b3055c150808b046e056425484a312f225f42178c0b0251056611b82350f460a8c3cf415782ae25a412e82530642022c11b823502b225e425487a30f3e0a8c3d441598116097412981570642) (q (ReplayFast.packedGroup 6 0x21e23d6c79b14ce305c34e86f706b21eb4501888106ca0e9c1c68b1e8f5b0d643cd8a671a820d8c58f46838f5a280c594879b14ce035c43a84a90d061dac426cf1b163d1eb63cd8a6710e62ca23cdc79b0b022ca443a8877140601241b48ba5109a2cec4388b1e8f372ca443a8cb1006a1e6c4c9812715660e0c01a8cb507a2280c1a087e9166e1b643048a0f0a4a32923cdcb2910ea2cc43cd836106b6280c3ec8b1e8f3712a443a8cb101fa1e6c501802301ae1eb43da86988f3712a402483690f661024022879a910312a443cccb5166121de01a8b3b165221dc2548b311ae2343c58f487781ae2cec594858106c2343c58f83630dba382243ac875166232d443b887516623a0c052487790ea2cc4594835906d2280c05280351ae234c458f4875965221d460487ad8952008c06b8363163e00fc3d64875965212a408988751406029401180d71c120f0c1b0869890eb0274533887395be0e341c78b1f156a2cda438c4eb06b63baa424cc5b0db1158e1af8d408923127c08d42bf84122ea215ec48f092210e42b142338bc2181c6ed8232846b08d413b826e855f0abc15482bd05762062157c2af101a0afc43a42af85620abc409447d910221dc23e8848909f0af415888708eef2f7c5ee42b3854a0ae415988748eeb1ddc46c8775114d213602583650062336403b83f916be3cfa02fc32d007e0d7402f4847806221161b2804b00f11fa609b87e88eef18e43bb47718cbe1dc2043c389010d20561968c848dc7132c37147f987121c121e5c43107951fae21e8c8e8fb33da458447af8af6385a040c01101011cd602e89b488bf0e0439a445588be11522aac3970aa91b0601186c0830f061c716475387023602375c5170dd6161208ac1150155136e2f6837c88970e5c7694115822a29c42258a0d01261eba08ac115089628341b28031073a266c4cc8e2a889704544cd899906c60e746e887850cde1abc1c784a308962d5420f84db07062e9470484b907860fe41f98ced0226035c67587d90ea61c24096868b087e353226dc11506c63744357844b16aa0e3c1748a70889704541b18dd10d5e128c1c78e8314e2380c26d411596860d6c08a8cb516aa1fe4538804907860e341d486f70e16044c2548ceb08961abc21186a7157104565a18a0d007e0d741c681150ff229c41c18b43133626645aa87eb07a2126425184ad0d5e0eb45078d0f16c22cfc1ef8e6c8ff32d0c08787f9071a32d45aa84a906b608ba33cc43b028a19e23fcc73114191fbe04f8bd28fdb04d407a47eb81561f3e01f87ce8fd317c425180ff01ae352a3eac6ef1c8d1ef61cf8bca8f5f07940eb8b0e8d5f1abc0498b0d0f7a1eba3e9c09d005a020a3dec6af0f6302740e346af8156282c3de86af168200fc1c687b1022a2d4a3d8c6af16821f4c53787b116b6282c4cb89951a0e0f445708dc90376133c2648b5d193a346a357c7bd0fa61abc53747d3941602ac1b08c170d3a1bdc3e98ae10faa1ec45ad8a0b015606ac6d78b0d1a662d723eac7d315c21a7c34a87b116b6282c5db87cd16811b8e0b584e30dc51f4e34f86951416069c72c8a0a8f9f008c06b87ac8d5f00d450580ab06c635c47048b530046035c1e184a90d5d1ef63de8a0a8f63282c055836101561ec40f28a6f013e2c3401a85290f9e0ea460a8c391ae22d4a3e7ca0b0f620794537809f19322c323dcc07b01491ec63d8838314de0e040f28b5a8f63282c05587b1161a1ee40e38a6f0f7e2d746d58b4103ba2b843e6c3631a251efe6df80511a291ee63dc8b5a8f7b0d8405547b983be2b845e981e514dd1ec60e387af83ae29ba3d6c38d06ba364a3d3c56916c621aa3d2c3f30f091e8618783ac8f3f0f0c19c479b806234022b1c5630f330bec327477d9b6e37823bbc8d90eee1dd632f87748eef196445247758cca23723b8c6590cba227a3b6c6a51b291dae0878bef182d021e09180868ed3126c20f844b0e1e1bec71b4767815233123b2c4c51b911d8e35985f08ec335e45d2475f87a2231c26784c9193a351a25dc4bb09ad1d5625c8cec8e9704cc6dd44b19e920514071804f1dd202621fbc4b1085e335432183df1cda0fda39dce19002235c239cc14509251cde008833a8e4310dc21c837b073e190c2ba8de70a8615a430c8ba08e2f31bc36c47058c42379a381c1211a5512fe0cb84bf09dd031e6f780c7101a0a9440740c785660aa440a40c5818a031c04a46e38a3e130a239c40b08e51b763f9840911591b661bf8db08dab025c17c80948d9b134c01b81848d1f0e1430f8de68d070d741c68d988cf30e7c62143bd89563ca2065c3bd019602ca337c051073a0d4a11cc25f04a6071411c823500660602316c239047639c20dec3851b6101ce0df807283470d845e240e783ae07744aa40678936267202ec25f04a6098402e820d00ce039c3168f69014a241c3378c1d006e25940de80df034519be073862d1ed2241c33780511ad626a2337c06701ce24dc316c1d900b9182621785af873e147468c456187462ea461e809881cf019c02e80e703a601a448940e783ae0172034c03701cd019e02e820d04be094c11c823508560e0c01a806917a6060403381c48347068c270c0d70ec101a602e81d309c235b409080fd038e00d46fa842b00ba257c4a184a90846158422583c31c1201a41b188ed12ae) (ReplayFast.packedGroup 6 0x187248fc05306ad16d62da85ac923734e404d49198b9e066c137490f8ad2066c2b7490d8702134c2a1483787020cea3bbc4bf003918f63bb88370c7a294a3efc49b083e0e3c10283a30fbe120c09a809b007209046be8dac8fbf1c643ef490b8a3a0e141d188d5193a21d2469c8c91196199444d46e786ce138c72445858c760e5c26e86e70b091c1e1e78c9d0e0d0d3e2e885cf069d174e2e98e989143234446986651141242664e83cf18b636e2483c5350a7a0df227ec62b09f9240e5a785ae91ff0db429748f7824e32fa420c3611ab120ce0908d6c905f1c2c3688da3089d1f9e04f80828fcb10ec07a47e18936107c70347df8df636b23eec49b1c711f461ad8dd88d131a240e6c1cd19211e463c888410cc220ba3c8c65f0cd220ca3b2c6d50299015602a84e906a51c5643a8433086235e465d43a598ea0e9222dc3a308c2116c2338c688de714742bb8d6688ab0f5c22a44bd897a13ba327c4a7075d18de30a85a28b5b0a0436945a78b4e0ec438a42318b5a0ad411845b785a62fb213dc5b704f5033e0678de48b4321e45fb85448b1f0d846d744d79a5a0e1c2698cfd1b22119c2a3439587861d92130c517072a1bca12fcbf50f05094e3c580930f16094c130805d04be23ec102805d0a9a26bc4d08d970ea2333c35081351362311c681425f8686097a130c78b00ba165c4dc842711ed094e129878a84bf017431b88fa84a701741e8837f0a9a01ec12e85a10b1e097c129826111f618dc3168363006e037c33783390386256c06b810f0b2e135c0d388750a3a1f4421a8d67025118de2a6805d0ac626822a6c05d1ad22492214c6b3085218da12ec54d03ae09743c5454d8a9a1cd412e81d90f1515362a6805d04ba24944ad859d97aa027411c454d84ba01740e9897484bb16742c7825f04ba094c130879111fe15dc2bd805d0b2e26e432786d3137a256c0ee89250bf623ec0e180df034e035c3f087e70fca153432f87dd043a1f7a47fc7910e6a01740ef895a8f2301a402e8735006e1e440f2892491ef268447ac3630cdd1bae19683950dd523c60108f2a91db127c5fd479196b208947a5478d80ba26823c5c05d12e913d63c8878d09ea1e2a438c05d11f520e626788708f732a4c0ec8a608a6320b43dc8838897714c425d41b384c606cc19444fd89fa359a474c2ed04360ca2471c2ed043a0ca2402c80511bf075c0ee8ad491af2bec0ee8a88911f299c2fe8a62905700bc415488186e60dc417782f1092d1dde0ec877690cb2c940e98af890c7015c06f483783ae1dda415c1b10f6911b61e8846c882700741dcc0cb01660ee4209428f851e12da403c9c3034e291a402ca5f03a6293a401c38106810ac640b82b11061140e28188048e271c4c4018503100d200e41b85051005209621a84688e271c4c4124801905e20ac280880090af0e2429f483b82d6168a249c37106e6124a414c2ef02991ffe02a839b1e111ee6331883a8f6b05a40c244fd86ea3d1a27cc4fd10ae13e428288628ef717341788f2489fb215c46b84fd10c91db632c885e8e271ffc280882886bb12cc33e419185d60a620c6c1910319056604e87d880ef056403b8b0b06fe32d419b8077161632d44fa8159160e3a0c52c8d6b0155056603b8b0b06ba02ac1e88cb50e760d8c70489f50d5e296425180d702b101de03b80aa8d4f14941be46998eda1c4a03bc35d00ee32c407e84a90d4e27d401180d706c21a6444087b48d4f0d7403b8cb1088604b407e87d90d4e2c1c3578ef706b6363c37b870b19d61cc61e1804880ef12a4221835d12d625a452c81170266305c34e86f710ee2c4439889f50fb200c403b8b0706b20e34117473186ba1cc41b08b0706c61dea1aec7b9161602ac254888f160e0e341ae835b074d0d761ae87b9161602744708a58911f0d741b2888f06ba02ac1c7809d14b21ee458588df11c3390437b48df81561ee47348b0a86bb0d7405248d98abe1d421aec88113ea1ee4585896b12d20e0c7048ba50b7e02ac46c8b0706ba237c08a84d3159e36ac7258b110d2a1be46d686af079a0e7c43848df91be343c58848df8e5e00fc5d28e09070625ac4b486f90d2a237c357839f11c20df421b84390766068c56748e192d625a469f48df871a1bdc19687b91e162c2a46cc0ab110238241e189f506c2223c3dc8b0b118f36b437b870b022633aa440c38306c60cda3dcc7b914b200d444087b914b23a0c1a187b914b20e1c19b87b9013a29623dcccb50f71223e6e886ae910335c458346ad9b2e045c6354283805a1ab203bc3a3008a1ca403a80770daa0314141418d831a007243cc5ed0c9921de1c88e6890eb0e8c5e148738c3e11b22e0c58917b5167e2cf8599088113060b6859f0b3213042e04871969e3542426c6e11e191fb62548c328f5b0e046cd4273984a09ca02fc1a702ce017a3cdce8d0e5d1a0e34187ad16511a0e4388b290f36299c50180d7021e21d460b86a10d3a311c37b87ed166e1a0c254887316611a0e43a879b14ce043c06b8c170d42311c34e86f70fda2cdc34183610ef61ecc25781328fdb358c251835d109a0572341c79b14ce043c3418b3106fe2ca460b869b0d422ebc62387ad10ee2cdc25185f1156610d40928cb507a2280c19d80d700261fb40ae487796521e6c5338683166221c450188738e7635ac58f48718d06))) (q (q (ReplayFast.packedGroup 6 0x40a042c09f0109040e6b4810310761c541c38395024e304c70a8334872b20ec03b81e302050cd60ef89e4820735a438a8cb51076040c38a8387071a32ec4ff803f1cce0e543f48d0f0d220f0c5998b390dc21a9c6e083d91611040e38a8cb5107600d438a8df500ee0c8402e8cbb099e093c4758335007e399c687869302062b6a19ac34309d6132426788f313ca280464e823f09ba22244418581066a351a475c609018a23cc3f4897e8e7b392c39e8692907707642b587151076083419084d79c2a119e0ea811488c30f7c58443219c2a00d41c38d2d19fa134c26b846108ce33742e585cd0642150428e86810b0120ee38a8cb5006a37d40ea81d313cd1e6e28e8f5d10e91c563d8805f0e2a35a4398c2e513f51c560ec805f0e2a2b244ee803f1a1e399c56586950df2382c56687f903aa2ada38ac05f0e2a01743cd87311ada00d467e84d307860f341ea8395120233bc4b7861505a620ea3cdc12d1a5a1cc62b58a288e2b017402f81d313da2c044b087e9072a343c57f83c30e2a2c0a02fcd6900be23ac3cd8a9d071a0cb42118d8f02a61cc437b8cc713fd1e6e475805f0f362a760a98aa513ad23ae02f88eb153a15ac5a58aa5870602745e94a9d8e5e1bdc359838d065a35d40e78c9091d71cbc37b870b0ad6017c1c4805d0f3612a467e8a39050623ac677479b80be1cbc37b838d065a108c3858d750a1a2cfa02fcaa500be2a743cd81df155d1e6e552805f006a054c59b89d680bf2a941c6832d08462d0402f879b15b1017e02f838d0e61017e01580a908460e34196805f0f3627fa5a0c38d154a2d04398c4a91b1e1bdc385873096832d040a989e496830e243c5838d065a12a46c786f70df21c2c3598d750d2a02242f8850d1c960f0c4fe88f316812a965a18b49168e074c0ec8aa4968f1cbc37b870b168d2d262b58b49169707644f04b498ad60e34196842303a631444f84b4387120a0c5a14b4789521cc63988088968715ac5a181d313a92d0e02e83890ad61cbc37b86b30e160e341968d750a1a074c47784a9011217c41e189ef168337241d08b4f06f91cf6015873c967f34b467e84d301fa0f0c679896e96771474353839f0a8e0df41698627086e20ee41d8188966f02740414b318952036a594c43906f92c7e1d08bb4872b00fc01180d7072a399a588c579175929d617e838a91ff1c0c03b46a98e523dc21cac6a91a89036e47f839501b523fe30288ff14e92c3e30489ce961b0b944e14b0b8a3a33fa584c387085e12bc76d8a0f19aa3292039c09d00e5040e0328102960f128c78247a18f421a0c185807695c30e1c3ebc42f0fad2b3e32d87ca88d336442344ab9860219fa559c32d1e1528361028a0c94eb181461a46d1884e28c228dc51b0da11efe1c4809f0f7d1e8618387a0805b00b404e8045177636f2538c39f11aa2f041be4a6f8aee18546d94a678bd2110252cc56f011a124a40cc3a1103125ae1b48d1284ef151c2f48276833310ec0cc87e48f3b367438f460f847e0da402489570f390f4e1e9896b0c1e360c2354a3989a624ca38ac9031b9103161c1871480e738fc1d18b49008a00b4682872917aa18240a68259018a01ca14ec5f505391c1e1df8e3c88ab330c1bf83a3067a0cec266845b08aa1c1a506c5cf1cdd282e1c18d7f1b91280e1e58c5a88db188c23649f5974a10146e447df89b218e43ef49b99a9e246a3afc5750ebd24ce6e483c3071235b42a380fd12651c861c08cf11cfa08141d184f310ea240c2f486db1af209a412b8263087a26a22e1cd891b5916362c684408833106c4dc84188b5f34b467e84d309ae0e0c01b851d0b5e1a9c4b7872119da16dc0b5818884ef061400a816b0b86168a126c5c304ee093217dc2fb0ace214a4dec43f167926e62df8c86936b108c60f436b8dee1fb2061ce3906d6046a05fc0c3000602fa27fc10f09463a520ceccaf12c5065e0cb819d003913e627c8bcf09fd194643584db0ca119c61c686710e5d1f0e77987c2935f16cc1ea833e9353053448d499d834a27ca4cdc0dd125126661b28784932f0b5c09646719afa0902178c2f1050219c4192499580ba256a4c4cc7f0155261e0908c18930b326c33f498184b616f24bec5cb1ebd0c8612d826706410b8676081db14a908ce17082328efb04543be8dd31bd525e612c8e1092eb0dec6d0475380d21d4a130c32d04c1135e21684d68367095c0d9496f8712151a427c2b9109d1136419844c8dcf0e6c37346778b6219da02ac39b00a9117e6eb845e8c8b1a14322496b86e63b3a390c3730e411d4e01b875292d30da466f496580462d1a4b1c3911f01040e012810291c703fc631415782ae3b52191c1191d9909c612b8322846309c41184223844609f44718572842b09f410a495f992e2eda4abc5c3049d25561fd849690731a5464046a7874210e43534819870220e215ac259181901ae03582a3056a20624a9c37f07a237fa4a5c435046d2526324838a847708ec0588e3c928b24c40998782926304444984943921e1b6c2b44941821e313249ec01100260f841e0837706a1228e21b8e3c8cbb228c44d865d114d24de0d5878e8ce7240c1c0833c844709f411186729263043c0898a6c8e7310ec1d0873885db0bbc1768098842b0bb410a492d859a2fc233bc6770b59085610a8328925739d42a0492986d2) (ReplayFast.packedGroup 6 0xac051808905ca27020a9c4b30b05053e049863c811300ac05180010112294c04981d9148d022601580010146054c52a808914a2128c3e7814e82a7343c0a74089814600ac00080890c12293a0a7c02b0002028c4e08f770113054c1ad838d014600ac00089c11b1e1bdc2548447029e29441cf891712260cb41c080891a7a28d20a7c4470056028c000835b071a36b437a86e1068a053c4e08e27035613641ed414f8002028c015814f14ae0d6c6d68093148e0c3c22383a3008a0d140d086fd0e02126c28e89171226090426c84fb0cd618e42b9820904a1090600080a300560d6c6d686f50dc21bdc3598447071a090400383a3122e244c4b481131aaa28d21a2c001014600ac1ad8dad0df21a541a289c100462ef21a2c001014600ac0a78a5706b636b437f86c30dfa1b1c2238093008a291c187821303f22ea409a81131dbd053e1ad8dad0dea1b84223802b01460e340a780571c4e13641a281ab07b713cc403434580560e341ad8dad029e1bd43708e2709b2015c223857509e60704182c0a50f1d053e22385750a3a0004051802b1382053c051802b00022704022864b0746068448b8913060a1364128856c860b028c015800109360d6c6d686f50dde0d0c1c6841f0dee192c1d186e10d66245c4898241000e0c1409a848319a218e451a8943121e15bc64f808d0bb61f0a182c9c1074601140d089171226026c128c2071335053e223857506b636b437a86ef0dc21bf434686c70dee107c24d851d0056028c0008911122a0e3419680930746291c210823f0a32072c182830d060e29241a284d909be15a431c847f09060f740a7867b04a21f8426285a70a150d1612083450a0e1424021804107b616940c144478002028c1ad802b071a295426e8dab1b5e270437e872b01263b4c52340019b1a0002210c4210a3502261c0870b1aea022428683c31a322d3c6fd4001814600ac00088e70da201741a18447084e1c844e84447814600ac000871e818314741d1820509e615dc3ef856e80031ba4368835b071a0004018838106d220dc1e184a9074e1bdc3858875022629aa000c83b00621b4402e80a300560d0c1b48715106e13ac1e68001127e206454a40018da200c41b4883707861c5426286e906b613743e88daf116e000400386f70dfa14dc032868d11723c543f38171088e030241dc6e90da200c41ad8369106e0f0c46347e786d20d6c26e87d11e2a22ac01c81a1081224a2398cd7906711ba605186e90056272c36883850e6221d421a89bf0a522c3c4e6835b1bd11cc6051802b0dd22744213802b0dd2028c38fc1d313851ba604986e88e2b0e0462b46d1814600ac0ef89cf012600ac31e447981262742212c72f0dea1b8437e872b06b60e3426e850f0fa2349c2a78479084917ee65a8a5e889b32d44e740a38ac61c7c38a81dd0bf61b4422689ed10a20dfc0518d8a889b077438a8cb508991c5638a871f91c21cba38ac1dd0dd2075c4f246e9805632d440246d19ef227ca33dc5751c2d183e25a88728bf70d6c728455b80261c7a233c3c30a5e1314142444d812627b2224c10f1d290e5631c838a847f373474b418d8bf21c2c2244103996a2742076c6190a7d029e09b89b4814718ac73e402b86b600ac6b7810280bf06ac4ce402b8f6235a41ad871500be00ac1c18703014627ec0ea8a08814700ac02f835b0e2a028c02e83830e0603b469680fd19fa0f0c2698033007e343c0118d2f01ae1a4c34a80650df202fc05e8e0b047a029c09c80150dd206340e2825b19de33b44b7843f0c1a21d45ce40ed88ce2cb2051cd690e5e1bdc294838d065a0e0c051809d198e220c20e857f074636f42ad837c8147028c02fc7b11ad203b402e838300560e341ad805f0e0612a46c786f70e16044c0a98395047e04521cac4d319fa344c51c89f507860fd46778a9719d6241211fc15303aa27fa076cd690e5e1bdc385874d16620e0c015835b00be1c0c0ec807680570d6c0154083883e126c6398e36805735a43d88035020600ac04180a301da27ec514898703ce2822076c1030056020c0518e4b03761a5437c80ed130e08fc0ed8076847f382c1d781e709462d5c1d686790d5d03b67058b9917360ebc25186791729028e0ec8730810700ac041809305ca27b2041c02b15aa00ac1c1856b050627b2015c1031076020c015883301da028c2fd860f022903b61c68d8f0df21a5472580350fce040c1c186d1089a027c5e683a3145632c4076837d0a1a3d92015c7b1010620ec02e80350706040c1c683430952363c37b86f900ca1a547258901130e074c03b8119047e00ac4758a01072a137400380c10786372427584cf049e222444285810a6e19ec44582b910f523ae4798d3d10ea27f421e843f11d61f82480c9ff03ce20cc08a4083907600d44808093013e020c0a989f0920320ec1c18283071a363c37e872b1202054c4f28eef13e524061c681031b1e1bdc385805d006a0e0c0a989f111de34f443a811313de10f421f8ceb11d735e4638483b83be35a441d488386d21eda41dc7b105ca07644f243958fa22802081c715070e0e543f787151076040c1728cb513ad0e56172839502061c540ef8cb513a90e566b481031076251c557839500ba1c5468780c515610e560818395012627843df842713c50e5641d810313ae32d438a410385ca)) (q (ReplayFast.packedGroup 6 0x15dc1d182050a3a23541c084f312060ea411e86db04d2095c4d443478702147467385430a8e15d41a34277870210940008875083a14a40b382770156047c6e1869f0d421a5438783bf13f2392c56984d319fa0f0c22885f90c02377434143bf8702109443a841d0a52059c1a183bf09561a0c2ba844c84ef10941298343039e1094000897704a614a40b38dc30d3e1a5413b89f91c96094456942778702109443a841d0a52059c28e8343077e12ac34185750c4209dc29f43bf8062046c1e18369106d09de7b4804500620e0443a84c904ee117c1df444d80620da438a8837079a09de1c0851d074621d47b488d5128617bc5a786bb088109461c083a309a614742a385e919fa0f3401b8ced04a209da11ac97917f208d2212c52903ae059a210c13f028620ac64f8eed1d210f7622084c1077f0efc00e43c5847a21aa1dec5e90b1a18c21d4c6bb06f9056e1ec811d01ae0c1c1de815b02c62e4409a84770a2a2e221c6c0d700460e0c39a89b70e062b146a28cd30be20f0c09a8b891be2145435383df07650d6e18784ab11350af60388014834b0af44fc81a513d50d1e2f48630861b1304172c01d077e02ca15ec1ab034e2b4a11cc8750d4e228a0b3c0010686059c2a68d69150e073e27985cf0e41059e0e7823902ce00044324167807e000419682bd05ca00d456981a7004a2ef40b381db0d26003c05580a9130e2aa2172c00114b90af600082e51ada03f40e9802300022bd40ea8c8101ae02ac34b87f9188e0ef457e4239839e000418682bd04710c3631e83830506288215ec381057a0b960e98a4c857b0a0c0e989ea839f073c01f805700020cb415e838305ca2c945c1802303aa0d7c69780ab0d261a4438186b3158a02a434442e5870635b41d18037085a134c67e851d19ce243468c896f076e15d42f486310b6e1c0c00a8189088205a42d7825b03890af61d1803714ba249c543892509a633f41c0851d19ce34640ea8547076e02ac2f481870b4609464bc8bf902d6130c2728235846a062211ec2630db62d8a0e7c001006e073c11e82511392288447e85af0706134c67e851d19ce261c43a896f079a167c31b425192d61ec4543423d847207540554239964a27e43e98a5c839f249476582388397147448641a9896a11b20c1c4d31d75040e0ca891a817f0a4c2fb40b5847a02fa020c3cd067500ae3c8881a80030d6c709802b016a000417284788003000405a802b00820b94081400180820dfc05a800100560d0c65a83d1014a33f46f8857f09ba13ac3e24153870a30aa05ac00102a60d6c05a80410056024c0d481cb03060b940f189c483070104000835b00560b946618037074601744e688e71bd211540c189be83970dfc66183a300ba24ec54989cf07a237c42668c9d1b72316c01f838d0fd234bc5218691109a0f2a0d4c05d008210bc0a9809307460d6c000872f0dee1be43a686950352072c2578c2c83971b64291850d19860e8c48484af148906a6020802b1d122c3a0c1c37f086a04946dc852318b624246cf4153808200ac0a98cb51619054e05a81d9008200ac2b5844c816b01041c2805d000202d42bb8cf101831344265890a816b0d6c1c683a9005601043048385065a02d443a84351bd201040158a370ad632d44df40b58dee1acc37a838510ea107421a868b148203fc0e78c66808714742ba856880830b9401580410086272c1ad838d1b1e1bf4395802b016a274426e84271da6270a05ac35b071a363c37b874d074200ac473805d00020cb405a89cf0a22078c6ba89c5137e051433c89d30bfa076429789c3098a08147528c7d0522246a05ac35b071a363c37f86c3000200ac05a8d33138502d6254820d014a13ec2ba89d3061e15d41d084a911ce0174089815f006e33f43398447026a0fd415e85608087010c015809314be14240ec8a8e80870104021835b071a363c37a86e10dfa1cac37b83a1012600ac05a8a6509ba349c40a85170a9e0f6420e84230c72125c0a28a36816b0d6c1c68d8f0dee1d3438584a901260004015811312d60da412880b50a221a0c4478467132102d625986790256208a021c38d06b6363c37e872b000200ac77781d9061a0104015800100ba12a41ad81d90226024c4b58369008604ac4118153104d010e49d8369012601140a286790ac20afc54d8583040e0c3c44c80dd042a24a2020c02b0082273404985090f7101061ad8d6300561bdc02080431396024c0ec85fa80870e345594041805600040208a8f12d6272a020c6ff0d861bd437086fd0d8e0cb401586f70e160d6c1c684211b9a146406089351272273c0498a6303520104338834709be0f7405a4041805624e449a8043008202d620f84a302262d441e383c5016a060a060c42506b6030419686f71b9a00ac00086fd0d8e109425181cb0a1325ac00041cb9386239c05283a30e5213ec2ba84b713a60c3c0e587a909a6068415a82ed1e4a005227dc4470f751096251835b075e0d6c015838d065a13ec2128f13152113ee01584fb08f3109c23c44fb8dfa1cac015838d09f62a447778a5e89f700ac37a8001065a35744e8830d92d62a620d4c1a9061a072a223cd13080a33f21edc3850aea2c2a1e7ccc3006e37f47818c02868b126c343425194c625ac4e1410d88460432120c3cf19f9028e2908b288113147c78140018002) (ReplayFast.packedGroup 6 0x144102848917520e2c17e86511cf21652076c9310f0502ce1d480ed1a1901ce0128073005a11e44f480b3149603043048a9f09ee2bb2039c02d004a13fc0ba89c708be01cc0bac02d09fe05d4473839b0166017426f802d02ea13fc0598509139a252c6f489be8a1314a458744df86b2137a0bac17506b202cc02e850888931264224450987360d3c1c288751c6610cc2188c9d1af20f5c19c4175816613fc1c2805d005a30a443a816d0c1210cc2188509071e01740f48d7907b61a0c25081748a1307a44fe44ff88f200940ee80b30182182451d87e914f5137e4a98d7109170f4426784c9127a347a23cc0b31852017423bc38510ea10cc218842480e702cc02e860900e510966bc895282db0e6c28e857711aa0e1427984e31a161512059c02d004a02cc21289ed13d2270423b816d13dd11de4778476884b02cc2128a4f08f20d846b186f70d3a250223cc425100a10940598aff004a11e45754425816610940128a4b06c2122c24d841f074e291c0d5802d038211d426f802d06090e9e1cd8577040a1d441c581350c720e9a245c0b3084a0094525848b14a200b45238e5f00a20e6c0e081ab07ca0d5c052855f0f1d122e23c8a50884b109424580b3004a075c568442589161092248c38f05d1122e27f80b306c2124424581d715ad13fe6cb82050ea213ee09a86a1188e12a47314491871e3662244c577073612221d3c38f17460e9a245c05d1852119a244c20510ea1d44244838a85b3122c1ab40b383ba02ca085c10b084621a2059c02d0166272c0d3836109f60b642488475073614742bb82050ea20e2c17e83810ca239e40ed8a6c89f702cc16c880508f22a3227ac381075210fc67d44e587b211fa26fc57504ef029425b878881670b64016827706c2069c0598491838202941b187868167069c1b0839b0a3a15dc10280b30ea215bc17e813507023464244886b095239e4357811901ae07ca13bc2d900a200b413b8e19139911e61cd851d0aee08143a8856f0912346213bc2d9005a0e3c24d841f04ee38dc37a86ef06c602947234277883e126c1c78c2900a20e6c02e851d0aee08142798dbf0ea215bc27182770e321bec6d68f8106b2274c3c2864107c20e046768730849b093437c447780ba119e70c8363002219ca16cc1dd05b1117e0f489f688a30e8c2b78e9b0ac1109602e81ce85b300b401289c707ba009453c805d016629ec01289230702240c67840b3883e126c1c782050aee02cc1b080391b5a36fc5d484250de9093634a80d7108105b624d838f1c7102ce0d183610b8500b63e98cb502da00b412680b305b2265457a8aa10846119c3d68af70786124216cc24d03d202cc0b6802d01261e2c5908aa90702366c23383c30ece2c8a059c0b302d909360b68c29005a011404983a30a3a249454183811b362c4c1b284511a32266423383f908e60f341f98d7900aa187451e8a850bd217d42f781bf049a09f4082849f02560b6434087a1103505b60168093004a2c5453b81e915d100b63e9802d02da32d402e83a30a3a02cc22f8a4f15463464233841d1ac22bfa22fc0b308be12a41c08d9b0786030a22fc05d146a0e046cd8467020a0f0c3b48a5082db0094016816d03ae292a0b6c09315a2024c523805d0702366c23383c307a22b5c0338ad481670e8c28e845e805b02cc0498369005902ce23b8479008a0d9c5e483e907c20154373816d016600c400e44c1871e13fa255c7650129120e1ac8dac88fb0f0c3b444678062119a23cc3a30a3a117c23bc02501260f7222fc04b07023cb422f8d1888cf0e6c1b2834f0ce50c365e4805507d20c3222fcb1306ca0d3c35d445187020ea4589444d8f421de21eec1dd03a6296a1dfc3bf15a2075456e43bf83b6074c03b43438686292c0f08adc868707747b6426787ba11041dd87fe847b1bdc3858344808f011c057801c837b17a45f641678c2a1102060c38508a100960b3851d070a36c4012820d04a60d0c039c577040a0e8c1c5838510ea147411e83db0a7e194422c82fd100600445d44025800200940398d2d071200cc0b38d730b3a06f44a880c0837b0094039859d02ce00cc6fa868f064e00043d0851d071236c46b981bd01561744136825b04ce161c2c885cd136605345f486b1026e11f4154884a837b00940398d2d02ce0e24060c8751c5e1e6a039c0730a3a06f40b34073889a00040b3838500e6114451e4073800211340b38a85124a297401281370be203fc5d786bd0182117a012c167070a114422680010a3a009452e8ad315522b8403983bf08ee2c8a012c44d000232d4233802512b6257406244778ec61a4a012c51d070a113465a84671b6200042368025136226cc062446d806a37d2012c001196a1134233802512a2253c0624025800232d42268467015611b40128f0710721ad2236c8fd11f60312233c001065a29344e48a3d007e0094640898d0d25117e76f8a8a889b113465a816681830f6c2ba80c088a310d443a444d83ae000403d80a513f225dc3c5851d0702059c6d88b2307261d7c683868306be2b4c0e081a5094a0efc3c387890d22103437088751c4e10c421984d91af213d2212c6ef04ed0e563538a7084ef0e8c09a808d072a120a0b3c167000209dc2128b211a66077457a41678a52059a1dfc0011c9627e213bc277084a094c1a181ce847b))))) (q (q (q (ReplayFast.packedGroup 6 0x39242ba825d076a0a2c1de43b585e20e6c01683a7064606e402580711c92157c13b81b104ba3c9a178c3a70646012c0388bc90736392401681b90a3a3b2c1c58dce85730f0c20a429787760edc20a406b826601aa13dc0cb003901ae2a0857500860c9c035827b0a8215d41cd832300860e9c0388e490abe15741788931076a0a5c03b82b9107e197c42143b59042207c32c881c852f083c4048665101501ae01683230a8215d412e804307360c9c49883d7076a06e40388e490abe15741458c3f096e0a5c03580ab075a12b47aa43d784ba0e6c0258277005a0ed40dc80710362327c46c8e48876b012c016802f06950e9e0168323005e21121c5c39b05563b0a1a5c36700f10c8e02180a480d701ac4068813054e203a182c85d0eda216a17cc39b0aba3082178c68303aa0eb216ec4391df10b661cd855d05b10afe0a182be856722843b888cf0cb6227213bc5d11d6d00ae01580aa842312dc052827704221ea2158c25d073636d4394855f1d0d0abe3d4820f0f29070e1cd856703860ed41ab42ab85fa0be42b742a9880a0d420e1c5bb17c5010e09982030386010a101c5770736080c53a8750838700b42bb81c30a8213440bd8bf100e5070e2de8bf3036a01ce1028228808701cc055820d04a600b42bb839b040a010c3a8838b0e8a031c15481c306490aa612c831f029a21ac00d80f8854b2334464865f113509fe40b82a5103500ae35783ad094200aa0ffc39b0ad20d2c24b418187ca125a097c2b3109e21fc1548892823f10142ea40ad836a014c5d3401b8a3a15dc46a8013003602b40588181031238f40da8f5103fe252206ac79d0a81030672a8053179101ce016857707360144102875107160bf43a28073025e010c0a6811f04b2032406682ab0f0a0d6415880930d5e03045044043805a15dc1cd820507161d143a882fd033e083412980d50c8e313c0a48487045209fc178877b1d72338c02182af0759047e039802d025e15dc1cd820507161d143a882fd00a2053412c80c9023e0aac158c0c703863812155cd490b7a15020e1c0c70cda0aba08fc2050ea215dc1cd838b05fa0534066878506b21abc0608a6d09ee2ada060c49b083e0e9a039c02d0aee0e6c102838b0e8a1d4417e819f0a3a23541068253028a327c0da8229063e0bc425b85e500e624c40998b97056101ce10287510aee0e6c1c582fd028a17941d68043926204cc298402d804a00b4060807315d21efc0e98b14805b01cc02183891a5210cc28e8c37005a049c3158e2901660a7c062c0b304aa0bac5f082de81670b7416d827517c100b60398035018202ac0168043016606940e083891a5210c4219851d186e30a43168d79053a0f6c6e487a1064e116c1eb824f055502ce10682530849010e0398305018a02cc02880730856030401681a50382047c021812d1312070a08fc05100e600d41c48322818b01cc1c48d29087a10fc0288c2908560d8c3b040c180e6047c236802500e6047c22f87bf00ba129c27980c1018a2c1c4c540c1823e030422f805d00e600944a680c489e701cc08f845f00ba00944b980c4894f01cc08f845f0c12017401289a70189117e03980d9023d10961c48d290736182428e85771cfa23543478d0b09c61e9a08fc073005a009408f845f084a2bac4f487f915e6129c4ac805d0a3a0d8432786f70e161acc01a8933130e240c54f85f115d90c16667830489d3189c2a344df8bea0a6223cc75108ef04d4731411f805a009408f84770166074c4fb4477823e00940598361039e074c58b41cf849a305208fcccf00e6117c0168025039e047c5098a151c6e00d437b89870d6617c44ec41cf839e01cc22f8025006a261c3df836103a6119e58c8de9154d0c161b18051006a261c1c483051a510d361b08e5c839f01cc22f87f900ba073c0d381d30d060d8472d8e0a839f0e24694839b0ff214742bb8a6f1cfa23543d3862709c634342d18035076e073c1a68e08847b08f46d6445f804a109403987bf077d1096667811e808715d4021430d80a20d7208fc07300a20e24694811f006a0c321aec66f07f60d5a08fcc290736017403983890a3a047a191cd29061b0d8c182c39b06190a2e7728c29073613a42af89b884cf0d8c3c241cf8736099a0e1c3270f421ff2021c07307120e6c28e86430086138c1ca861910ae16cc1ae411f8752335a059c7bf00e7047c039802501662ba44ca81c2823f047c03980b315a6075c526411f823e02cc039802515d214741c08e791cfa05d62bb839b040a12243a8838b05fa179208fc0730166047c52680ab03d62b4a08fc0b300e62bd405580730166293408f802d13d600840128ae900a208145d4813500fa1a84623832315fa313c6818af6816701cc0598175004a29dc0f48b1482eb01cc05980251342073a073cd0d1a5102ce03980e70166249c492847681cf02cc0ba862b0de60e14614887501ce174a0e1c38510ea10c42198c29084905d6039859482db0834129816c816702cc01680a51b6a03c401680b3038201cc0d2830481e3157c47a40b3873614742bb88d5041a094c233807302ea00b44e481a7070201cc541839b0a3a15dc46a820d04a600b402884f3040a21d45d484e909c60e2c17e86511cf202ac0788119016628f40a6812f051609640e187fa81670e04059417580e60e042bb839b0a3a) (q (ReplayFast.packedGroup 6 0x6dc371851d00e239245e4806d07de051c2af8c3f07121c0c4b781671a5105ee016801b005e00ac0358ec9105619ec1cd872d05ca189c2ec80cf041e0b5a097c6270c2a3a4a05fc5410aba0aca035c01b156a00b4371801b09a200bc05f812f00561c1425b806b0b5a05ec0db8177056a012c0178367082505ee035813105de3b0a0bac297027312b42528f56826300b400d802f1e9603461cd804b04ee0d9c02a873280d700b401580bf003603440bd8177026201ac30a829305ad04c60168ecb036206e41cd80ce81a300b401580bf0dc6006c268802f025e00b40178f4b0736012c13b836700aa2f2403c83e10196037471e86150526352416b40cf809609dc1b3808a818f232414588ca817f00b400d802b018e00bc0258c1d0a7a0dcc1cd82770a3a0d9c02a808b17920f8471e8649017d031e00d802d00a7095412b802f009630741cd827706ce031a00dc02d00561b8c28e817505f20344016802b05f219ec00d817500a6032419483e51101014e016802b00360e2403482f90cf6033c02981750dc60e6c28e81310272051c29d80a507ca1ffc0e2801518f6091c13b85a305ba0a54163829c828f147446a85410283189c31b413987360fac3ff81c5055104c61c48373005a00ac17c805302ea0e6c1218139026214ec1f2835d0aba3d8424b413185f200b401582430272006c12d838900d2014c0ba86e30736150431386150b460fac1a884051c3a2fd409580a50f0502b60a2819880a705d4016802b0dc6147402980ad01a3150c2a3825d0c4e18540688c290b45034621b8cc0815b05d4029802d00d230a411c4053803605d4015802d06e602b433d805301920ca4177863e819309f47484053815a00b4015801b071201a40ba8c2f06e6032429d80d100a618fc0a382f5023f04ac16d40d18736090c09c8efb0abe397a064c38900360294016802b015a01a40ba8c2f06e61b8c1cd851d0a82189c30a85a307d61ffc24782ab019209bc0a08322819305d41b9839b185e00b4015801b071201a405685410c4e1b8c30a85a307d612343ff80a50cf6033c748824317b204e420a81c3019205fc34140538736014c1f2848f05b21232067c72d04f20052064c7bb0f8e19a43d540ad80360e240ba8539015a029454b8322815b0f940ba401b82ea00b4371851d041a15dc129801b19e213441ca401b805a05d41068253019e02b41cd851d0aee235401586e306e6006c2a08ea50c4e18542d183eb0ffe080c029826f023e02bc1e0401b805a05d41068253019e02b41cd851d0aee2354015853d0406006c18c805302fa3cdc1f2811f081e1ffc13780c90c8e121c71e80af01a1032618c839b0a3a15dc46a87ff04de14f41b980cf03fe03240a083c11c7a04c416e401b873615dc1068253005a01cc178817b05be006c09540cf873614742bb88d5071234a435388a319e102b60ba8489005a00ac0ba820d04a60dcc1cd851d0aee235437180ad0a823a9431386150b460fac3ff8d4f091d02b6016802b02ea08341298203073614742bb88d50dc61344067831902fa0d2c1d386470b4608ec1f580ad123e159c11543a791aa243c7a68492869700b40ba839b0a3a15dc46a802b019e0c640be832397ea04ac3c1417d841a094c10d8f430ea1033e016820d04a6080c1b9839b0a3a15dc46a807305e205f40bb8f510192033c247424b873601541a7808a82eb00ac1c08705096e0e041258174852f2e5c23d424b805a00ac371851d1a5230a421e843f00d2343471e84e882eb05d4016802b07021c1428e82f90a86151c313861505ca34a422083bb0ffe0a5c5ec8e91002a31ec1698d2d04950be6269802c82eb0e0473e802b0e0a05d2178c39b0a3a15dc46a820d04a600b410180ad00e50aa61b98d1118f60aa41e042e58e5a177400a429d97ea1dfa12fc1c90f45092e0528094841f0bd4761418f97f225e40e28bab031e15ca0bfc7ab041e1e5a0bcc4a31de904c6161825e81db1f1c3e586590f91039e46688cb0cb6226a045c053169a09ba015c02d0116134401583891a5a1b8c076859d1852039a076c02d011613440158d2d07121b8c1cd851d041a15dc12988d501cf039c096408b805600b4019839b068d010e1b383508057010c0158a0702f101ae1cd804b04ee00bc045801d0e0e34a2015c0ed009600b4017806b005605ec125834a805703b4016802f00d61344371839b02f215d429c812f026200ac73a854882f30e6c076804b04ee00b4035851d1d960e2c0bc8055018f0374063417986ce03b2063c39b009609dc0178079179205dc0678eec805700b437184d10736012c13b853904ba039c2ba85a910ea08e417c829d096e031c015412f8736012c13b808b01cd03b6016806b09a2010c37180ed04ba14e461480e70262281c03580ed0a7200b4268812f17d205e40bf825900a20b9443a412f8b5201ac07685370a7215d402183231a520a740978077075a0c3c3bc40ed826603b2158c7ab159e1f22156c0131dcd03b619180ec8517196446640958736025436a82b084f309e43ff840100a903063e487c70cca1eaa035c04300d603041938931026611320dec53b037a0052060c57500d62512037c89110fa0ab4452406d80aa0302035c06b0646012c0378bc9080601b409989310e2501ae28e806b05e214ec01683a7064606e466080710736) (ReplayFast.packedGroup 6 0x7fc0634033800201cc00a8033030632d404380a503820d8c3c787b700be0d8450040918cae232c0dc817f0cb20844464403380e6128432b8015096e232c0dc817f0f76196405280331191021e58e8a7f03d22bc2039c16d0942195c00a80730c7606e425b844707a2021c5fb845708ca230441e8091016e092405c888c816f005432b8bf7041a229c15b8cb50702000405b8337140a0d840bb40b792a60e7448340878cae0e0400a85a10cae0e0400a81cb0f961dd410d886f0a8a14840c881c9112d01ce0b68657002a021c5fb80b7096e11942238d6d002a01ca048c38117fa19dc10781b7120e024411440b7800212843dd8147016e23240bd822110b20f4467e8249110e05c4578850506c622b205bc6570e5a2f9c443828707a21fd405b88be828f12843dd85f900ba195c0a3817b044205f442c8249110e05c45728b030576020a0a3c14717fe17e42e5872d0b622f9c33b85a3110e0a1c44d85eb0fea2254151815516ad021e00a816d0942195c10184b70942080c223800100e632d401a80871ae22b043f48a188407195c0dc817f0c72031c1408202842316d42d684cf1d61083e5fe8677045906e632b81b88397042c3968411080e22343fb80b7118106de203840d067105fe32b81b701cd01ce0398ec114e505b6250852900ba0e0432b8015054216840b6863b02fe12dc221862b1ace3aec1e88ec711ba133c27e820f118216ac3ba892d0586223444b85e10c161d1c36b80b707921fdc1d883ff118505b61c08657002a1684250805d000205b43158d671d76072c7638dc7099e0f440a9820f0eea03b4189831904360714692891b1cee20a2107c5cb07fa103469283c1002620da0b6c3810cae00542d084b709421eec32b806b0632086c4368203018e0b140b642038b5a2f9c267854080d7128446686571136039c152865b0c4e01ac5fe872d0da62164443828702e21fd4581815582aa020a0ffc4cf0b59072e31580c70b960e143158d671d8e11a20bfc65702fe23341808bf70bc6234c4958228838b30a44d641c390f219342f7837c80df0c2c03741bd864e1e8444d4199873a014431d838f09421bd40cc85550dde07e426c8751090a0d5a0dcc8cd1e1e2fdc0dbc10b11a506c60e98a4a83330e7402884a1072e18ec37e86f50aaa1cac37784d919720d5c1b684e4831f00044fb417f919a3c3c44d4033806616b20beccfd121a179c671417b854a1974334866111b505de44c88bb0cbe22f20b6c1c91129059e07a80f705920ab20a0cb85093a2e2a098c4df06f9042e329864d04aa1624369406b80d6344a064c4b31dfd02fe6148f2681130a9c119407385420b82038c39d0619011e2bc8f3480670da44d7401b886e006a015c4cb011100961c88edc803702bc1f640158a3a00542ba82f9026200ac012801b00e2188405f402d906a140c41340158066006c038802d0a3a0e0467e803709a60e8c43a85e908b2072c6718015059e062425f8222802b005416781bc80872ee40644033805a042c019804700e618240388389073e028c69685b7002a34f467882830282010c096410b80e6011c38a8609005a344c1ac83811a7a34cc012801b0f1a111c1288f1711f225cc4d28923129a04d40d5810a828f162c2cc86308283096c13581c480e700b4039896b074600b4699802500361e34038851d17f209442f2825b031d01ce023802500361e34038802d0a3a005401b86cd097e05040398d2d05a60e8c1a341418c2618ac4c083ce80e7006c016802500e2050401b8cfd008e14ec0398175074621d42f481bd076e061c4b5821112e505060e5802c82630e242a140738aee01ca023c02500361e34038802d0a3a132c26885370a7a0e5400d80710a7a14dc023412f88ca12da023c51d074621d41e28942805f00bc0dc8177008e3bb208fc72d056502fe05f807703ae29a2064c02f1baa01e413a8c78817f07540f08a5a812b17342f785a307760edc20b40718a3a0be41c0854680d7102c67e4069916622c432c88ae805734cc016401b805a00ac765851d005a0e6c371801b00560e1402582771a16330421984311c7a151a015c02d00d2006c1c2802d0dc60e6c28e8c291a1600b400d8c290dc601c428e802b12de029411b8c9d08660e1429f8d8300d6014404a402b805a30a437184d1005501c60b6801a80d7176412285c48057327411b401b80362ad401540439d920e2459d8d2c805700b4015806b0cf6006c25b81750086032405f8071036e0854194879505d6097a05fc51d005a00ac0358043017e032433d8175096e006c1cd88e900e206dc0b382ef187d02fe69682d112dd01c633d851d002a34443968bf305820b344b78e9901f22fd4400404380360d9c016802b00d619ec0ba84b7003604c40218071036e0e6c025817b005e3b2413b86e31c922f2409780be80e300b40db804b073601c47248bc902820eec08f81470a7634a20a3c51d0715047e2a0855f023d0506016802f1d920e6c02582770dc6051c2af8141023f00b40178ec90736012c13b851d12de30fc210820f023d010e1cd802b026201ac00d804b008600b4017839b1d92012c13b86e30a3a0d9c72483e1028e061c2ae861505263a642fb4131805a01ac00d802f1d9220ac1cd81310372033a05fc541017e157c157868282cf00b40178ec90736012c13b8eed0372))) (q (ReplayFast.packedGroup 6 0x1a0c02f87b1032201ce1b18073027106460c88b1483533184731419193f2056e01f815b0d2605b61af8d2e82b70e4c559415786c6056c704408b9b5a1bdc385849b083e113c07e8d6c80a700bc02f815702da014c05289c30002022c52d405389460e3c0008a5b07561bd437786fd0e56094c1b385fb01da19bc0fc84d91e3a299402981df148d05b602f8f7302ad020e08b84a3071e3a54041852d02d9060e0008a5a82af00bc0ab417f83c601da0bec5cf06a905de1af8dc082af079452e41558eb209ca068ceed01a100be0ab8cb502ae05540ec805f005e05dc0008b730092056e1e1815a82ef00bc0ec8155000205c60eb8a7c82af05540ec805f005e05c40008b7d02ae12d4251817682af05fc65d84cd1c2a045400089ab16fa285c2518c330dfe055c361817c82ff00045be838f000229f450b80211cd61bdc34e81eb00fa045407e81a882e305540ec805f02e200ba0becc59157d05c60008b73142e38dc1b08c9882ab05c40ac815482ef07046ef885882ab017c01781d9094605c41b18e09174a16fc01a83830f0a055409780d7146505c60b88cb503b205c405286f102ed05c60b881d9005e017c0be8a8f1c6e1bd437784a306ca0e3c076863d06ca19bc39a8053179e044c23e828482fb00bc7b9805e82ef07046ef878e82e305c40ec805f005e02941c783ab0dea0d8c3778e470f6e107c1b08a2882e300bc0ec805f0936075c547416d800a08fa0afcba51b920f0c1ac83a482b7044c3b440ed8f0a3c643a84079892a1d5c45a83c3047e14ac1a2407386c600dc19e833b09aa0552017c1d900be2e4401788650f6201cc5b58a2100f22e0c70a83d1096a02ac14d8307158a035c471407994420d7c01f83931a1e34bc5c786930d221a5c03286b30dc2311c1c68dc102b602aa039c3830e6a26dc1b18ba51c121354039402f83b200bc54381e915f100be0ec8a87172200bc3788b6b02da0dfc01b8735136e12d41e88dfd099a0f4c07e8c92805f076402f8a8717062e440af8b6b191228841b48b6b07262a1c5c1849f083e00dc39a89b7182e046c34d86a507861bbc64a833f067614341b8802f04c22e3a017c369008a00dc228864b01da081c06e83b3005e01e20afc15f150e0d9433784d90e6a305c351872b00a6112c5c7415f9706127c5438117083e288405280211b2e1eec1b18ce90d4217e4623870f1d660f0c39f8db500e21e1424a8135179e159c1fe8ab902bd05b665a8a2082ab30a43168072828318443224073873a01443c2866f08e60fcc1fc84b900e61062076c641128503060108e1e80d705d43dd405f80be01ac07680c1006a000458c8d7113fa000458c836102f20d8c70480d70db903064fe836100022c6405280c081db2ccc3d88a6100022c640188d7104a62cac0fa8ad700022c640298b3501730e4456f406b8172017c000806b16ee0504515836114560d8c06b80ec828300040ac8b7680eb0d840d58e5b0fd901ae02f80b900ea00d402e814102aa12a403583631ae238243c28a2701ae0fe41b087f280d700045b88e1500d505561c1815506c60e740288c29174a38243c28473099a13541f983f919da22b40398361145d05560008a1503560d320a0c0010282051e1b18139974a382409c866e8283077c57641398972333203ac369009232d401a815900022dc404e8045095201d420487ba825f0fcc1fc87f481db38243f983f90f0903061b187b6817307640eb8a92816f0c6c18a824a8123254c5e7866e81170d8c742405380960da45e483e907c20e6c1a7805307aa0fe462d884707163bb2029c36907360d3c02a8d9b050a0dd4029838b011501ce2f483f30cfa17b404a837c80d707b4357405f9712076459140338066195c00a805f00e6024431d806b17ee341c65a81c1034a219a035c0150cae06e41c0806b0c9a17bc636409180e6017c01984a5002a2c9c32b80910c5602ac184889b196a288c5e881ab10b101ce00a80730c7604e40dc4073802a017c0198b27170a05040eb8a8900e6005459386571ada06f4168835a80e70054101405f9ad2017a037c63b0371017e037803300be01cc31d84a5002a06e2039c015151208341298015137618ac055862500e607c457d40738702134c1208d2280bf005432b80730c76017a039c01500de00cc5448b850282107c00a8b850bf2045c0138ce880df0054252820280d7195c46e86670cc6229c10888da80bf05d40dc40338066195c02f806b025e35b2035c05f0cae00cc03984b70c5632d419380a50f421eaa02fc0150cae00cc5fb8073094206e431d805f037a00d43158c1905a201aa02fc015094206e431d87bb0cae00cc5fb8073014a01140de86570c56017c0bd82d1059e20b4443806f016e05c442c827d036606fa05bcb03022e2952037c4d3057a344a02fcbfd17ce0a1c4944033802a1284019863b037201cc1c0865700be01bc19380b70b421dd2037c657002a0c9c25b86cf0171017e00a84a1006618ec0dc865700be00d46fa84b680bf005425080330c7606e40398657096e32d40e580a501da3c3c05c403380e6128432b8015000200cc02f8327096e111c65a83d10172029401a80b71b9235c43ba84cf168a33dc127806e8173195c060810b056102de203840d1c11017e32b832702fd00ce25083810cae005401980351bea16842a084b701ce) (q (ReplayFast.packedGroup 6 0x25b44b884a900762c6c71886f70e161d3406d811c807700044b68971006a261c01d8076825f000458e839100020ba452d40d591fe2b42034c19912c50166001844304a630a4028839d025e00541b18ccf0cde1e1471983e907c205e406a8383174a382409c83b309aa11cc1f983f90bd226f459e83b9012a17d45d38d491ada265c41487510abe014c3fa806900b20c1206ac015014a36d42af80d4842b0ecc0c3419183220eba108ca6503322982097c12f0405081e6e5835684070e7402883630f0a068c05281d1806a01ca097cccf088605e407281d10afe014c32b84b706c619bc3c28ba51c1222b45af812f00b221620e8c0e5006a0e0c1ce8c2904a60d8c020818d81e62e92072c0a506c63c7a06ac0530cae01aa033c36300e500b61c0852119de1cc2001c02d000635a400089c700ce00540f28a1680cf271c2548ebd1c7100160008a18800735a40168003000a333c0288205175204d400a8ebf01aa019c0418c1f13bd03560288205175204d400a89cd137e273c1c78511090100160288205175200540a2800503ca019e5158207182d001625489cd071e084471b4003805a019c00189d1199e110c07c8a2d010628c2001cccf088603e406a84431ea63afc25480051456278409b87410006039435b86fb10ed035605089ce80cf00b46678253031a27445168067182e0f0c10383630cde020c06a8a30831b0634050839115be273a0c6c39109520e7461483630f0a0f840c641b7876613544de413d9cf21ebc2678d24801b00340e84005872209cc0028e9480f30d3c079402d9ad201e409e8253005a02840db41f18dbe07c20dbcccf0a96110c0db8bf501f2083c254802107223a5207cc3630f0a0fa43378ccf073a03e41b1866f01a61d440fe819a836f094c0db83630f0a0f84150839d18520e44254818d127224d408e418d870203cc19c83c319de0eac68c85470dee10740c640d587023882016c0a10a96110c1b18ccf0f0a0f644988133005a04d406a82030b1d083e52187e91525080e37b86f50d3a1bbc62681f1152503561b1878507d219bc667839d0886035407cc14d04c613b465e859f1a3103561b1839d07021e141f08c290886050c09880f3067a0ce40098cef01f210fc67280d481e70e0426780f2805b0d8c337839d00a2034c3a8821703fa04cc4988cf50059066e1c08cf5197a150a098c2990be604c20c8c7230a5d01061b18040827b109c6b481b7027a248448e803a827b248448e811d81ae066c09e40f39a4a0ea203cc0f3023a06440ab84a906c6333c107866f1ad23d8c20f84d906c21fb437b86fd0dea1c2c34686ef039603b47238a55043e2f3c03c41918322080c107cccf1ad22a52101c3631ad22a6468980d714aa0d842e188408323365c34f869506c6333c2488b9f1a26035c4208b04823b03cc00081571ad229fa079c19101e504361218ea504523d8416a85790bd63002079c15704060474254820f022635a40008a3b14f6108c3f686f70e1615c4086844f150203cc534420f9ad2000410283a314f605141b087ed01361be401c8d168407005410180511836083c1108205042908866678a92842b0d84254838f1ac6084637a86ef06c603b2107c20504061d4427d8d96840f126c1c7869b0d3a1bbc37b848301d9080e00a800102ae35a453e41ff83be29520f8c38f09362fea0f5c1df1469072e0d384c6837f0d8c7048ba50706332435387548213035c25480a90212008c21187ed0dee1be437f870b00ca1acc34a86c30ae2113c05d8c911082058c11886cb0e4d06b625487ed0dee1c2c3a680da83470e7402883e907ca12aa004c3910b1e1bdc37c882f0d2a00240d1419b8b1e1be434a8840827b044c0cd40f38bf203ca08ec51106c21fb437c823f0d2a3a2a031c24d0b1d00f63a782e680770e4406b84a9023a21dc1b086f50df21bfc70686950d8634bc0318e6302c6002401e803b035a0c0c6ae813c837b103c1ff8784836f0e44174419b81ae12a42c783610dee1be437f80650d2a1b0c3608d2f00c6398c0b183c7000e00f401d81ad05c61b244b24191895208143a881351cca1fb20abcd970d3a0daa09dc5470c42030a035c0c3096e01aa07bc001162d037627584f10eee200c1348cda819f126c20f815e8187160c00a8580814f000453f80c316e901ce1a88e4d04f5017e1bd80c918b5014e029802f00be2c9403980a7164a000458d81571659029e01a80011ae22c6a039c05f005e014c592868314c6000458d8073196a27fc27b8aaf096a0f441b18ca31da21df2039c02f00a62c9453180011636017c251838f165a107c03989ff014a365c6cc869b06b21f52039c02f00a62c94531805f165a094c03980a7155d01ce531800116360d9c0258b2d022e107c251838f13061a0c60b802700ce1a6c34e8ce907860f1c37786f70bf2366c1b8837306a20f643ec80ed11da11fc046813b0c72177c03982a10c0e1d0c43b834880e730840cd813301ee0bcc06780dd0bb62614423405380a600bc341805f00e6064400080351ae212d41e88e8305360d642334191806a35c465a84b507a23a0c58a89f905360d6401f8aa9011717c45d88d2e80e7014c017868300be06440008073162e1ec44fb808b0fd22a9a045c00107060d84045860500ee1c0c0d9c1df15a101ce1c18072832300bc59080530706) (ReplayFast.packedGroup 6 0xe0c01a8051073a30a402e820d0afe00bc32b81c306c601045d2866f1c1201cc1d98cf508e61c0c2f482710ee9042607c814701e303e4001810d006e35c400180f9041a02946da8109199e01ac32b80f1005d0436106863c821301441ce820d0daa31942bf893681f3017400a80e501ef00d406a40e58006083400a80e481ab0d8c3c283e1070201441ce80d50679031e0ba80c6819f0e441c78b34803f0e1c21a81231326156c2374009835e1ed2002c41f0dd5000e002801f001200d400189fb000235c44fb401f800a002400f8015019e03640008b1b01ee38540bf40f7802a036400081b31635033e002800301ee001400f80030012033c1b0897b04a606fc00d8b2b1bd22aaa067c005003e005400180090002051c58b401f8012001400f8001019e3854190807701b2078c58d40e9864e1e843f840cf81b2000401a803b9bea0efa00fc009000a000c0008b170076033c5978001162e0d842948daf0afe007c595819900a500ee0008b17073a014401a838304a600ec596836300822e9406ac07900e500ee0008b170a52051a009c06900a500260028013001200ec00a800114b6079458d403b8de2005431e40098026001401d80d50002296c0f2800881ab004c378803b8026001401d800107ba2b4201dc0591cbd004e002800300022c5c009803b019f1f34596403b800a000c0f28a5e803f00046678b168027001400188df14bd00266838b1a800b35a40018009003e00ec1298005000200544e38c170d3a1bdc71a8013142900160018009003e00ec1298005084e028447c89c7142e341c4f48029021e06743c08a1a80c7000450b403b8002284a00fcd690012000c01d80cf00c600546b8873b003e07942608a2a80c7018c00a8a24819f094c00180090076033c1ce8c2901a9033e1bf836307a2254c39d8ca30cde1e145af83e900b233d425c875104ae098c6af814d086a267c6a983250afa08a2031c6f1138100ee4e58c170d3a1bdc6678e35144d006e01a838307360d8c0208ba5069e06da004cd69007608140318001002a000c129800900362dcc1bf83d100262ddc1c784a301ae043c3b5822f026a0d6439b8ba880370794031401386fe08141d184af085e31240098129028a31f431f813080270dfc353842f074612bc61686d90a4631241e88a0f040a185c311896705a20f7c00d8013002e12341a08ee10ab2357c048cf510451002600a8363199e38cc04881e500120dfc1e889531946357c4cf8ae281230d8c3c283e9040a1d4409a83a300a20d4c6678015029a09540f2809107a2254c65180df1952106c24c810f189a1a846238bb281232b2427b8b9480c700ec001801504a60e8c031837f012200044918a7d07a2033c5258cc3194637c41ac84c5099a144464e8db901d229ec251819103c617e4534899f0fd228ea074c015000229f44918a0f00be17e454084ad0321033e00a800103be29f2048c37f040a00541298c290ea204d439d8d7106c6254c1e880371c6619bc3c28d5f07d20244549820f14a6128c1b080d7086a069c23880fd03e5024600a8ca909b217046af83d106fe0e8c1b08091086a20946dc83ff01ae155c3f9409186c207ac0a682551e82106424c83af0dfa1a340e587e914a1018e102801504a62a3c497800114f21d4409a836106c6333c02a866f0f0a2a343ed84d907b20e3c6b186fd0dea1bfc34686ef0d86072c76b8a4f147e327c0da80d702ba058407e89310602043201dc00304a600ec04880630002033c18881c50f020d847478b7e819f000418881e516f5018e04880cf1a0e000453f80631495033e0008a7d014229fa048c09100020c445ba409194f2109c548403b8006094c1ce8c290076024466780cf01aa008406d8d7106c6254c1e88059006e19bc654875119ea095c7a084490835036e1c88f22819f094c6678c29073a033c06acd7106c6122c4a940cf86fe2a64549836109460ebc0cc8a9b1ae20d8c4a983d1096a083c01b866f0972357c41240918076079437880a103fd01661b180908077094c0128ccf185200ec0048381073a01441b1866f0f0a0fa41f0802d1a3203e427a807909ce0ce4472847307e60954067817500b1033e2bd832a80b30d8445787b3115214040cd822510a9002600483611c9d00ee547803b0f9a293a01dcccf06c2069c3ed8e5c804b07940508a90801717440be400989462e52001c0030012009401d818f04a623cc0df805913fa00544ff800b13ad01664fe801513fe0e3c1c18c5f0e16309c067403b8012000c01289c3002a27fc00089f7010600ea012c00300120094500800113ee080c1c184a900b227fc71886f70e161d3406d80cf80ee1c0c19a4059800227dc01a898700ee00ec08c8391019e134c0ed89e4804b000c0048024807b0f0c67e4025800227dc012803b999e27f2012ca0113860e443ee40098006016400480250002005458d803b02122a9a005c511001500ee00a8b1b0706077c0d680d4804b00040ab8a5a8013000c02c812f000225c44b68b1d072200ec553842300122c6c287800b095204140128e6902be0cc419786f70dfa1bd4262874d0e5603a42978107051a180c0e486ed007a154a005ce37047e1bdc00586b31e010026000803b154e108c1c889730706094c25487e9020a2c640af83a1099e134c5a78d1909760024568403b8002)))) (q (q (ReplayFast.packedGroup 6 0x14cc799418584da096c06f897c815f02bc1f1416b805605ac265819309ce08d40c240bd81ae02f2126c975091a10e426d41f183c607c46b6424983a6031a0c0c3990301091e0f28160848b107c5b2423f81ae009c6e18d090d3e0d6434a8d1300b6069c01d423d879a2aea11dc3e108623cf211cc50f0b0908de0d6842702f108ce0cc80a1033508c6049817f01420432117c19b084e02e2116c093021a109c064422b8232109c067422383c2076c0214221874212c20c4c60d0185061e0e980428007000c0c4414187663d440c340b7816e0502109cc9502ad08460ff8c6f0535039609785f101c9083e02a8579096a2f5c7308644841317fc30281468407330c1e585a283ff10d41be41f594ce0df20f9c6ab1a8907c609080aa82831a140a041eb87462962019c4750065073e21e8e1a83970e041d441c9874226e20e2c03708a906260c28beb031104f61c0813c837f0bdc3a541a584d213b44304001800206920dbc00111ad06ce0008864836300047a741af80023ab20d6c001171d067600088fc81570004055419b80022a220ccc001150d065600089c88323000451e418f80022a2a0c1c001137505fe0008a2082fb000457c417980022daa0b8c001171105be0008b9082c30004592415f80022c9a0aec00116410566000897682af0004541415580022e0a0a3c001170d04be0008b80825b0004542412380022e3208ec001143d04660008b8a821b0004511410980022e12083c001172503e60008b2281ef000456240f180022b1a072c0011585037600089da81b7000455e40d580022aa2068c00116d9033e0008b688193000450840c780022ba205cc00114ed029e0008b66812b000458a40878002268a041c00116dd01de0008a1c80eb00044fc407380022bda034c00115a5018e0008afc80bb00044f5404b80022bd2021c001149900ee0008afa8027000452e400b8002249a001c16b1a3d000600181d70001000e0018073000201a40258013002a2ccc65a838f15be2cb2000c0690096000c039805d0026005401d8443000201d402283a300ee0d945e4800b184205641ec8a9300c638d409a86fd0ea23b0c36381f90abe18f40298657061e12dc109835b0342010a03bc013002a000c02580010f6229f203acb1b02b2298a034c003156a004c00a807300ea000403440758002004c025800300ba005455a80451dc229f44d5809d0d5100ee0258003002600540008075009600ea03accb502b22a3a031c1f11c6d012e0f281d90006004c039805d00c632d40ac804b06ca002c5e4803114be12a40ef8a47156a0fa4530838f1c6e1bd437780ed04120342031c1e500061ec40ec8073030500ee0018013002a32d45b94013800632d4009803b00c600040018093162e01d453c809d17aa074c57540758006024c0eb8b1680c70004009803b16e6000c04981d9162d00ee00080030f62000c03a8013012600ec254806280eb000401d80130006024c58e8b7b03de1ec453f403b800202e401d406983ca075c58d403b8026000c018806900ea2cdc01d800280eb000c0498075070602745e98ad103b22bba03ac0030126296c0ec8a7c80d3004c0b7800301261ec40d88a5a80c7029c01e8086807725ac5254013800600c402e80d5002601cc0318069173200ec5ca401380ba000c01880d50952004c031806901b638e2009c05d000600c406a80690006004c0ac8a988027018c0398069000605642bf8013152501ce049800280d30764294800306ca012c005809302b219bc26c8063019e15fc0bc83ab00a608440348b3501062cba034c003012605e41d586f703ea14a40298657096e1bf4395874d00ba143c0cc81f70aa205545958ad700ee07e421181070ea22ab4262842080c72ad4001403b80d200be2bf80528007000c0ec802e807310dc064402f805e00e40318001005e00e400a8ebd00ba000c1068a1911f200ec03984d319fa344c1ac8daf03f6145c37e872b0aa213640634073807200bc4f481d3000500ee01c802f0006075c4e34039800600e401d807309ae000c01780390002074c577407380060004017803902e100ee0018001005e00e403a8b72807301cc01c8003000200bc1068035064200ea039c039000600bc6838072807300540018001005e01741068039012a26b401a80dd09a633f40c980c78056031a06ec001005e005404a8b7515e20d840e740c799da282c67785810c1a25ba04ac00303560d8472d858e807300bc01c80951a260d6467e83c309a60e04001800100ba075c53c892314f633bc11e85f90a8d00e604a8d1319fa00dc1c0801500060004017805d018e2dd44d68a7f0042111c1fa8dc307422a5c34f80a30d2a33b4622802b00720372063c0951a2633f401b8381002a000c000802f00ba111c1fa81d71246163c01186f90d2a0e8454b8c45014600e467680dd00550256001802f00e700040eb81b0805f01cc01a8d71005e02546678a2b000601cc1c180c7145238dc37b86b303aa045438185f113c1031e04a814700e50256039805d002a03da039c02f000603940eb89ce805f03c401a8d7101e200d41c180f900a20e74614805d00060834667810900e60d8c00d8041174a19bc3c28e091c6613541d983e9019611cc1fc83f3167a17a46a480950bea35b4096899710522ea476181950abe0c6c063802e80e7) (q (ReplayFast.packedGroup 6 0x94c12b804f001205a448d801d066613540778c768033098c325805d008d00360c381731ad200640bf836304ce0fa46b482330052008432b80e1021e305c351869b0d421b143778c470e1e01240aa81ad02e2053c0598d37072e01041e380ed0a2e357404481f9001901263378051073a0834129802900ee009424f8e63026a1d4410b82011232176c27c401982e605440c38d69041a094c1c08753019203cc04d801906ee0de473c81890156044401483cd0162073c1ff813301ae01243ae401980520834129815101e612643a98381003206241e6843d039e34641fd83fd067214d4086867f01720c040204189841a094c09e810d068503ce1c0839d06c6099c1f083f301e60ce2064c17302a21d4c1c081871ad2083412980c9073a0d8c13383e1005a03cc2a140c98456026c0db849f0052109c05c8d970a2e1a6c3ac8e808137042421380a6803300642f78d1c803333dc1c0820d04a636a432a8263040213c404d80170022006407d837b0d7603220c3cd69041a094c1d0843b047a12cc6168ccf02fe04f408d417f82fe00a20b9cd69005215e42bd8173199e05fe11980d1846e02842b180d082e715ec2bc8d6902e601dc0128233014200a46cb849f0ac61a840688c4708ee034a0b9c19902aa06b40b88397005208dc0a78d9704ce034c34d83d9026a3d620a8c151084e28340c1416b8742019c5df812b0266051421d80e31e9230c4163801100323482040c14507421584040809a829b0084059414b82e6301a0a4c38109a633f4677854682770524646412781f6005c739411b828a1ce43a2874a81bb17a45e340b5999e00a400180b91b2e1a7c355811702a20e840eb8095016a077406340b58052134c3a98cfd04320f0c06b80b481930d042618cec813b02740dd40c5874210bc1e8884918d216e46fe404586ea0112047cc2909922f3c0d284ed0b2e1d4413181cb0299019e0a58ec480bb148c27740458c8607aa020c0d70d59009e0a88427030500162218093004e041c09180050105000e01a8389002a000c020839d18520d8c316818d00cd000e00180151ad2057c0ea803a800700ec00180150f6200d46b483890046021c022842d09a633f40b583cd07aa33bc6768d230312151a022cd69007601140f380dc808b343c063403b871235a401a80ab0fa637d44c38015004e019c01d8dc9008a148428f8023010e33b42ce805d04a5021e04381591e56060a01dc01500ce009c269803b011e032201dc015007603c406880a9065a00fc39e408f802a019c2698d0f049101760e9899480930df404780f4808b04ec2a1403180a2081a014c05d0f62031402e8045006200a4024814508762c7c08d8093074201144948c831ce6319208dc40907f22a5a024c04900ba024c31e811b0052031402e80310786024c7b48cb503de06544b4839d03ae03e404a8eb30e12057c28b8c948237012402e8093023500a602e8029196a07ba014c04900ba024c014811b830e004a014c1d70092017401883c30126035403484230052046c60b40b38d323aca024c04900ba02cc4b5805c80930174049801312d60122062c05d0126005406287b10375031602e80150167024c04ec1d7048d0176130805d04be05fa03ac1c10002030c3f1405d804e000c055862b070a06a44cf805d1c2a049c47b847101660314219829e80bb096c1354003813a000c00a81e302fd000e0ed809d00ba00dc0138cc306fe067443882a100ea1fbc1168231073a33f412084d3000501d604e802703b60174683809d00ea07b40bf41a987a2009a0a8cc29010d027604e8093038e054204ec093013a05460f081d50025016602c8db48237307c08d869f02a207ca09bc49f0be204dc0d4423f9c46283a0e8c4d5066631720ddc049002506be24f812c829f127c0b84031812600c43d88cfd029e05840f28012829f33f40eb804983b20662018c03100920da441b814e832b024c0ac81d7001503fe08780ff0321047631d8397094a144a086c0150126110c013803f084e08fc0cd40db81e2109c06d40dd802a057c064c0690376025203bc0a10231009e013817f002a01dc1308075019201441ce836303ae07440ca40c984c201d4064826904c201dc06e802702fe00540868251023a06bc12784dd0d720f0c3468dc91c1233f426283590002141a130c02702fe096e6b4819504de009c0bf8015045901de013817f04a201dc12d826d002a08b4130819504df0d8c68981dd00b909b6013817f00ee094412d807504c209a60eb819484c335a4134807484b7047412d807504da00d4130426d823a09ac12dc381002a107c0ce8871013e08b40ca839d06c6099c24f83e1023603cc3cf402784b6094408e826d01ba097c054809f032a009c3a4426d83ca07c40ca425b838e07940ca425184b6333c116825104d706540eb807484d32f540e9805c84a3096c12f825102fd09864c381d50155097e0ec807483171ca41028b111ca612f43de405f863a15e43de818b0bae017a12dc25b032a00540f2817e84b7096c6b4807484b700540ec817e84a335a403a803507060e840ce88710146074c02e84d31be205ac676424f8ece01da05ec0230179019e028839d00cd07be0f7815d012601da037c54b08ea129403741ef80ee093c0aa81ef0f62055a127c1d70fa6055a126c24d06f908d61bd851f0a42) (ReplayFast.packedGroup 6 0x10bc257824c801300540cd811d025900166b4801d00120834129800506fe005c00f802519862de42668041074607fc292862f0092011c005404986fe0e8c0ff8525086a071410183fb18d1011e00e81b0808335a40bf40259ad20104019401f802e35a400e8015036208ba00bc0051ad200740558d71006e088a002c047028600241068253003a35a400b8015004e009425b801f070202ac0888005073a0d8c13381310266344c1f08079005a0ce41be895707aa10fc3188810808f00241068253003a35a400b8015004e009425b801f0156044400280470ea21cfc10d813304fd011e00b8381003a00141ce804f0ea100161068253001200746b48017002a009c012801f015600a404d8005045e08ac300841f018100961c083a1028a10ec11e874b06fa0bdc08d89550059007e24c81750e7205140df4017803a35a400480170932046c0ba40179ad200740558009004a005c0fb818e802f002400e80ab1ad2007c01282090c660c2c0238233040a012425b8145163e005c09987e48093227c11388ca808f00740fb80aa804b00746b481b10331007e00e80090c6602ac6b4802502de0554300801e804b002400e8d690c6602ac104801f926204cc38e84b702ea20c200ec01f003a027c60d812100fd007600e801f002a066400c820d04a6007c10283a3003a002c0248037004a04b463e823d05220a540a04025803a007c00a81990a2208341298025017200a41c9835f007e002c1d18d2f0d221b840bb83d9042610d46dc8cc31405009600f801d1cae009400a803380320662012c01f003a395c00a81990a2200241028051163e1d4409a820d04a600a401b819f017e0c641218ea501d613142fc80250d7e1d342974025831e04b42528e631ae2055a00fcd69004a051409a801f004e0074004820d04a608cc0cd812d072e063c079862902ae0d8c122866f0e3613642c94025803e009c00e8009041a094c069873f013e063c1198025025a03cc019402581a61d441ce800908763bf40128bcf0a81007e00e8833045d007600f801d002a0106014856303ca05e200fc01d040a002401480510ea22c7c09a801f0082008407e807d0d42311c0ba8bb2808300741028051163e002400f81750ea2083412983a31852012415f836304ce01b41f0831900823d4401b824305aa0a5410a4041802a081401481e502aa011c0be401f803a04943f5843518520834129801f00e2138c30b803d06fe11c201ec4050f49007e09284351891007600e803d003e10d41ce8d7112a636e401b8526803f007c01ec01d07a2054a00fc07b01a200a200ec07b041a094c025801f0742051421d8027003a06d410b80170022013407d82910205007621d8145001200f417b801d01f6005c1568b1f1ce6090c0fe8be50f3100f601e8027087605141d08009041a094c39c8181092e0104147808907fa018c07a80ad02d60a243ba821f1235018e0a2804100e6005c1568b1f1c760b0403140738876051400480e31b7603ec00b82ad163e1724031c21f0ee900f6013843b028a0e84004820d04a600f424b83e700823d440b382cb05a60ab407d404184020c4c14882fe807b10ec0a282f7024e214a012c3a11dfa060417d8750803f012c03d8009096e05d403180410bf2007c0a38109025e009431d80330c4e14dc3e082e5118a0894468850110bd007e03d80290182365c08b841f0d42007c387803d08a501060398063001205d425b8085025e0104091408580e6018c004807b02ea12dc0428147004a00cc0698091023e03aa042c07300c6002403d8175096e012c014814d0786010467e8084808300a46cb86a1188e01047318301026a034c0734073801205d4013804b041a094c014822b0112026c20f80c10bf217f40a4823680c7002425b80930052042c2f18df70ca619343a8826504aa166c115809b01be0fc415c814c8097018c0ee804a80c7018c03d81e5036e109c05a8ccf046d018e03d8009005212dc0ba80630afa021400f81b9083e18ec0d685fd0181018e0048175096e01ec01481b7084e0e04039851703ba018c0638d970c760e7434d81c30eb63a02039c1dd00e502260048089020d02c63ba817b08c60372042c009010a041a048c21d044e36d2044c427010500960128154810b02840b7405587461904292856e809f0804098401f80ee05c2004c009096a013c04f8085003d013e0278009096a10d41068253012600a402a861b07a20614044823301ae0e8c33c80231b7204b462d87eb079602e41ec803f06be0e4c65981768113002402a862303610156004843507a20dfc6a9404f801210d41e88d4680930964132813f1235007609f8ed8801300246b4801d009100360ef8072801300240b9800d040a05441068253009e01441338055057e0fa45eb8090809f00346b480490cf200a402781570172056c096405d98761a44697404f83ca01260048173001a19e41028015074605446b4820d04a600a40cc815502e200840a780b30786011c0be8037092a0cec1ba8cb70ade19041d980b1039e065c1f086da808f365c3508c470d3e1a54725847902f1002600680151ad200a41ac8363001200740be81a7033205540bc895f1b2d00760f2801983be010a004c173001a0d8c00c82050746054410682530012007418f81b50451007664f891a801300dc10283a3041a))) (q (q (ReplayFast.packedGroup 6 0x7fc01840198046005400bc19b002e02e2009c013054200ec00a80110002066c014802d03f6035c3cb876f004a011443140138026000c25a83d100d5004e00080ab060e000c014802700321eaa004c2ed0011003e02f80010066013c6b681d5005204540118e150242055407b80a9026e05c46678179065a00fc00986930d660734007403383b20002016c027005100ae1d0875d009a1de2012c25704aa0092013c0570085003602b800c803f0dd411a401b9852019a00bc00b1c85004e0058bbc8023075c000400b83560002004c27d002d0006008801500be00a40048ccf002600fc0008033002a010406b8023005a094c1c186a706be34bc349870b00ca006c00f85710096351401c83c31be6077c005401b802a07c40204009802a000401981130052008c02b8253004e127c09b801f0056004c1b1866f0012006c09c4009804e107c00a804100120124674855f0bfa0142015c027072600a401f832d000200cc20f801500820d7c02e4011802200a40008033000600246cb869b0dde015c02180371a1e02d4009802706c6107c24f83971c8d004601b8001005200ac6878013199e009c0178657096e01ba000c0010012004400a81e50081004601b802900ae00040218d0f00b2004a000c3d10022009c0148e0906b20364009803f0002103c14d808b003d000606c801300060044000803700560104013802904720142000c003002200a406b80570002014432b806300a2195c70a805480030e8c008802701b2004c1c98029007e38241ac8dc906fe035c0118057005a094c01e84b50422007c2f886b50d2a1b940308dc100020f6466184cd082a327433a8d528023004401b80350e76004a01acd0f005100461d0837f0052015c01682530e2e01a401a80090086012404b80131a820044653403584a600b438b8dc9006a0dfc3538015095e11840624069895e0dfc3eb856504a600b438b8069085e0e84620846b091a0234065871706fe1f5c2918967038e04a2034c37f0fae01c403484af0aca1ce2038c02900ae00146b78042809b0bb40264031873a068c018406d91e20422035c5c70c3e3a72002c005044101a60028080806300140184067800a021a031c00500e9017e002809c805f00140174055800a03a2029c00500d50146002805280030014000404f800a06ca026c0051895012e00286828093001472f4047800a3c7a022c005131d010e00280a4808300140b0403d800a030a01bc00502bd00ce002815c805b00140ac402b800a15fa013c00501f10096002820a803f001406a4019800a0c9a00bc0050651004e0028094801b00140e0400b800a01a2004c013000b00240028017001603c400a81e501ed002e00b800900f6002c00a8183003e04641d08ccf0702028c0db820d04a600dc67e8193005633b2005c0190016003400f8170801b00240808029004201f434d8baf003200942f8800b0019009600c800b040a007c01480090202008403e869b175e001401b8563019e1d446b88135136a039200fc029001204040108ee300f90066004807b02fe00a400481010042005c0d6807d0d362ebc03d8ccf0be201da00bc00900f600142a580a1002e007c00c80f6803f0d8c337800504ce0f84667839d004e08341298381005a3464047895303ea3a6200cc009002e333c03d80a10052008400f8170802f152c00b809b001201ec05082370032009c213820d04a60f443c08083004a04741154025870a0834129800900f600141d0823f1ac9005e004854b003201ec0508237084e00a40108517002e02d4115401f8a2e005e080814a8017333c0058015001200a42b1817880170794004cd6900160024019400b802e1bc400540178012005c6b48199046614442bc818f074600140c8802902ae04142b887110e1a1c943558f39098a314c10c400b805200246b4823301720d7c01f832d074600140c8800b041a094c01b83d116f2071466180ff099a327401180d701520744057801f1a5e1a4c032800f01760594797401f8052002400b8d6901ae008c119835f007e08141d180050322002c1068253034208947a880610132019c3498135085204b200bcd69002d006600280da802f00240cc8511002e02e400c812d072600141b7819080330834129800b002e08bc10283a10012066400f872900ce07240128da70031007e10682530016005c117801f007a12bc2178205000a010435387d70a46360c2358129095e10bc2358a0f074204ec002896705a2032c1148bfd1c1e1052020c37f003d00f6257818b008a0fda00fc017045e0814004819900160834129801f031e017c012c1e30155007e00b80b9001206640ab8029007e00140c885710e1a1a540b64017999e002411982050ea20014005820d04a6005c00f802506c6081402a87510f0a38cc12580cd07c20c5c17e80b7041e18d2012c01f000a04b40c88029096a04dc0ab401f800a002411982050ea2005c1ce820d04a6063c00f84b715ce138c1b1803d073a002c3c2824b04760ff417e82ef0162254a00fc12d031e12940048233000a08143a88017012600747a087f4803b035c014401784b2355a004c20d000600240c78015045e002c12980170156099c1f0813c802f000c004818f0af6002c0ed87530085002600180050322002432b8015000608bc1ce819b084e0f9405a8157070a) (ReplayFast.packedGroup 3 0x3601480d71b2e1a7c34a802100020c1c055800f006a18841e18cfd0356003402d879309c200fc2228789037a07a40634035800a003c001800103ae063a019c013021e044c0ab400b8016016a018c015001d007e1b180468013006c0134005803600a40138013004a003c00a80030002195c014830f0226014c00983a1000a04ac3bc8009003d00960078013000600440ab401b8006003a009c013001d006633c80048027000c00c8015002600a4010801a803f002c3b94013803e004c1e8860f0079007e00f845d002609742e9401f87a2004c6a3803c803300a40138013002a00f400c8c29073a09741c284b5003e)) (q (ReplayFast.packedGroup 2 0xe01480070006009c0088001000e000c00a8025025a06bc0cd80d70226343c20f8163072e02e435e83630fa9001e0028031005d00060148009001e005400180290002008c00f80168003004c0148007001e0054000806d003e029a003c0291b2e1a7c35586950042003c001803301ae003405e80070015) (ReplayFast.packedGroup 1 0xa004c00180110052007400d8157031e00b40898019025600043bc8003177e00ac3ae831b10c5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24657 : (runProg 6 (evenMask 217) (s24657,get4 s24657 0) p24657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h22 h38 h52 h56 h71 h74 h80 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s24657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5081,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1182 71),Z6827,(R u71 Z1182 71),(R u71 Z1182 71)⟩,(R u108 Z2257 108),Z3174⟩,⟨⟨(R Z295 u69 69),Z5607,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1427 91),Z7008,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2404,Z3313⟩,⟨⟨(R u16 Z673 16),Z6008,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1606,Z7554,Z1606,Z1606⟩,(R u52 Z2662 52),Z3706⟩,⟨⟨(R Z930 u86 86),Z6482,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z7803 u104 104),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R (R Z2910 u104 104) u116 116),(R Z4763 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5147,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1244,(R Z6860 u104 104),Z1244,Z1244⟩,(R u37 Z2284 37),Z3199⟩,⟨⟨(R u71 Z385 71),Z5737,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1500,(R Z7312 u104 104),Z1500,Z1500⟩,Z2443,Z3376⟩,⟨⟨Z705,Z6067,Z705,Z705⟩,⟨(R Z1653 u80 80),(R Z7661 u104 104),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u101 Z2734 101),Z3799⟩,⟨⟨Z989,(R Z6570 u104 104),Z989,Z989⟩,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5191,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,Z6927,Z1329,Z1329⟩,Z2325,Z3239⟩,⟨⟨(R u10 Z484 10),(R Z5813 u56 56),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1527,Z7368,Z1527,Z1527⟩,(R u121 Z2532 121),Z3472⟩,⟨⟨Z763,Z6098,Z763,Z763⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7700,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R Z2801 u86 86),Z3868⟩,⟨⟨(R Z1038 u116 116),Z6717,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z2112 u97 97),(R u121 Z2981 121),(R Z4888 u8 8)⟩⟩,⟨⟨⟨Z165,(R Z5404 u56 56),Z165,Z165⟩,⟨(R u91 Z1385 91),Z6977,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2368,Z3274⟩,⟨⟨Z618,Z5953,Z618,Z618⟩,⟨(R u27 Z1554 27),Z7517,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2606,Z3642⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z6380,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u52 Z1837 52),Z7730,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2840,(R Z4735 u8 8)⟩,⟨⟨(R u22 (R u21 Z1103 21) 22),Z6776,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,(R u108 Z2198 108),(R u57 Z3112 57),Z4947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5112,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z1194 71),Z6833,(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R u108 Z2262 108),Z3181⟩,⟨⟨(R u71 Z331 71),(R Z5643 u56 56),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1446,(R Z7014 u104 104),Z1446,Z1446⟩,Z2424,Z3317⟩,⟨⟨(R u10 Z678 10),Z6022,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1621,(R Z7635 u104 104),Z1621,Z1621⟩,(R (R u52 Z2672 52) u56 56),Z3742⟩,⟨⟨(R Z934 u86 86),Z6498,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1941 101),(R Z7809 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2931 121),(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5154,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1249 u86 86),Z6871,(R Z1249 u86 86),(R Z1249 u86 86)⟩,(R u37 Z2291 37),Z3203⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5768,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u22 Z1505 22),(R Z7335 u104 104),(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u16 Z2450 16),Z3413⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z6077,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1657 u80 80),(R Z7666 u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2753,Z3823⟩,⟨⟨(R u52 Z1007 52),Z6590,(R u52 Z1007 52),(R u52 Z1007 52)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),(R u57 Z2950 57),(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5236,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,Z6948,Z1355,Z1355⟩,(R Z2350 u38 38),Z3252⟩,⟨⟨(R u91 Z550 91),(R Z5847 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1533,Z7385,Z1533,Z1533⟩,(R u98 Z2573 98),Z3563⟩,⟨⟨(R u71 Z768 71),Z6250,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1788,(R Z7706 u104 104),Z1788,Z1788⟩,(R Z2805 u86 86),Z3879⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),(R Z6723 u104 104),(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,(R (R Z2138 u34 34) u44 44),(R u57 (R u27 Z3012 27) 57),(R (R Z4899 u8 8) u56 56)⟩⟩,⟨⟨⟨Z174,Z5415,Z174,Z174⟩,⟨(R u91 Z1390 91),Z6983,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2376,Z3283⟩,⟨⟨(R Z643 u5 5),Z5966,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1571 27),(R Z7531 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2639,Z3651⟩,⟨⟨(R u65 Z859 65),Z6450,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z7771 u104 104),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,Z2853,(R Z4742 u8 8)⟩,⟨⟨(R u22 Z1107 22),Z6797,(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u108 Z2205 108),(R u121 Z3137 121),Z4972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5120,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1212 22),(R Z6848 u104 104),(R u22 Z1212 22),(R u22 Z1212 22)⟩,(R u108 Z2268 108),Z3188⟩,⟨⟨(R u71 Z336 71),(R Z5659 u56 56),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1476,Z7025,Z1476,Z1476⟩,Z2431,Z3351⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z6045,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1628,Z7641,Z1628,Z1628⟩,(R u37 (R u21 Z2710 21) 37),Z3747⟩,⟨⟨(R u91 Z970 91),(R Z6503 u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1961 37),(R Z7816 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2935 121),(R Z4796 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5176,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6881,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2307 101),Z3207⟩,⟨⟨(R u65 Z450 65),Z5772,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1509 22),Z7341,(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2464,Z3441⟩,⟨⟨(R Z722 u74 74),Z6082,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7677,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2780,Z3837⟩,⟨⟨Z1018,(R Z6610 u104 104),Z1018,Z1018⟩,(R u57 Z2067 57),(R u121 Z2973 121),(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z1377 27),Z6954,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2354 u38 38),Z3260⟩,⟨⟨Z560,Z5851,Z560,Z560⟩,⟨Z1542,Z7503,Z1542,Z1542⟩,Z2585,Z3574⟩,⟨⟨(R u16 Z784 16),(R Z6264 u104 104),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1813 u97 97),(R Z7711 u104 104),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z2829 u56 56),Z3891⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6729,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u108 (R u98 Z2154 98) 108),(R u121 (R u91 Z3041 91) 121),Z4905⟩⟩,⟨⟨⟨Z186,Z5587,Z186,Z186⟩,⟨(R u27 Z1395 27),Z6989,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2380,Z3297⟩,⟨⟨Z660,Z5982,Z660,Z660⟩,⟨(R u91 Z1586 91),Z7537,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2645 u116 116),Z3666⟩,⟨⟨(R u22 Z894 22),Z6459,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u101 Z1889 101),Z7782,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2857,(R Z4748 u8 8)⟩,⟨⟨(R u22 Z1112 22),Z6803,(R u22 Z1112 22),(R u22 Z1112 22)⟩,Z2222,(R u121 Z3144 121),(R Z5008 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5136,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1234,Z6854,Z1234,Z1234⟩,(R u108 Z2274 108),Z3195⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z5713 u56 56),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R Z1495 u85 85),Z7034,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2435,Z3359⟩,⟨⟨(R u16 Z687 16),Z6054,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1643,Z7655,Z1643,Z1643⟩,(R u37 (R u21 Z2719 21) 37),Z3754⟩,⟨⟨(R u91 Z979 91),Z6522,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1995 101),Z7840,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2939 121),(R Z4826 u8 8)⟩⟩,⟨⟨⟨Z88,(R Z5187 u56 56),Z88,Z88⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6921,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u101 Z2316 101),Z3211⟩,⟨⟨(R u10 Z478 10),Z5781,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u22 Z1515 22),Z7350,(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u121 Z2516 121),Z3447⟩,⟨⟨(R u16 Z731 16),Z6091,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z7685,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,Z2791,Z3859⟩,⟨⟨Z1029,(R Z6622 u104 104),Z1029,Z1029⟩,(R u121 Z2100 121),(R u121 Z2977 121),(R Z4883 u8 8)⟩⟩,⟨⟨⟨Z161,(R Z5399 u56 56),Z161,Z161⟩,⟨(R u91 Z1381 91),Z6971,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2361,Z3265⟩,⟨⟨(R u16 (R u10 Z577 10) 16),(R Z5869 u56 56),(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨Z1549,Z7509,Z1549,Z1549⟩,Z2594,Z3614⟩,⟨⟨(R u16 Z796 16),Z6368,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1818,Z7722,Z1818,Z1818⟩,Z2834,(R Z4659 u56 56)⟩,⟨⟨(R u22 (R u21 Z1099 21) 22),Z6770,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,Z2170,(R u108 Z3094 108),Z4914⟩⟩,⟨⟨⟨Z191,Z5601,Z191,Z191⟩,⟨(R u91 Z1423 91),Z7003,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2394,Z3308⟩,⟨⟨(R Z669 u69 69),Z5996,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1596 91),(R Z7543 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2655 52),Z3691⟩,⟨⟨Z918,Z6470,Z918,Z918⟩,⟨(R u101 Z1896 101),Z7789,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2894,(R Z4757 u8 8)⟩,⟨⟨Z1148,(R Z6821 u104 104),Z1148,Z1148⟩,(R u108 Z2253 108),Z3158,Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5082,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1183,Z6828,Z1183,Z1183⟩,(R u108 Z2259 108),Z3175⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z5612,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u91 Z1428 91),(R Z7010 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2406,Z3314⟩,⟨⟨(R u16 Z674 16),Z6010,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u16 Z1609 16),Z7555,(R u16 Z1609 16),(R u16 Z1609 16)⟩,(R u52 Z2663 52),Z3708⟩,⟨⟨(R Z931 u86 86),Z6484,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z7805 u104 104),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R (R Z2911 u104 104) u116 116),(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5150,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1245,(R Z6861 u104 104),Z1245,Z1245⟩,(R u37 Z2285 37),Z3200⟩,⟨⟨Z391,(R Z5747 u56 56),Z391,Z391⟩,⟨Z1501,Z7314,Z1501,Z1501⟩,(R u16 Z2444 16),Z3378⟩,⟨⟨Z706,Z6068,Z706,Z706⟩,⟨Z1654,(R Z7662 u104 104),Z1654,Z1654⟩,(R u101 Z2738 101),Z3811⟩,⟨⟨Z1001,(R Z6572 u104 104),Z1001,Z1001⟩,(R u101 (R u71 Z2000 71) 101),(R u121 Z2945 121),(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5192,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1344,Z6929,Z1344,Z1344⟩,Z2329,Z3245⟩,⟨⟨(R u10 Z485 10),(R Z5834 u56 56),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1529,(R Z7371 u104 104),Z1529,Z1529⟩,(R Z2537 u97 97),Z3475⟩,⟨⟨(R u71 Z764 71),Z6238,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1765,Z7702,Z1765,Z1765⟩,(R Z2802 u86 86),Z3873⟩,⟨⟨(R Z1039 u116 116),Z6719,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2117,(R u121 Z2982 121),(R (R Z4890 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5408 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1387 91),Z6979,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2369,Z3276⟩,⟨⟨(R Z639 u5 5),Z5954,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1559 27),Z7519,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2632,Z3644⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6382,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u108 (R u98 Z1846 98) 108),Z7731,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,Z2841,(R Z4738 u8 8)⟩,⟨⟨(R u22 (R u21 Z1104 21) 22),Z6777,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,(R u108 Z2200 108),(R u57 Z3118 57),(R Z4948 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5113,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1196 u85 85),Z6834,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 Z2263 108),Z3183⟩,⟨⟨(R u71 Z332 71),Z5645,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u21 Z1455 21),(R Z7015 u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2427,Z3319⟩,⟨⟨Z680,Z6026,Z680,Z680⟩,⟨(R u16 Z1622 16),Z7637,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R (R u52 Z2673 52) u56 56),Z3743⟩,⟨⟨(R Z935 u86 86),Z6500,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1958,(R Z7810 u104 104),Z1958,Z1958⟩,(R u121 Z2932 121),(R Z4793 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5172,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1250 u86 86),Z6875,(R Z1250 u86 86),(R Z1250 u86 86)⟩,(R u37 Z2294 37),Z3204⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z5769,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1506,Z7337,Z1506,Z1506⟩,(R u16 Z2451 16),Z3415⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z6078,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1658 u80 80),Z7673,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2758,Z3824⟩,⟨⟨(R u52 Z1008 52),Z6592,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u57 Z2952 57),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5247,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1356 u74 74),Z6950,(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R Z2351 u38 38),Z3257⟩,⟨⟨(R u91 Z554 91),(R Z5848 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1536,Z7386,Z1536,Z1536⟩,Z2574,Z3564⟩,⟨⟨(R u71 Z770 71),Z6258,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1799,(R Z7707 u104 104),Z1799,Z1799⟩,Z2806,Z3880⟩,⟨⟨(R u22 (R u21 Z1046 21) 22),Z6725,(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,(R u108 Z2144 108),(R u121 (R u91 Z3029 91) 121),(R (R Z4900 u8 8) u56 56)⟩⟩,⟨⟨⟨Z180,Z5417,Z180,Z180⟩,⟨(R u91 Z1391 91),(R Z6984 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2377,(R Z3289 u56 56)⟩,⟨⟨Z647,Z5968,Z647,Z647⟩,⟨(R u91 Z1580 91),Z7533,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2641 u116 116),Z3661⟩,⟨⟨(R u65 Z866 65),Z6452,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1879 37),(R Z7773 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2854,(R Z4743 u8 8)⟩,⟨⟨(R u22 Z1109 22),(R Z6798 u104 104),(R u22 Z1109 22),(R u22 Z1109 22)⟩,Z2207,(R u121 Z3138 121),Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5125,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6850,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u108 Z2270 108),Z3192⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z5661,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1477,Z7028,Z1477,Z1477⟩,Z2432,Z3352⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z6046,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1634,Z7642,Z1634,Z1634⟩,(R u37 Z2712 37),Z3749⟩,⟨⟨(R u91 Z971 91),(R Z6504 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1969 37),(R Z7817 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2936 121),(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5177,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6882,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u101 Z2310 101),Z3208⟩,⟨⟨(R Z455 u74 74),Z5773,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u22 Z1511 22),Z7342,(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R u108 Z2467 108),Z3443⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z6084,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u98 Z1750 98),Z7679,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2781,Z3840⟩,⟨⟨Z1021,(R Z6612 u104 104),Z1021,Z1021⟩,Z2086,(R u121 Z2974 121),(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5352,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1378 91),Z6956,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2355 u38 38),Z3262⟩,⟨⟨Z565,Z5852,Z565,Z565⟩,⟨Z1545,(R Z7504 u104 104),Z1545,Z1545⟩,(R u98 Z2586 98),Z3575⟩,⟨⟨(R u16 Z787 16),Z6286,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1814 u97 97),Z7718,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z2830 u56 56),Z4095⟩,⟨⟨(R u22 (R u21 Z1096 21) 22),Z6730,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,(R u108 Z2155 108),(R u52 Z3063 52),Z4908⟩⟩,⟨⟨⟨Z188,Z5591,Z188,Z188⟩,⟨(R u27 Z1398 27),Z6990,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2381,Z3299⟩,⟨⟨(R Z665 u69 69),Z5984,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1590 91),Z7538,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2646,Z3670⟩,⟨⟨(R u22 Z896 22),Z6460,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u101 Z1891 101),Z7784,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2858,(R Z4752 u8 8)⟩,⟨⟨(R u22 Z1113 22),Z6804,(R u22 Z1113 22),(R u22 Z1113 22)⟩,(R u108 Z2250 108),(R u121 Z3149 121),(R Z5017 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5141,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,Z6855,Z1235,Z1235⟩,(R u108 Z2275 108),Z3196⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z5734 u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1496,Z7035,Z1496,Z1496⟩,Z2437,Z3372⟩,⟨⟨(R u10 Z689 10),Z6058,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1645,Z7657,Z1645,Z1645⟩,(R u37 (R u21 Z2720 21) 37),Z3755⟩,⟨⟨(R u91 Z980 91),Z6524,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1996 101),Z7841,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2940 121),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5188 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6923,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u101 Z2317 101),Z3219⟩,⟨⟨(R u10 Z480 10),(R Z5783 u56 56),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u22 Z1517 22),Z7352,(R u22 Z1517 22),(R u22 Z1517 22)⟩,(R u121 Z2519 121),Z3463⟩,⟨⟨(R u16 Z734 16),Z6092,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z7687,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2793,Z3860⟩,⟨⟨Z1032,(R Z6624 u104 104),Z1032,Z1032⟩,(R u121 Z2102 121),(R u121 Z2978 121),(R (R Z4885 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5400,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1382 91),Z6973,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2362,Z3268⟩,⟨⟨(R u108 Z600 108),(R Z5870 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1550 u86 86),Z7510,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u52 Z2597 52),Z3615⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z6370 u104 104),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u52 Z1824 52),Z7724,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2836,Z4671⟩,⟨⟨(R u22 (R u21 Z1100 21) 22),(R Z6771 u104 104),(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,Z2181,(R u108 Z3097 108),(R Z4933 u56 56)⟩⟩,⟨⟨⟨Z247,Z5603,Z247,Z247⟩,⟨(R u91 Z1424 91),Z7004,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2398,Z3310⟩,⟨⟨(R Z670 u69 69),(R Z5998 u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1597 91),(R Z7544 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2656 52),Z3692⟩,⟨⟨Z924,Z6472,Z924,Z924⟩,⟨(R u101 Z1901 101),Z7794,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2900,(R Z4758 u8 8)⟩,⟨⟨(R u21 Z1152 21),Z6823,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 Z2254 108),Z3166,Z5076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5084 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1184 71),Z6830,(R u71 Z1184 71),(R u71 Z1184 71)⟩,(R u108 Z2260 108),Z3178⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z5633,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u91 Z1429 91),(R Z7011 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2407,Z3315⟩,⟨⟨(R u16 Z675 16),Z6012,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u16 Z1614 16),Z7559,(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u52 Z2667 52),Z3710⟩,⟨⟨(R Z932 u86 86),Z6486,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1939 101),(R Z7806 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2929 57),(R Z4765 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5151,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1246,(R Z6862 u104 104),Z1246,Z1246⟩,(R u37 Z2287 37),Z3201⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z5748 u56 56),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u22 Z1502 22),Z7317,(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u16 Z2445 16),Z3380⟩,⟨⟨Z707,(R Z6070 u104 104),Z707,Z707⟩,⟨(R Z1655 u80 80),(R Z7664 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u101 Z2740 101),Z3816⟩,⟨⟨(R u52 Z1002 52),Z6580,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R (R Z2032 u38 38) u56 56),(R u57 Z2948 57),(R Z4844 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5228,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1348,Z6930,Z1348,Z1348⟩,Z2341,Z3246⟩,⟨⟨(R u91 Z544 91),Z5842,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1530,(R Z7374 u104 104),Z1530,Z1530⟩,Z2541,Z3524⟩,⟨⟨(R u71 Z765 71),Z6246,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1786,Z7703,Z1786,Z1786⟩,(R Z2803 u86 86),Z3875⟩,⟨⟨(R Z1040 u116 116),Z6720,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u10 Z2124 10),Z2998,(R (R Z4894 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5412 u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1388 91),Z6980,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2371,Z3277⟩,⟨⟨(R Z640 u5 5),Z5955,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1565 27),Z7520,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2633,Z3645⟩,⟨⟨Z830,Z6390,Z830,Z830⟩,⟨(R u98 Z1848 98),Z7732,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2847,(R Z4739 u8 8)⟩,⟨⟨(R u22 (R u21 Z1105 21) 22),Z6794,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,(R u108 Z2201 108),(R u121 Z3132 121),Z4949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5115,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1201,Z6836,Z1201,Z1201⟩,(R u108 Z2266 108),Z3186⟩,⟨⟨(R u71 Z334 71),(R Z5649 u56 56),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u21 Z1467 21),Z7022,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2429,Z3326⟩,⟨⟨Z681,Z6038,Z681,Z681⟩,⟨(R u16 Z1623 16),Z7638,(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2700,Z3745⟩,⟨⟨(R u91 Z964 91),(R Z6501 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1959 37),(R Z7811 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2933 121),(R Z4794 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5174 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1253 u86 86),Z6876,(R Z1253 u86 86),(R Z1253 u86 86)⟩,(R u37 Z2296 37),Z3205⟩,⟨⟨(R u65 Z443 65),(R Z5770 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1507,Z7338,Z1507,Z1507⟩,(R u16 Z2455 16),Z3417⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z6079,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7675,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u22 Z2762 22),Z3833⟩,⟨⟨(R u52 Z1009 52),Z6596,(R u52 Z1009 52),(R u52 Z1009 52)⟩,(R (R Z2036 u8 8) u56 56),(R u57 Z2953 57),(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5251,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1357 u74 74),(R Z6951 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2352,Z3258⟩,⟨⟨(R u91 Z557 91),(R Z5849 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1538,Z7387,Z1538,Z1538⟩,(R u98 Z2577 98),Z3566⟩,⟨⟨(R Z773 u80 80),Z6260,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1801,(R Z7709 u104 104),Z1801,Z1801⟩,Z2824,Z3881⟩,⟨⟨(R u22 (R u21 Z1047 21) 22),Z6726,(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,(R u108 (R u98 Z2145 98) 108),(R u121 (R u91 Z3038 91) 121),(R Z4901 u8 8)⟩⟩,⟨⟨⟨Z184,(R Z5568 u56 56),Z184,Z184⟩,⟨(R u91 Z1392 91),Z6986,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2378,Z3294⟩,⟨⟨Z648,Z5974,Z648,Z648⟩,⟨(R u91 Z1584 91),Z7534,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2642 u116 116),Z3663⟩,⟨⟨(R Z878 u85 85),Z6457,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1885 37),(R Z7774 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2855,(R Z4744 u8 8)⟩,⟨⟨(R u22 Z1110 22),Z6800,(R u22 Z1110 22),(R u22 Z1110 22)⟩,Z2209,(R u121 Z3142 121),Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5127,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1232,Z6851,Z1232,Z1232⟩,(R u108 Z2272 108),Z3193⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z5689 u56 56),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1483,Z7029,Z1483,Z1483⟩,Z2433,Z3353⟩,⟨⟨(R u16 Z685 16),Z6047,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1636,(R Z7652 u104 104),Z1636,Z1636⟩,(R u37 Z2714 37),Z3750⟩,⟨⟨(R u91 Z973 91),Z6514,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1970 37),Z7834,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2937 121),(R Z4819 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5179 u56 56),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6918,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u101 Z2311 101),Z3209⟩,⟨⟨(R u10 Z472 10),(R Z5775 u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1513,(R Z7345 u104 104),Z1513,Z1513⟩,(R u108 Z2473 108),Z3445⟩,⟨⟨Z724,Z6089,Z724,Z724⟩,⟨(R u98 Z1752 98),Z7680,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2784,Z3854⟩,⟨⟨Z1026,(R Z6618 u104 104),Z1026,Z1026⟩,(R u121 Z2093 121),(R u121 Z2975 121),(R Z4863 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5375,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1379 91),Z6957,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2356,Z3263⟩,⟨⟨(R u16 (R u10 Z566 10) 16),(R Z5857 u56 56),(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨(R Z1547 u86 86),Z7506,(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R u98 Z2587 98),Z3589⟩,⟨⟨(R u16 Z789 16),Z6354,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1815 u97 97),Z7720,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2831 u56 56),Z4163⟩,⟨⟨(R u22 (R u21 Z1097 21) 22),Z6765,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,(R u108 (R u98 Z2157 98) 108),(R Z3075 u44 44),Z4909⟩⟩,⟨⟨⟨Z189,Z5596,Z189,Z189⟩,⟨(R u91 Z1421 91),Z6991,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2382,Z3301⟩,⟨⟨(R Z666 u69 69),Z5986,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1591 91),(R Z7540 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2649 52),Z3689⟩,⟨⟨(R u22 Z901 22),(R Z6462 u104 104),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u101 Z1892 101),Z7785,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2887,(R Z4755 u8 8)⟩,⟨⟨(R u22 Z1114 22),Z6818,(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u108 Z2251 108),(R u121 Z3150 121),(R Z5038 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5145,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1236,(R Z6857 u104 104),Z1236,Z1236⟩,Z2276,Z3197⟩,⟨⟨(R u71 Z380 71),Z5735,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R Z1498 u85 85),Z7308,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2438,Z3373⟩,⟨⟨(R u10 Z690 10),Z6065,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1647,Z7658,Z1647,Z1647⟩,(R u101 Z2729 101),Z3756⟩,⟨⟨(R u91 Z982 91),Z6530,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z7842,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u121 Z2941 121),(R Z4828 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5189 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R Z6924 u104 104),Z1307,Z1307⟩,(R u101 Z2320 101),Z3233⟩,⟨⟨(R u10 Z481 10),(R Z5785 u56 56),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u22 Z1518 22),(R Z7362 u104 104),(R u22 Z1518 22),(R u22 Z1518 22)⟩,(R u121 Z2525 121),Z3469⟩,⟨⟨(R Z750 u7 7),Z6094,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z7697 u104 104),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2796,Z3861⟩,⟨⟨Z1036,(R Z6626 u104 104),Z1036,Z1036⟩,(R u121 Z2106 121),(R u121 Z2979 121),(R Z4886 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5401,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1383 91),(R Z6974 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2365,Z3270⟩,⟨⟨(R u108 Z611 108),(R Z5871 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1551 u86 86),Z7513,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u52 Z2600 52),Z3619⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z6372 u104 104),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1825,Z7725,Z1825,Z1825⟩,Z2837,(R Z4733 u8 8)⟩,⟨⟨(R u22 (R u21 Z1101 21) 22),Z6773,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,Z2188,(R Z3100 u116 116),Z4938⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z5604 u56 56),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1425 91),Z7006,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2401,Z3311⟩,⟨⟨Z671,(R Z6000 u104 104),Z671,Z671⟩,⟨(R u91 Z1598 91),(R Z7545 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2657 52),Z3694⟩,⟨⟨Z925,Z6474,Z925,Z925⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z7795,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R (R Z2906 u104 104) u116 116),(R Z4761 u8 8)⟩,⟨⟨(R u71 Z1180 71),Z6824,(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R u108 Z2255 108),Z3172,Z5077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5085,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z1193 71),(R Z6831 u104 104),(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R u108 Z2261 108),Z3180⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z5634 u56 56),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u91 Z1430 91),(R Z7013 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2418,Z3316⟩,⟨⟨(R u10 Z676 10),Z6018,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u16 Z1620 16),Z7634,(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R (R u52 Z2670 52) u56 56),Z3713⟩,⟨⟨Z933,Z6490,Z933,Z933⟩,⟨(R u101 Z1940 101),(R Z7807 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2930 121),(R Z4789 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z5153 u56 56),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1247,Z6869,Z1247,Z1247⟩,(R u37 Z2290 37),Z3202⟩,⟨⟨Z406,(R Z5749 u56 56),Z406,Z406⟩,⟨Z1504,Z7334,Z1504,Z1504⟩,Z2449,Z3412⟩,⟨⟨Z717,(R Z6072 u104 104),Z717,Z717⟩,⟨(R Z1656 u80 80),(R Z7665 u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2748 u85 85),Z3818⟩,⟨⟨(R u52 Z1005 52),Z6584,(R u52 Z1005 52),(R u52 Z1005 52)⟩,(R (R Z2033 u8 8) u38 38),(R u57 Z2949 57),(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5235,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1351,Z6947,Z1351,Z1351⟩,Z2345,Z3251⟩,⟨⟨(R u91 Z546 91),(R Z5843 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1532,(R Z7375 u104 104),Z1532,Z1532⟩,(R u52 Z2554 52),Z3550⟩,⟨⟨Z766,Z6248,Z766,Z766⟩,⟨Z1787,Z7704,Z1787,Z1787⟩,(R Z2804 u86 86),Z3876⟩,⟨⟨(R Z1041 u116 116),Z6722,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u10 Z2136 10),(R u57 (R u27 Z3003 27) 57),(R (R Z4898 u8 8) u56 56)⟩⟩,⟨⟨⟨Z173,(R Z5414 u56 56),Z173,Z173⟩,⟨(R u91 Z1389 91),Z6981,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2374,Z3280⟩,⟨⟨(R Z642 u5 5),Z5956,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1566 27),Z7521,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2636,Z3649⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6396,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u108 Z1853 108),(R Z7770 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2850,(R Z4741 u8 8)⟩,⟨⟨(R u22 Z1106 22),Z6795,(R u22 Z1106 22),(R u22 Z1106 22)⟩,(R u108 Z2203 108),(R u121 Z3136 121),Z4951⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5116,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u22 Z1203 22),Z6838,(R u22 Z1203 22),(R u22 Z1203 22)⟩,(R u108 Z2267 108),Z3187⟩,⟨⟨(R u71 Z335 71),Z5656,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1470,Z7024,Z1470,Z1470⟩,Z2430,Z3341⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z6040,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u16 Z1626 16),Z7640,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u37 Z2703 37),Z3746⟩,⟨⟨(R u91 Z967 91),(R Z6502 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1960 37),(R Z7815 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2934 121),(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5175,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z6877,Z1254,Z1254⟩,(R u101 Z2304 101),Z3206⟩,⟨⟨(R u65 Z447 65),Z5771,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1508 22),Z7340,(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u108 Z2462 108),Z3420⟩,⟨⟨(R Z721 u80 80),Z6080,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7676,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2774 u38 38) u56 56),Z3835⟩,⟨⟨Z1016,(R Z6606 u104 104),Z1016,Z1016⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R u57 Z2956 57),(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5309 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1358 u74 74),Z6953,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R Z2353 u38 38),Z3259⟩,⟨⟨(R u91 Z558 91),Z5850,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1539,Z7501,Z1539,Z1539⟩,(R u98 Z2584 98),Z3572⟩,⟨⟨(R u16 Z780 16),(R Z6262 u104 104),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1812 u97 97),(R Z7710 u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2827 u56 56),Z3883⟩,⟨⟨(R u22 (R u21 Z1051 21) 22),Z6728,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,(R u98 Z2148 98),(R u121 (R u91 Z3040 91) 121),(R Z4903 u8 8)⟩⟩,⟨⟨⟨Z185,(R Z5583 u56 56),Z185,Z185⟩,⟨(R u91 Z1393 91),Z6987,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2379,Z3295⟩,⟨⟨Z657,Z5976,Z657,Z657⟩,⟨(R u91 Z1585 91),Z7536,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2644 u116 116),Z3665⟩,⟨⟨Z883,Z6458,Z883,Z883⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7775 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2856,(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R u22 Z1111 22),Z6801,(R u22 Z1111 22),(R u22 Z1111 22)⟩,Z2211,(R u121 Z3143 121),Z4995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5131,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1233,Z6853,Z1233,Z1233⟩,(R u108 Z2273 108),Z3194⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z5704 u56 56),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R Z1494 u85 85),Z7030,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2434,Z3355⟩,⟨⟨(R u16 Z686 16),Z6048,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1641,Z7654,Z1641,Z1641⟩,(R u37 (R u21 Z2716 21) 37),Z3752⟩,⟨⟨(R u91 Z977 91),Z6516,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z7836,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2938 121),(R (R Z4822 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5180,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6920,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u101 Z2313 101),Z3210⟩,⟨⟨(R u10 Z475 10),(R Z5779 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u22 Z1514 22),Z7347,(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R (R Z2485 u80 80) u104 104),Z3446⟩,⟨⟨(R u16 Z728 16),Z6090,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u98 Z1754 98),Z7681,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2790,Z3858⟩,⟨⟨Z1027,(R Z6620 u104 104),Z1027,Z1027⟩,(R u121 Z2096 121),(R u121 Z2976 121),(R (R Z4864 u8 8) u56 56)⟩⟩,⟨⟨⟨Z141,(R Z5378 u56 56),Z141,Z141⟩,⟨(R u91 Z1380 91),Z6958,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2358,Z3264⟩,⟨⟨(R u16 (R u10 Z576 10) 16),(R Z5863 u56 56),(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R Z1548 u86 86),Z7507,(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R Z2589 u116 116),Z3613⟩,⟨⟨(R u16 Z793 16),Z6366,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1817 u97 97),Z7721,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2833,(R Z4575 u56 56)⟩,⟨⟨(R u22 (R u21 Z1098 21) 22),Z6767,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,(R u98 Z2160 98),(R u108 Z3090 108),Z4911⟩⟩,⟨⟨⟨Z190,Z5600,Z190,Z190⟩,⟨(R u91 Z1422 91),(R Z7001 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2389,Z3303⟩,⟨⟨(R Z668 u69 69),Z5994,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1592 91),(R Z7541 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2651 52),Z3690⟩,⟨⟨Z913,(R Z6464 u104 104),Z913,Z913⟩,⟨(R u101 Z1895 101),Z7788,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2889,(R Z4756 u8 8)⟩,⟨⟨(R u22 Z1115 22),Z6820,(R u22 Z1115 22),(R u22 Z1115 22)⟩,(R u108 Z2252 108),Z3155,(R Z5053 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5146,Z35,Z35⟩,⟨Z1237,(R Z6858 u104 104),Z1237,Z1237⟩,(R u37 Z2278 37),Z3198⟩,⟨⟨(R u71 Z382 71),Z5736,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R Z1499 u85 85),Z7311,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u16 Z2439 16),Z3375⟩,⟨⟨Z691,Z6066,Z691,Z691⟩,⟨Z1650,Z7659,Z1650,Z1650⟩,(R u101 Z2732 101),Z3763⟩,⟨⟨Z985,Z6532,Z985,Z985⟩,⟨(R u101 Z1998 101),Z7846,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2942 121),(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5190,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u10 Z1324 10),Z6926,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u101 Z2322 101),Z3234⟩,⟨⟨(R u10 Z482 10),(R Z5798 u56 56),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u22 Z1520 22),Z7367,(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u121 Z2529 121),Z3470⟩,⟨⟨(R u71 Z761 71),Z6096,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7699,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2800,Z3866⟩,⟨⟨(R Z1037 u116 116),Z6715,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u121 Z2109 121),(R u121 Z2980 121),(R Z4887 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5402,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1384 91),Z6976,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2366,Z3271⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5907,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R Z1552 u86 86),(R Z7514 u104 104),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u52 Z2604 52),Z3620⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z6378,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u52 Z1828 52),Z7726,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2839,(R Z4734 u8 8)⟩,⟨⟨(R u22 (R u21 Z1102 21) 22),Z6774,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,(R u108 Z2197 108),(R u57 Z3106 57),Z4941⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),Z5606,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u91 Z1426 91),Z7007,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2403,Z3312⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z6006,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1603,Z7552,Z1603,Z1603⟩,(R u52 Z2661 52),Z3696⟩,⟨⟨Z929,Z6476,Z929,Z929⟩,⟨(R u101 (R u98 Z1936 98) 101),Z7796,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R (R Z2908 u104 104) u116 116),(R Z4762 u8 8)⟩,⟨⟨Z1181,Z6826,Z1181,Z1181⟩,(R u108 Z2256 108),Z3173,Z5078⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24657 ok24657)
