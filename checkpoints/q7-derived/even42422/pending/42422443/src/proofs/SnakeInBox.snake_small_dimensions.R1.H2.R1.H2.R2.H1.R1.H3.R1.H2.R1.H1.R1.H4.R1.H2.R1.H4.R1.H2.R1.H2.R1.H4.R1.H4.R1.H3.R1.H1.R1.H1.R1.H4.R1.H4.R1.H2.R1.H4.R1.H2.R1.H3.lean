import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s33417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506547) (lf 57349) (lf 57349)) (node (lf 35736342749213) (lf 8264852999531353325596) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026797) (lf 5903651732698609958920) (lf 35738222026797) (lf 35738222026797)) (lf 1892551)) (node (node (lf 92919001325703) (lf 107212853280796) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412526040113757855906) (lf 864786790799114286) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 5903651735997144842254) (lf 35738221944865) (lf 35738221944865)) (lf 16443416757)) (node (node (lf 6493974569610265067656) (lf 107214464286772) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12684992653) (lf 891811141905858572) (lf 12684992653) (lf 12684992653)) (node (lf 1695949) (lf 7231916400593078714404) (lf 1695949) (lf 1695949)) (lf 3195149)) (node (node (lf 120409073885339) (lf 774706006990356510) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466531) (lf 936836691409895456) (lf 1466531) (lf 1466531)) (lf 15101239449) (lf 3350935))) (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 106113677910169) (lf 783712104586002460) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899919622172) (lf 7305649318299359805448) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 7181475885)) (node (node (lf 1206988891270258698) (lf 1026927928028200990) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 26940786663461) (lf 1035933474257174592) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559217) (lf 7305649321597894688782) (lf 12953559217) (lf 12953559217)) (lf 8255266875)) (node (node (lf 5704458259) (lf 1135014321366990912) (lf 5704458259) (lf 5704458259)) (node (lf 105015240155279) (lf 882783600276701198) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302181903) (lf 7674728343549600366652) (lf 5302181903) (lf 5302181903)) (lf 3490073)) (node (node (lf 1946378253) (lf 95667176210478) (lf 1946378253) (lf 1946378253)) (node (lf 516135) (lf 1112492473865175088) (lf 516135) (lf 516135)) (lf 191323345518620) (lf 3539273))) (node (node (node (lf 9463472261) (lf 117660831580246) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671624741008) (lf 9371720695450234617886) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139101174472861) (lf 6936615359831718608908) (lf 139101174472861) (lf 139101174472861)) (lf 7583965233)) (node (node (lf 9961593097067773902854) (lf 1144021519011135528) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879653541) (lf 1112466082901360648) (lf 11879653541) (lf 11879653541)) (node (lf 55531042054213) (lf 7305631313796454940698) (lf 55531042054213) (lf 55531042054213)) (lf 1720444884832141374)) (node (node (lf 10268893331) (lf 1135023667417153620) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446959) (lf 846775146571595802) (lf 62126769446959) (lf 62126769446959)) (lf 1008921229322190992) (lf 3260709)) (node (node (lf 846764701413228684) (lf 138548129792072) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515577) (lf 936852088599216188) (lf 1515577) (lf 1515577)) (lf 794657) (lf 3539287))) (node (node (node (lf 10134560903) (lf 878307490654584856) (lf 10134560903) (lf 10134560903)) (node (lf 55528894341157) (lf 1008898683024703528) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 7674566187574735667212) (lf 8523341855) (lf 8523341855)) (lf 1859763)) (node (node (lf 88520417992841) (lf 878300895061114926) (lf 88520417992841) (lf 88520417992841)) (node (lf 1417261) (lf 891787500996575240) (lf 1417261) (lf 1417261)) (node (lf 1035945575865442498) (lf 6493992592248802672672) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 3195139)) (node (node (lf 88520954929289) (lf 1008889889079164952) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318390276241) (lf 792721503333777440) (lf 97318390276241) (lf 97318390276241)) (lf 7852433477) (lf 3473717)) (node (node (lf 2080563215) (lf 9664659568) (lf 2080563215) (lf 2080563215)) (node (lf 864792845361676440) (lf 5682227753418909384712) (lf 864792845361676440) (lf 864792845361676440)) (lf 6778806341) (lf 3408231)))) (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (node (lf 53330676293663) (lf 7084306414808068325404) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064504349) (lf 7231817306008113594376) (lf 33539064504349) (lf 33539064504349)) (lf 15504023721)) (node (node (lf 6198790635083801870468) (lf 1026927927893983260) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113757855876) (lf 864790089333997620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806208975238779502624) (lf 7231817309306648477710) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 974935)) (node (node (lf 7674638256168252850312) (lf 954870335869190202) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915460010125) (lf 936847138179645452) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794255) (lf 7305757420083579682852) (lf 1794255) (lf 1794255)) (lf 3326221)) (node (node (lf 981886983952629915) (lf 86871083188254) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639461) (lf 792723702357032996) (lf 3825639461) (lf 3825639461)) (lf 14363033752) (lf 3547567))) (node (node (node (lf 1597603) (lf 107212853870620) (lf 1597603) (lf 1597603)) (node (lf 88521223381137) (lf 864776895194464284) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557187757) (lf 7305703361494888349704) (lf 106115557187757) (lf 106115557187757)) (lf 8389533741)) (node (node (lf 112710479126669) (lf 878296496611885096) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786647049) (lf 1008922871206674504) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953526433) (lf 7305703364793423233038) (lf 12953526433) (lf 12953526433)) (lf 17114816731)) (node (node (lf 5704687641) (lf 123158389325896) (lf 5704687641) (lf 5704687641)) (node (lf 1433767) (lf 936826793187762190) (lf 1433767) (lf 1433767)) (lf 14027448463) (lf 3277083)) (node (node (lf 270365) (lf 1008905282241953844) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 891811144321777712) (lf 1564857) (lf 1564857)) (lf 6510272543) (lf 3342667))) (node (node (node (lf 13221601413) (lf 126456924602470) (lf 13221601413) (lf 13221601413)) (node (lf 6644080675) (lf 86868935376926) (lf 6644080675) (lf 6644080675)) (node (lf 139100905906333) (lf 5903651734897633214476) (lf 139100905906333) (lf 139100905906333)) (lf 1007699)) (node (node (lf 87420906365063) (lf 864785690951942188) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716705222793) (lf 806232303356608520) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940565910645915652) (lf 7305649328194964455450) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 17114816703)) (node (node (lf 10671546515) (lf 123158389456992) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446953) (lf 882790197346467866) (lf 62126769446953) (lf 62126769446953)) (lf 123159329734800) (lf 3457321)) (node (node (lf 103364831715468) (lf 1008923973939626070) (lf 103364831715468) (lf 103364831715468)) (node (lf 4362543145) (lf 891820490371940420) (lf 4362543145) (lf 4362543145)) (lf 15101206689) (lf 3277149))) (node (node (node (lf 11208351879) (lf 1026927927625547800) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 810742495758942252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 7305649320498383061004) (lf 17114341567) (lf 17114341567)) (lf 8389599349)) (node (node (lf 114909770817679) (lf 963877534318641198) (lf 114909770817679) (lf 114909770817679)) (node (lf 33538393350157) (lf 806222408020246540) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466157489704943750) (lf 7674584212968361459744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3326211)) (node (node (lf 10805780617) (lf 783712106733486108) (lf 10805780617) (lf 10805780617)) (node (lf 864788446912544936) (lf 846764698862321696) (lf 864788446912544936) (lf 864788446912544936)) (lf 14295916741) (lf 3424567)) (node (node (lf 88521357582479) (lf 8264843990133075312664) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 6936606350433440595976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15369789637) (lf 3195245)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 10625612834976808796184) (lf 6641602571436743295004) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977629) (lf 6493974564656153624584) (lf 35738221977629) (lf 35738221977629)) (lf 1884328)) (node (node (lf 756688309946753158) (lf 1144021518205829148) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 6912532515) (lf 8412670159695316156468) (lf 6912532515) (lf 6912532515)) (node (lf 12953575613) (lf 6493974567954688507918) (lf 12953575613) (lf 12953575613)) (lf 206716307161204)) (node (node (lf 679955) (lf 1144021520219095098) (lf 679955) (lf 679955)) (node (lf 34637904994319) (lf 1112477078420455438) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432077) (lf 7674737337554715590692) (lf 14027432077) (lf 14027432077)) (lf 3260687)) (node (node (lf 2214830107) (lf 864783497096069160) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447589) (lf 1112496871106445348) (lf 103916265447589) (lf 103916265447589)) (lf 16846119067) (lf 3260741))) (node (node (node (lf 2483101701) (lf 107213927612460) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454621) (lf 85769423749148) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399599773) (lf 7674692286165279014920) (lf 103916399599773) (lf 103916399599773)) (lf 1639378441198141484)) (node (node (lf 774704907479523460) (lf 864783491928686632) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 10920724719606218145800) (lf 138546787516488) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 581699) (lf 7674692289463813898254) (lf 581699) (lf 581699)) (lf 2072701)) (node (node (lf 10182981059645553180690) (lf 13087146056) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11745419407) (lf 720660606197432346) (lf 11745419407) (lf 11745419407)) (lf 1712209) (lf 3211553)) (node (node (lf 4093878285) (lf 1008908580776837178) (lf 4093878285) (lf 4093878285)) (node (lf 1466535) (lf 936847140595564592) (lf 1466535) (lf 1466535)) (lf 8523538463) (lf 3260753))) (node (node (node (lf 1006706695) (lf 13087408248) (lf 1006706695) (lf 1006706695)) (node (lf 15235063971) (lf 7084360464600666636328) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 7231817308207136849932) (lf 4362592303) (lf 4362592303)) (lf 2007267)) (node (node (lf 927828394321764486) (lf 963877534184423468) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 6789194545579406164104) (lf 806241099449761800) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1026937276495052932) (lf 7305703371390492999706) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16980385985)) (node (node (lf 14429642887) (lf 1135032463510175844) (lf 14429642887) (lf 14429642887)) (node (lf 11216124835161333661736) (lf 936833390257528858) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 14430150867) (lf 3440943)) (node (node (lf 18144022421519) (lf 1035951069262037088) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639529) (lf 936856486645727300) (lf 8120639529) (lf 8120639529)) (lf 6913040483) (lf 3211615))) (node (node (node (lf 7305658333200028598407) (lf 1144021517937393688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 9297996777246626889772) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 7305703363693911605260) (lf 12819226783) (lf 12819226783)) (lf 8389566565)) (node (node (lf 114908697043081) (lf 1135014320159031342) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094009381) (lf 1112477078286237708) (lf 4094009381) (lf 4094009381)) (node (lf 44535120437257) (lf 7674638256163890004000) (lf 44535120437257) (lf 44535120437257)) (lf 3383707)) (node (node (lf 1269787) (lf 85771571232796) (lf 1269787) (lf 1269787)) (node (lf 864788446778294416) (lf 882793495881351200) (lf 864788446778294416) (lf 864788446778294416)) (lf 5839151175) (lf 3359035)) (node (node (lf 7010483411371519295630) (lf 8412471985918548705304) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16845873339) (lf 5682236760618164142088) (lf 16845873339) (lf 16845873339)) (lf 16443547813) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 774704905331245084) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570810925) (lf 7674566185375712411656) (lf 68723570810925) (lf 68723570810925)) (lf 7584178277)) (node (node (lf 221195) (lf 878307491057238046) (lf 221195) (lf 221195)) (node (lf 11745419399) (lf 102262098165818) (lf 11745419399) (lf 11745419399)) (node (lf 106115557171377) (lf 7674566188674247294990) (lf 106115557171377) (lf 106115557171377)) (lf 8523849851)) (node (node (lf 14161207443) (lf 1008913531800387648) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 846775145766289422) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 7305793455477668479024) (lf 5436465223) (lf 5436465223)) (lf 3195157)) (node (node (lf 1946378253) (lf 1008900884195442732) (lf 1946378253) (lf 1946378253)) (node (lf 1098981675520925874) (lf 1112503468176310308) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 8389402653) (lf 3211591))) (node (node (node (lf 4630618117) (lf 105562780491840) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454609) (lf 756691603649003550) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557138589) (lf 5682236762817187397644) (lf 106115557138589) (lf 106115557138589)) (lf 17047535790)) (node (node (lf 918828892453707908) (lf 1008913530189774888) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121824393) (lf 98418102820912) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 6051252716781923729434) (lf 1630403) (lf 1630403)) (lf 16980598973)) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 35737416622125) (lf 738675004706947098) (lf 35737416622125) (lf 35737416622125)) (lf 1513271052884099144) (lf 3457315)) (node (node (lf 88521223397517) (lf 105562780860480) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023615) (lf 1112496872717058108) (lf 2023615) (lf 2023615)) (lf 12913288357932064948254) (lf 3342675))) (node (node (node (lf 1543626759) (lf 878288798956634136) (lf 1543626759) (lf 1543626759)) (node (lf 29139809902627) (lf 1008898681950765096) (lf 29139809902627) (lf 29139809902627)) (node (lf 4228341791) (lf 6493974566855176880140) (lf 4228341791) (lf 4228341791)) (lf 2056419)) (node (node (lf 79724190736521) (lf 107213927350316) (lf 79724190736521) (lf 79724190736521)) (node (lf 11678351522) (lf 882803942382665736) (lf 11678351522) (lf 11678351522)) (node (lf 98531217821735768226848834) (lf 7674692296060883664922) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 139654889996480)) (node (node (lf 2214797321) (lf 138551552344184) (lf 2214797321) (lf 2214797321)) (node (lf 106114751783081) (lf 806234503990509600) (lf 106114751783081) (lf 106114751783081)) (lf 8043744303020015894674) (lf 3244337)) (node (node (lf 17044242358287) (lf 1144037460319125600) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416622745) (lf 936857586157355078) (lf 12416622745) (lf 12416622745)) (lf 15504023779) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 878297595318222876) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125905424130181) (lf 1008900882047959084) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356260913) (lf 7674692288364302270476) (lf 35738356260913) (lf 35738356260913)) (lf 16980549845)) (node (node (lf 97317584773257) (lf 954870335466537012) (lf 97317584773257) (lf 97317584773257)) (node (lf 12685025453) (lf 1112485874379390988) (lf 12685025453) (lf 12685025453)) (node (lf 876623) (lf 7305793446681575456800) (lf 876623) (lf 876623)) (lf 3260681)) (node (node (lf 10404224881745549475850) (lf 85771571560476) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 417827) (lf 891800695136108576) (lf 417827) (lf 417827)) (lf 1108003719927611542) (lf 3195197)) (node (node (lf 855771900802154638) (lf 864774696171208728) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16845856923) (lf 6936615357632695353352) (lf 16845856923) (lf 16845856923)) (lf 1892455) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3539315) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 8412426952121298173980) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738222026781) (lf 6051225685288554807304) (lf 35738222026781) (lf 35738222026781)) (lf 1892519)) (node (node (lf 84122371432581) (lf 954870333855924252) (lf 84122371432581) (lf 84122371432581)) (node (lf 8412490009117514285188) (lf 95665028399150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35737953509409) (lf 6051225688587089690638) (lf 35737953509409) (lf 35737953509409)) (lf 991351)) (node (node (lf 7674566190327676371080) (lf 1135014320561684532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103915728511141) (lf 891789700019830796) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679555) (lf 7305703376888051138596) (lf 1679555) (lf 1679555)) (lf 3244301)) (node (node (lf 120409073901723) (lf 810734804009386014) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466515) (lf 1112503467907874848) (lf 1466515) (lf 1466515)) (lf 15034138836) (lf 3375425))) (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 810733699665920028) (lf 123705863954585) (lf 123705863954585)) (node (lf 95509714816837451367415836) (lf 7674584199774221926408) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8389484589)) (node (node (lf 9887652997285959254020) (lf 107212987826206) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 22542605918217) (lf 105560633049152) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559201) (lf 7674584203072756809742) (lf 12953559201) (lf 12953559201)) (lf 17114833147)) (node (node (lf 3557007379) (lf 1144021520621748288) (lf 3557007379) (lf 3557007379)) (node (lf 12819243183) (lf 1112496869630050318) (lf 12819243183) (lf 12819243183)) (node (lf 647183) (lf 7674737350748855124028) (lf 647183) (lf 647183)) (lf 3162395)) (node (node (lf 4093878299) (lf 864790094165835828) (lf 4093878299) (lf 4093878299)) (node (lf 516119) (lf 882803945067020336) (lf 516119) (lf 516119)) (lf 191323345420316) (lf 3162443))) (node (node (node (lf 11074084997) (lf 123158389719136) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671490523280) (lf 810734799177547806) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103915996946589) (lf 7231763265011608305676) (lf 103915996946589) (lf 103915996946589)) (lf 202317723467824)) (node (node (lf 9961593105863866925062) (lf 810742495423397932) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716168319113) (lf 806222407751811080) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940565910847266882) (lf 7674566195271317061658) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 2089211)) (node (node (lf 10671562903) (lf 1144030866671910996) (lf 10671562903) (lf 10671562903)) (node (lf 35737416605737) (lf 1112492472388780058) (lf 35737416605737) (lf 35737416605737)) (lf 114912791199888) (lf 3309861)) (node (node (lf 87971467575436) (lf 1008922874427998292) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362543157) (lf 936852084572684348) (lf 4362543157) (lf 4362543157)) (lf 6510223393) (lf 3178845))) (node (node (node (lf 11208302727) (lf 107212584845336) (lf 11208302727) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 783720897994670124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 6493992581253686394892) (lf 12953575611) (lf 12953575611)) (lf 1728691)) (node (node (lf 97316511015049) (lf 878307492130979886) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538393350181) (lf 1112497968739041288) (lf 33538393350181) (lf 33538393350181)) (node (lf 963883583311200390) (lf 6936714450018637217824) (lf 963883583311200390) (lf 963883583311200390)) (lf 3227907)) (node (node (lf 10805780631) (lf 711654512695427100) (lf 10805780631) (lf 10805780631)) (node (lf 106114751766673) (lf 1112485875721568288) (lf 106114751766673) (lf 106114751766673)) (lf 696389) (lf 3522869)) (node (node (lf 4228112399) (lf 138548129792112) (lf 4228112399) (lf 4228112399)) (node (lf 1531963) (lf 5903588682303826657288) (lf 1531963) (lf 1531963)) (lf 7852564549) (lf 3457383)))) (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 35736342732825) (lf 756690504137375772) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860085) (lf 7305604282303086018568) (lf 68723570860085) (lf 68723570860085)) (lf 1884388)) (node (node (lf 684626317392527492) (lf 107212853608476) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368103) (lf 8412580087702768582708) (lf 1368103) (lf 1368103)) (node (lf 11806208975238511067168) (lf 7305604285601620901902) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 2089207)) (node (node (lf 7674638256168252833928) (lf 1026927929907249210) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846773498580074636) (lf 936825696293617676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794243) (lf 7674692301558441803812) (lf 1794243) (lf 1794243)) (lf 3162383)) (node (node (lf 981886983818403986) (lf 1144001176435408926) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094074917) (lf 1112485875990003748) (lf 4094074917) (lf 4094074917)) (lf 15034138776) (lf 3178821))) (node (node (node (lf 873787397950718084) (lf 107212988088350) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677893785) (lf 8412580074508629049372) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187741) (lf 7674638242969750470664) (lf 106115557187741) (lf 106115557187741)) (lf 8389435437)) (node (node (lf 112711552868493) (lf 878297596123529256) (lf 112711552868493) (lf 112711552868493)) (node (lf 31338833158153) (lf 116555749425224) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953460897) (lf 7674638246268285353998) (lf 12953460897) (lf 12953460897)) (lf 17114816699)) (node (node (lf 5704687645) (lf 125357412614216) (lf 5704687645) (lf 5704687645)) (node (lf 12819226767) (lf 936847138313863182) (lf 12819226767) (lf 12819226767)) (lf 1695943) (lf 3293467)) (node (node (lf 33537319477261) (lf 1026919680751468596) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515671) (lf 891809491229130800) (lf 1515671) (lf 1515671)) (lf 8523620431) (lf 3178833))) (node (node (node (lf 13221798021) (lf 9664593931) (lf 13221798021) (lf 13221798021)) (node (lf 10699552943005363372067) (lf 7084324435803647606824) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9298023808194401697964) (lf 6051225687487578062860) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 111830139851395718072385586)) (node (node (lf 96216999387271) (lf 878307491996762156) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416589993) (lf 1112477078017802248) (lf 12416589993) (lf 12416589993)) (node (lf 1026937276964839618) (lf 7674584209669826576410) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 17114833121)) (node (node (lf 14429642899) (lf 1135030264486920288) (lf 14429642899) (lf 14429642899)) (node (lf 11215908654132681343016) (lf 1112496870435356698) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1728595) (lf 3522857)) (node (node (lf 1302559) (lf 117657408766038) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 891820486345408580) (lf 4362543129) (lf 4362543129)) (lf 1843361) (lf 3293533))) (node (node (node (lf 13355835527) (lf 107212585173016) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044227608580) (lf 8264952087519248678956) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325103) (lf 7674584201973245181964) (lf 12819325103) (lf 12819325103)) (lf 8121131109)) (node (node (lf 114910844559503) (lf 1026927929101942830) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094042157) (lf 1112467182681440268) (lf 4094042157) (lf 4094042157)) (node (lf 44535120453701) (lf 6936768493214165762080) (lf 44535120453701) (lf 44535120453701)) (lf 3416479)) (node (node (lf 12416458905) (lf 810733704497758236) (lf 12416458905) (lf 12416458905)) (node (lf 797232803100295312) (lf 1112492472791433248) (lf 797232803100295312) (lf 797232803100295312)) (lf 16443416773) (lf 3473719)) (node (node (lf 105014166282383) (lf 6346391613663047041048) (lf 105014166282383) (lf 105014166282383)) (node (lf 11585104750433446281242) (lf 7231754255613330292744) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 15369789605) (lf 3244397)))) (node (node (node (node (lf 548899) (lf 3539321) (lf 548899) (lf 548899)) (node (lf 10625756950164884652056) (lf 7084324429206577840156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311925) (lf 6936696422425988169736) (lf 68723839311925) (lf 68723839311925)) (lf 1867944)) (node (node (lf 756688309946753156) (lf 774706001822973982) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 6912598055) (lf 1008905280094470196) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 6936696425724523053070) (lf 106115691323553) (lf 106115691323553)) (lf 1693419988264583224)) (node (node (lf 1812127763) (lf 107215269199936) (lf 1812127763) (lf 1812127763)) (node (lf 1360121175547961382) (lf 806234502782550030) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 13758931085) (lf 7231970450385677025328) (lf 13758931085) (lf 13758931085)) (lf 3293455)) (node (node (lf 18143888236557) (lf 810742500590780460) (lf 18143888236557) (lf 18143888236557)) (node (lf 134702591025317) (lf 891811143516471332) (lf 134702591025317) (lf 134702591025317)) (lf 137453652033690) (lf 3293509))) (node (node (node (lf 4630585349) (lf 107214061830190) (lf 4630585349) (lf 4630585349)) (node (lf 106113677861009) (lf 1008892085954936860) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100906021037) (lf 7305793433487435923464) (lf 139100906021037) (lf 139100906021037)) (lf 1639378441600794668)) (node (node (lf 918820095555379332) (lf 878307491728326696) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121824421) (lf 1026937270790029396) (lf 97318121824421) (lf 97318121824421)) (node (lf 680003) (lf 7305793436785970806798) (lf 680003) (lf 680003)) (lf 1024123)) (node (node (lf 10182981059645284696068) (lf 13087211592) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 12819226767) (lf 806232304564568090) (lf 12819226767) (lf 12819226767)) (lf 62127843434569) (lf 3277089)) (node (node (lf 237581) (lf 102264245977146) (lf 237581) (lf 237581)) (node (lf 1466519) (lf 936845487502917680) (lf 1466519) (lf 1466519)) (lf 1576329145255379022) (lf 3293521))) (node (node (node (lf 1543577607) (lf 138551552508028) (lf 1543577607) (lf 1543577607)) (node (lf 1368227) (lf 7084387486198430908456) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 7305604284502109274124) (lf 4362592287) (lf 4362592287)) (lf 2007251)) (node (node (lf 927837190414786694) (lf 1008913530458210348) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550791341) (lf 1112485874110955528) (lf 12550791341) (lf 12550791341)) (node (lf 8412670172895966150788) (lf 7674638252865355120666) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17047716064)) (node (node (lf 7895918115861830975622) (lf 1144039662764933220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524526761) (lf 936847139119169562) (lf 97318524526761) (lf 97318524526761)) (lf 14698586323) (lf 3522863)) (node (node (lf 2214846487) (lf 123154966904928) (lf 2214846487) (lf 2214846487)) (node (lf 8120639513) (lf 936856482619195460) (lf 8120639513) (lf 8120639513)) (lf 7181492323) (lf 3277151))) (node (node (node (lf 1122313) (lf 878288799225069596) (lf 1122313) (lf 1122313)) (node (lf 95119098552453) (lf 864785691287486508) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 7674638245168773726220) (lf 17114325167) (lf 17114325167)) (lf 8389566517)) (node (node (lf 97317584773261) (lf 878304193998700596) (lf 97317584773261) (lf 97317584773261)) (node (lf 3020201997) (lf 806234502648332300) (lf 3020201997) (lf 3020201997)) (node (lf 1477224663142154308) (lf 7231970441589584003104) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3178761)) (node (node (lf 32437673631771) (lf 954848892573876252) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 1112496870838009888) (lf 1466419) (lf 1466419)) (lf 12618104419007622332438) (lf 3391803)) (node (node (lf 720663361889681550) (lf 783709902878392344) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 138001394393243) (lf 5903597689503081414664) (lf 138001394393243) (lf 138001394393243)) (lf 15369543845) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 88521357631633) (lf 9297933718055750565916) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570810909) (lf 6493992579054663139336) (lf 68723570810909) (lf 68723570810909)) (lf 8389533803)) (node (node (lf 1155085) (lf 107212987498526) (lf 1155085) (lf 1155085)) (node (lf 15503581351) (lf 954868679756546112) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171361) (lf 6493992582353198022670) (lf 106115557171361) (lf 106115557171361)) (lf 8389615675)) (node (node (lf 14161240211) (lf 1026927930309902400) (lf 14161240211) (lf 14161240211)) (node (lf 11879702671) (lf 1112492471583473678) (lf 11879702671) (lf 11879702671)) (node (lf 663631) (lf 7674728336952530599984) (lf 663631) (lf 663631)) (lf 3227925)) (node (node (lf 4093878299) (lf 1026915282704957484) (lf 4093878299) (lf 4093878299)) (node (lf 1098979476296319140) (lf 846773490995847216) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8389304349) (lf 3227975))) (node (node (node (lf 303109) (lf 107215269789760) (lf 303109) (lf 303109)) (node (lf 8264866511433774596240) (lf 6641602572536254922782) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472885) (lf 5903597691702104670220) (lf 139101174472885) (lf 139101174472885)) (lf 15436726446)) (node (node (lf 1171471) (lf 107213658914856) (lf 1171471) (lf 1171471)) (node (lf 11879653543) (lf 630578718045208584) (lf 11879653543) (lf 11879653543)) (node (lf 1728707) (lf 6493974574551758274586) (lf 1728707) (lf 1728707)) (lf 16980549821)) (node (node (lf 2080579607) (lf 1026937276360065108) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688749) (lf 738675009270349850) (lf 62125695688749) (lf 62125695688749)) (lf 1513271053890756686) (lf 3178789)) (node (node (lf 103914654638235) (lf 123154966773832) (lf 103914654638235) (lf 103914654638235)) (node (lf 1368215) (lf 891816092325429308) (lf 1368215) (lf 1368215)) (lf 1576329144584224798) (lf 3359063))) (node (node (node (lf 2617368583) (lf 878296495538143256) (lf 2617368583) (lf 2617368583)) (node (lf 29140078370853) (lf 92366493515816) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341883) (lf 6936696424625011425292) (lf 8523341883) (lf 8523341883)) (lf 2056403)) (node (node (lf 88520417992845) (lf 107213927415852) (lf 88520417992845) (lf 88520417992845)) (node (lf 12483674284) (lf 1112496869227397128) (lf 12483674284) (lf 12483674284)) (node (lf 98530627489893313900199942) (lf 7305793443383040573466) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17047486656)) (node (node (lf 3825475609) (lf 139651063988344) (lf 3825475609) (lf 3825475609)) (node (lf 97318524493969) (lf 1112479278651703328) (lf 97318524493969) (lf 97318524493969)) (lf 1744981) (lf 3309873)) (node (node (lf 2080595991) (lf 125353990160484) (lf 2080595991) (lf 2080595991)) (node (lf 12953526441) (lf 936857582130823238) (lf 12953526441) (lf 12953526441)) (lf 15369789603) (lf 3342691))) (node (node (node (lf 9740205152082650513412) (lf 878300893853155356) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 125906229502117) (lf 94566053969964) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356260897) (lf 7305793435686459179020) (lf 35738356260897) (lf 35738356260897)) (lf 16980549813)) (node (node (lf 114909770817673) (lf 1008913530995081268) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879686285) (lf 882803942651101196) (lf 11879686285) (lf 11879686285)) (node (lf 647179) (lf 7674728328156437577760) (lf 647179) (lf 647179)) (lf 3293449)) (node (node (lf 10404224882845061103626) (lf 85771571626012) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 417811) (lf 1112497970349654048) (lf 417811) (lf 417811)) (lf 15101255893) (lf 3277117)) (node (node (lf 855771350710796430) (lf 1008889885857742872) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150620029082) (lf 7231763262812585050120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1612353544697692198) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 35736342749209) (lf 711654510547943452) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311931) (lf 6493947543058389352456) (lf 68723839311931) (lf 68723839311931)) (lf 15503777959)) (node (node (lf 92918464454789) (lf 963877533110681628) (lf 92918464454789) (lf 92918464454789)) (node (lf 8412526037914533249156) (lf 95665565270062) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238779568176) (lf 6493947546356924235790) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1040503)) (node (node (lf 7674638247921714299016) (lf 878307492936286266) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318390243469) (lf 1112497969007476748) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794253) (lf 7674638258362913259556) (lf 1794253) (lf 1794253)) (lf 3260685)) (node (node (lf 837756402579759250) (lf 963857191340261406) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 792723697793630244) (lf 1482805) (lf 1482805)) (lf 123159665344664) (lf 3440961))) (node (node (node (lf 1335443) (lf 107212585435160) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 8264952078723155656732) (lf 106113677910161) (lf 106113677910161)) (node (lf 95509714830349899516968988) (lf 6936768480020026228744) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 8389533797)) (node (node (lf 95117487743109) (lf 107212987891742) (lf 95117487743109) (lf 95117487743109)) (node (lf 26940786663433) (lf 105561169920064) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115288670369) (lf 6936768483318561112078) (lf 106115288670369) (lf 106115288670369)) (lf 16980599003)) (node (node (lf 3557007385) (lf 116561319460936) (lf 3557007385) (lf 3557007385)) (node (lf 11879702671) (lf 891811142040076302) (lf 11879702671) (lf 11879702671)) (node (lf 14027448519) (lf 7674737355146901635140) (lf 14027448519) (lf 14027448519)) (lf 3195163)) (node (node (lf 2214830093) (lf 98965710766132) (lf 2214830093) (lf 2214830093)) (node (lf 93696104730989123072213014) (lf 1112496871911751728) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1567320846488993820) (lf 3195211))) (node (node (node (lf 13221568645) (lf 125353990062147) (lf 13221568645) (lf 13221568645)) (node (lf 1335331) (lf 864777994706092062) (lf 1335331) (lf 1335331)) (node (lf 139100905971885) (lf 7305550241306580729868) (lf 139100905971885) (lf 139100905971885)) (lf 1007733)) (node (node (lf 9961593105864873598986) (lf 878300894926897196) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416524453) (lf 806229004821676040) (lf 12416524453) (lf 12416524453)) (node (lf 11953868501719538221060) (lf 6493992588950267789338) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 17114816703)) (node (node (lf 10268893319) (lf 1135024766928781398) (lf 10268893319) (lf 10268893319)) (node (lf 62125695672361) (lf 882790193923776538) (lf 62125695672361) (lf 62125695672361)) (lf 1008921229322190992) (lf 3326245)) (node (node (lf 103364831715482) (lf 116557897138260) (lf 103364831715482) (lf 103364831715482)) (node (lf 3825639465) (lf 1112503469786923068) (lf 3825639465) (lf 3825639465)) (lf 6510223393) (lf 3195229))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414894044227608610) (lf 6862999537914772619308) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 6936714439023520940044) (lf 12953575599) (lf 12953575599)) (lf 9224480056518695862450)) (node (node (lf 114908697059465) (lf 107214061240366) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941055082509) (lf 936847137911209992) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035941177349128326) (lf 7231862355198526914592) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3252619)) (node (node (lf 10268893321) (lf 756690508969213980) (lf 10268893321) (lf 10268893321)) (node (lf 106114751733905) (lf 846764694902824992) (lf 106114751733905) (lf 106114751733905)) (lf 958549) (lf 3359031)) (node (node (lf 88521357615255) (lf 6198808653873847435288) (lf 88521357615255) (lf 88521357615255)) (node (lf 11584834534455804051482) (lf 6051162634893771505672) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6778560549) (lf 3539303)))) (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 53330676293661) (lf 756690506821730332) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860061) (lf 7674539163777948139528) (lf 68723570860061) (lf 68723570860061)) (lf 15436906664)) (node (node (lf 756683911430455428) (lf 107212853674012) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154452519) (lf 98963563282484) (lf 3154452519) (lf 3154452519)) (node (lf 11806208974138999439392) (lf 7674539167076483022862) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 2023655)) (node (node (lf 1204243) (lf 107214866939962) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 1112503466565697548) (lf 1433647) (lf 1433647)) (node (lf 119860593524930) (lf 7305793448880598712356) (lf 119860593524930) (lf 119860593524930)) (lf 3211535)) (node (node (lf 981886983952621714) (lf 810740301567524904) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7852171301) (lf 846775147242684452) (lf 7852171301) (lf 7852171301)) (lf 15034122392) (lf 3195205))) (node (node (node (lf 872488965) (lf 107213659177000) (lf 872488965) (lf 872488965)) (node (lf 106113677893777) (lf 864776897878818844) (lf 106113677893777) (lf 106113677893777)) (node (lf 103916399665325) (lf 7231970428395444469768) (lf 103916399665325) (lf 103916399665325)) (lf 1639371844128374828)) (node (node (lf 95118293049477) (lf 878300894658461736) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339370061833) (lf 123152819290184) (lf 31339370061833) (lf 31339370061833)) (node (lf 7121298999747529801888) (lf 7231970431693979353102) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16846119099)) (node (node (lf 10182836931263069306884) (lf 126456924258376) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564847) (lf 936826795805245454) (lf 1564847) (lf 1564847)) (lf 13893165199) (lf 3326235)) (node (node (lf 2214830093) (lf 98965711093812) (lf 2214830093) (lf 2214830093)) (node (lf 2023609) (lf 1112497971423395888) (lf 2023609) (lf 2023609)) (lf 6510207007) (lf 3211601))) (node (node (node (lf 882795696314450053) (lf 9664593987) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11208532131) (lf 774711499716657192) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401632412) (lf 6493947545257412608012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 2023669)) (node (node (lf 96217938927759) (lf 107213927022636) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653513) (lf 806234502379896840) (lf 11879653513) (lf 11879653513)) (node (lf 954875284410613892) (lf 6936768489915630878746) (lf 954875284410613892) (lf 954875284410613892)) (lf 17114833089)) (node (node (lf 10671546503) (lf 125357412712548) (lf 10671546503) (lf 10671546503)) (node (lf 11216124826914795126824) (lf 891797393312735258) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 5839167571) (lf 3359023)) (node (node (lf 18144022454287) (lf 1144031962760986710) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120705081) (lf 1112497972765573188) (lf 8120705081) (lf 8120705081)) (lf 15101206689) (lf 3342685))) (node (node (node (lf 13355901063) (lf 107212585238552) (lf 13355901063) (lf 13355901063)) (node (lf 125905424130211) (lf 9297969755648862617644) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325087) (lf 6936768482219049484300) (lf 12819325087) (lf 12819325087)) (lf 8121131093)) (node (node (lf 88520417976457) (lf 107214061568046) (lf 88520417976457) (lf 88520417976457)) (node (lf 3288702989) (lf 720652909616037900) (lf 3288702989) (lf 3288702989)) (node (lf 40136939708425) (lf 7231916398394055458848) (lf 40136939708425) (lf 40136939708425)) (lf 3514795)) (node (node (lf 12416393353) (lf 837755302262030364) (lf 12416393353) (lf 12416393353)) (node (lf 864788446912544912) (lf 882793492458659872) (lf 864788446912544912) (lf 864788446912544912)) (lf 134154714497220) (lf 3506487)) (node (node (lf 87421577519247) (lf 711652308840333336) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819341499) (lf 7305541231908302716936) (lf 12819341499) (lf 12819341499)) (lf 125909316706469) (lf 3260781)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516225564) (lf 7822194192156302082076) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311917) (lf 7231844327605877866504) (lf 68723839311917) (lf 68723839311917)) (lf 876643)) (node (node (lf 106507) (lf 878296495940796446) (lf 106507) (lf 106507)) (node (lf 11745435815) (lf 864793387868880954) (lf 11745435815) (lf 11745435815)) (node (lf 12953575601) (lf 7231844330904412749838) (lf 12953575601) (lf 12953575601)) (lf 206716307161144)) (node (node (lf 5570256915) (lf 954870336271843392) (lf 5570256915) (lf 5570256915)) (node (lf 1360121175547961358) (lf 806241099852414990) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 114362968211596) (lf 7305757426680649449520) (lf 114362968211596) (lf 114362968211596)) (lf 3326223)) (node (node (lf 33537319477275) (lf 94567664255020) (lf 33537319477275) (lf 33537319477275)) (node (lf 846777897163571364) (lf 1112497970618089508) (lf 846777897163571364) (lf 846777897163571364)) (lf 8389402709) (lf 3342661))) (node (node (node (lf 106501) (lf 107214464483380) (lf 106501) (lf 106501)) (node (lf 123705863905425) (lf 1026906484464451612) (lf 123705863905425) (lf 123705863905425)) (node (lf 139100906021021) (lf 7674728314962298044424) (lf 139100906021021) (lf 139100906021021)) (lf 17114652847)) (node (node (lf 918828891648401540) (lf 107213658587176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92919941079177) (lf 1026943867859796064) (lf 92919941079177) (lf 92919941079177)) (node (lf 811075) (lf 7674728318260832927758) (lf 811075) (lf 811075)) (lf 1024117)) (node (node (lf 10182981059645553131524) (lf 138551552344136) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1450033) (lf 720660610760835098) (lf 1450033) (lf 1450033)) (lf 62128917192777) (lf 3326241)) (node (node (lf 499741) (lf 1008911879311720512) (lf 499741) (lf 499741)) (node (lf 1564839) (lf 1112503468981616688) (lf 1564839) (lf 1564839)) (lf 1576312651909808158) (lf 3342673))) (node (node (node (lf 2617319431) (lf 139651064135806) (lf 2617319431) (lf 2617319431)) (node (lf 1859747) (lf 837761894499958824) (lf 1859747) (lf 1859747)) (node (lf 8523358271) (lf 7674539165976971395084) (lf 8523358271) (lf 8523358271)) (lf 2007219)) (node (node (lf 927837191354318991) (lf 1026915279751897132) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12550774947) (lf 846775145363636232) (lf 12550774947) (lf 12550774947)) (node (lf 1630279) (lf 7231970438291049119770) (lf 1630279) (lf 1630279)) (lf 17047716032)) (node (node (lf 1253401) (lf 13087211632) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 936833392875012122) (lf 106114751783085) (lf 106114751783085)) (lf 14698602707) (lf 3178801)) (node (node (lf 2214846479) (lf 123154966970464) (lf 2214846479) (lf 2214846479)) (node (lf 12953526453) (lf 1112503470323793988) (lf 12953526453) (lf 12953526453)) (lf 6913024035) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 878294296783290396) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692598437) (lf 9298023798844391161900) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 7231970430594467725324) (lf 17114325151) (lf 17114325151)) (lf 7852564533)) (node (node (lf 114909770817677) (lf 878307492533633076) (lf 114909770817677) (lf 114909770817677)) (node (lf 4094009357) (lf 1112479277309526028) (lf 4094009357) (lf 4094009357)) (node (lf 1477220814650114056) (lf 7305757417884556427296) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3211529)) (node (node (lf 10404098780955983101962) (lf 1008892088102420508) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 434227) (lf 891800691847618592) (lf 434227) (lf 434227)) (lf 14430134471) (lf 3440955)) (node (node (lf 855771900802187414) (lf 810731500642664472) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325083) (lf 6051171642093026263048) (lf 12819325083) (lf 12819325083)) (lf 134705543946405) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 7084333436405832597532) (lf 106113677910173) (lf 106113677910173)) (node (lf 95507501207548606221221916) (lf 6936714436824497684488) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 7584178221)) (node (node (lf 1206980094170578948) (lf 954870333990141982) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8486285992611741450374) (lf 1008911876090298432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559225) (lf 6936714440123032567822) (lf 12953559225) (lf 12953559225)) (lf 8523833451)) (node (node (lf 945853788618670227) (lf 107215269527616) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1450159) (lf 882783596854009870) (lf 1450159) (lf 1450159)) (node (lf 5436465167) (lf 7674737344151785357360) (lf 5436465167) (lf 5436465167)) (lf 3277077)) (node (node (lf 237595) (lf 94567664582700) (lf 237595) (lf 237595)) (node (lf 1098981675319574692) (lf 846775148047990832) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 191323345518676) (lf 3457353))) (node (node (node (lf 565253) (lf 13087408200) (lf 565253) (lf 565253)) (node (lf 8265006124671624773784) (lf 774706004842872862) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557073053) (lf 6051171644292049518604) (lf 106115557073053) (lf 106115557073053)) (lf 17047339182)) (node (node (lf 25840603750407) (lf 107213658980392) (lf 25840603750407) (lf 25840603750407)) (node (lf 11342766217) (lf 806221308240166920) (lf 11342766217) (lf 11342766217)) (node (lf 1859779) (lf 6936696432321592819738) (lf 1859779) (lf 1859779)) (lf 139105000128700)) (node (node (lf 5838675991) (lf 116561319690324) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622121) (lf 806241100657721370) (lf 35737416622121) (lf 35737416622121)) (lf 123709085556881) (lf 3195173)) (node (node (lf 103914386186381) (lf 125353990062152) (lf 103914386186381) (lf 103914386186381)) (node (lf 2023575) (lf 1112497972228702268) (lf 2023575) (lf 2023575)) (lf 1843297) (lf 3408215))) (node (node (node (lf 4764852231) (lf 878297595049787416) (lf 4764852231) (lf 4764852231)) (node (lf 55528357437477) (lf 1134999473396187176) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228243487) (lf 7231844329804901122060) (lf 4228243487) (lf 4228243487)) (lf 2056371)) (node (node (lf 97316511015053) (lf 1135014320024813612) (lf 97316511015053) (lf 97316511015053)) (node (lf 12483657890) (lf 891787497708085256) (lf 12483657890) (lf 12483657890)) (node (lf 98531217785703672605851654) (lf 7674728324857902694426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16913268928)) (node (node (lf 3825410057) (lf 702645114417414168) (lf 3825410057) (lf 3825410057)) (node (lf 106114751783057) (lf 792721498770374688) (lf 106114751783057) (lf 106114751783057)) (lf 696403) (lf 3375413)) (node (node (lf 34636696870927) (lf 1135032460087623780) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953526425) (lf 1112503470458011718) (lf 12953526425) (lf 12953526425)) (lf 1035953273856082082) (lf 3457381))) (node (node (node (lf 79791760605869319544422404) (lf 878304192388087836) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125906229436549) (lf 1135001672419770412) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356162593) (lf 7674728317161321299980) (lf 35738356162593) (lf 35738356162593)) (lf 16443547861)) (node (node (lf 114910844559497) (lf 1026927929504596020) (lf 114910844559497) (lf 114910844559497)) (node (lf 12684992677) (lf 1112496869495832588) (lf 12684992677) (lf 12684992677)) (node (lf 876611) (lf 7674737335355692335136) (lf 876611) (lf 876611)) (lf 3326217)) (node (node (lf 102815008792731) (lf 1134992877669023772) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482931) (lf 936836688792412192) (lf 1482931) (lf 1482931)) (lf 14430150809) (lf 3309885)) (node (node (lf 1318945) (lf 83570400493592) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 7305550239107557474312) (lf 1548349) (lf 1548349)) (lf 1892579) (lf 3391859))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 53328528793625) (lf 6420223628153316507676) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504365) (lf 6936669400828223897608) (lf 33539064504365) (lf 33539064504365)) (lf 15503777959)) (node (node (lf 92919001391241) (lf 1008913529384468508) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526040113556504708) (lf 837768494254080052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568160) (lf 6936669404126758780942) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 974951)) (node (node (lf 7674638256168252850316) (lf 107214866546746) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915728511117) (lf 936825693676134412) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695939) (lf 7231970443788607258660) (lf 1695939) (lf 1695939)) (lf 3293453)) (node (node (lf 981871590655615122) (lf 1008893187614048286) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286629) (lf 806241101328810020) (lf 33538930286629) (lf 33538930286629)) (lf 123159665344664) (lf 3522881))) (node (node (node (lf 1597587) (lf 85771571191836) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 9297969746852769595420) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557187765) (lf 7231916385199915925512) (lf 106115557187765) (lf 106115557187765)) (lf 7584129069)) (node (node (lf 95118293082253) (lf 1135014319085289502) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339370061861) (lf 1135012667535720512) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953526449) (lf 7231916388498450808846) (lf 12953526449) (lf 12953526449)) (lf 16980598971)) (node (node (lf 5704491033) (lf 117660831105096) (lf 5704491033) (lf 5704491033)) (node (lf 11745419407) (lf 1112497969141694478) (lf 11745419407) (lf 11745419407)) (lf 1712335) (lf 3244315)) (node (node (lf 4093911069) (lf 954862086713409588) (lf 4093911069) (lf 4093911069)) (node (lf 1515699) (lf 891809487940640816) (lf 1515699) (lf 1515699)) (lf 8523620439) (lf 3260747))) (node (node (node (lf 11074117765) (lf 125357412974692) (lf 11074117765) (lf 11074117765)) (node (lf 2617548835) (lf 1008893184392626206) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971869) (lf 7674485122781442850828) (lf 139100905971869) (lf 139100905971869)) (lf 958547)) (node (node (lf 81605370723245044522893318) (lf 878304193461829676) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11342749833) (lf 1112473779482869768) (lf 11342749833) (lf 11342749833)) (node (lf 11953940559313576148996) (lf 7231862351899992031258) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2089151)) (node (node (lf 14429659287) (lf 1026943873429831776) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446957) (lf 882803943590625306) (lf 62126769446957) (lf 62126769446957)) (lf 123159329751184) (lf 3375401)) (node (node (lf 103364630364300) (lf 1135023663994601556) (lf 103364630364300) (lf 103364630364300)) (node (lf 8120639541) (lf 891820483057057843) (lf 8120639541) (lf 8120639541)) (lf 1843409) (lf 3244381))) (node (node (node (lf 10134610055) (lf 1008913529116033048) (lf 10134610055) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 7084360466799689891884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 7231862344203410636812) (lf 12953575583) (lf 12953575583)) (lf 2007157)) (node (node (lf 97317584773263) (lf 954870335063883822) (lf 97317584773263) (lf 97317584773263)) (node (lf 3288703013) (lf 1112503466297262088) (lf 3288703013) (lf 3288703013)) (node (lf 1035945575395639430) (lf 7305649331493499338784) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3260675)) (node (node (lf 101715631349897) (lf 774704907478728732) (lf 101715631349897) (lf 101715631349897)) (node (lf 7084346957107568115856) (lf 846775146974248992) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7852433477) (lf 3408183)) (node (node (lf 88521357615247) (lf 702645109585575960) (lf 88521357615247) (lf 88521357615247)) (node (lf 11585104751533025091634) (lf 6493884492663606050824) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 13134604253569890156580) (lf 3178861)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 6420241642551826022428) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977645) (lf 6051252706886319079432) (lf 35738221977645) (lf 35738221977645)) (lf 15436906664)) (node (node (lf 756688309476966532) (lf 1135014318951071772) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 6912548903) (lf 8265096207105371308084) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421873) (lf 6051252710184853962766) (lf 106115691421873) (lf 106115691421873)) (lf 2023639)) (node (node (lf 221203) (lf 1135014320964337722) (lf 221203) (lf 221203)) (node (lf 26941189316623) (lf 806232303759261710) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432133) (lf 7674728330355460833316) (lf 14027432133) (lf 14027432133)) (lf 3244303)) (node (node (lf 1286173) (lf 837761899331797032) (lf 1286173) (lf 1286173)) (node (lf 93091568025198314593337380) (lf 882803944261713956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14698569883) (lf 3227973))) (node (node (node (lf 73733) (lf 94567664214060) (lf 73733) (lf 73733)) (node (lf 123705863938193) (lf 1008892084880998428) (lf 123705863938193) (lf 123705863938193)) (node (lf 103916399665309) (lf 7305757404690416893960) (lf 103916399665309) (lf 103916399665309)) (lf 1639378441600843820)) (node (node (lf 112711552966797) (lf 878304193193394216) (lf 112711552966797) (lf 112711552966797)) (node (lf 10920724719606218145828) (lf 8053981256) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 565315) (lf 7305757407988951777294) (lf 565315) (lf 565315)) (lf 1144052860663316666)) (node (node (lf 10182981046451145162756) (lf 7516782603) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1433743) (lf 1112503466699915278) (lf 1433743) (lf 1433743)) (lf 1695887) (lf 3178785)) (node (node (lf 4093911069) (lf 1135006071808557108) (lf 4093911069) (lf 4093911069)) (node (lf 1564851) (lf 936845484885434416) (lf 1564851) (lf 1564851)) (lf 8523620383) (lf 3244369))) (node (node (node (lf 1105927) (lf 13087408240) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 783718698971414568) (lf 1351843) (lf 1351843)) (node (lf 4362592315) (lf 6936669403027247153164) (lf 4362592315) (lf 4362592315)) (lf 2056437)) (node (node (lf 783713206245908614) (lf 954870334929666092) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416524425) (lf 1112479277041090568) (lf 12416524425) (lf 12416524425)) (node (lf 1026932878448541828) (lf 7231916395095520575514) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114603713)) (node (node (lf 14429708439) (lf 125357412778084) (lf 14429708439) (lf 14429708439)) (node (lf 11216124835161333678124) (lf 1112497969947000858) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 12470386349580669698066) (lf 3408175)) (node (node (lf 2214846491) (lf 1026943870007279712) (lf 2214846491) (lf 2214846491)) (node (lf 3825541145) (lf 936856480001851443) (lf 3825541145) (lf 3825541145)) (lf 1859683) (lf 3162463))) (node (node (node (lf 13356032135) (lf 1135014318682636312) (lf 13356032135) (lf 13356032135)) (node (lf 125906229436579) (lf 7084387488397454164012) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 7231916387398939181068) (lf 17114325179) (lf 17114325179)) (lf 8121131061)) (node (node (lf 97316510998665) (lf 107214061633582) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538124849165) (lf 806232303625043980) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453641) (lf 7305703374689027883040) (lf 44535120453641) (lf 44535120453641)) (lf 3547567)) (node (node (lf 828750302635278472) (lf 864776900026302492) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864788446912512144) (lf 882803943993278496) (lf 864788446912512144) (lf 864788446912512144)) (lf 1761367) (lf 3522871)) (node (node (lf 105014032031887) (lf 6346436649659320827928) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107355) (lf 7674476113383164837896) (lf 12685107355) (lf 12685107355)) (lf 16443547845) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516209176) (lf 8412490002516081475612) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311901) (lf 7305631303900850290696) (lf 68723839311901) (lf 68723839311901)) (lf 1007723)) (node (node (lf 122891) (lf 878300893987373086) (lf 122891) (lf 122891)) (node (lf 15503532199) (lf 8412580091001303466042) (lf 15503532199) (lf 15503532199)) (node (lf 12953575585) (lf 7305631307199385174030) (lf 12953575585) (lf 12953575585)) (lf 2056315)) (node (node (lf 10403111059) (lf 963877535526600768) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 1112485874513608718) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 7674692308155511570480) (lf 1695823) (lf 1695823)) (lf 3178773)) (node (node (lf 2214830107) (lf 954857688666898476) (lf 2214830107) (lf 2214830107)) (node (lf 9002857885867424759972) (lf 936847139790258212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510256157) (lf 3162439))) (node (node (node (lf 2483134469) (lf 107214867136570) (lf 2483134469) (lf 2483134469)) (node (lf 123708011454617) (lf 7084306415907579953182) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138605) (lf 7674737322161552801800) (lf 106115557138605) (lf 106115557138605)) (lf 17047535822)) (node (node (lf 918828892453732493) (lf 954870334661230632) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11342766245) (lf 123153356292192) (lf 11342766245) (lf 11342766245)) (node (lf 1614019) (lf 7674737325460087685134) (lf 1614019) (lf 1614019)) (lf 1024061)) (node (node (lf 10182981059645553180676) (lf 139651063988296) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 26941189365801) (lf 1112477079225761818) (lf 26941189365801) (lf 26941189365801)) (lf 1513262256791076936) (lf 3391779)) (node (node (lf 4093878285) (lf 1026926277821235264) (lf 4093878285) (lf 4093878285)) (node (lf 1564823) (lf 882808893070671932) (lf 1564823) (lf 1564823)) (lf 1576329145255313438) (lf 3195219))) (node (node (node (lf 4764803079) (lf 878287699444989976) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 864783492264230952) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 6051252709085342334988) (lf 4228341807) (lf 4228341807)) (lf 2023651)) (node (node (lf 927837191354310790) (lf 1026927928967725100) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 102266259734690) (lf 1112492471180820488) (lf 102266259734690) (lf 102266259734690)) (node (lf 56630687899719) (lf 7305757414586021543962) (lf 56630687899719) (lf 56630687899719)) (lf 139654889996480)) (node (node (lf 1677910025) (lf 138551552344176) (lf 1677910025) (lf 1677910025)) (node (lf 97318524526737) (lf 1112503467505221658) (lf 97318524526737) (lf 97318524526737)) (lf 14430134419) (lf 3211569)) (node (node (lf 4228128799) (lf 1135030261064368224) (lf 4228128799) (lf 4228128799)) (node (lf 12416622761) (lf 936857579513495603) (lf 12416622761) (lf 12416622761)) (lf 106993846205060452603936802) (lf 3342687))) (node (node (node (lf 9740061028098481635332) (lf 878296495806578716) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125906229469349) (lf 94565516771372) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 7305757406889440149516) (lf 1581121) (lf 1581121)) (lf 16980549861)) (node (node (lf 114910844559501) (lf 107214463893556) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879686309) (lf 806241099718197260) (lf 11879686309) (lf 11879686309)) (node (lf 1477224663142137864) (lf 7674692299359418548256) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3227913)) (node (node (lf 10404224882845128286218) (lf 1026906486611935260) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 483379) (lf 891811143248035872) (lf 483379) (lf 483379)) (lf 14430036119) (lf 3522875)) (node (node (lf 855771900802187406) (lf 810731503863889944) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 16845889723) (lf 6493893499862860808200) (lf 16845889723) (lf 16845889723)) (lf 1099004218327990436) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 88521357598865) (lf 783712101901647900) (lf 88521357598865) (lf 88521357598865)) (node (lf 95509714830349899919687724) (lf 7231862342004387381256) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 8389484645)) (node (node (lf 1206988890263601156) (lf 1008913529518686238) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1384489) (lf 1026926274868215872) (lf 1384489) (lf 1384489)) (node (lf 106115557105825) (lf 7231862345302922264590) (lf 106115557105825) (lf 106115557105825)) (lf 8523833403)) (node (node (lf 1946361875) (lf 107215269593152) (lf 1946361875) (lf 1946361875)) (node (lf 11879702695) (lf 882803942785318926) (lf 11879702695) (lf 11879702695)) (node (lf 647239) (lf 7305793462074738245692) (lf 647239) (lf 647239)) (lf 3326229)) (node (node (lf 33537051025421) (lf 1135001673762045996) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 846773494955343920) (lf 516153) (lf 516153)) (lf 191321466372124) (lf 3490121))) (node (node (node (lf 4630814725) (lf 116561319952468) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624773776) (lf 9297933719155262193694) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472877) (lf 6493893502061884063756) (lf 139101174472877) (lf 139101174472877)) (lf 139653413453998)) (node (node (lf 43433863667727) (lf 1135014319756378152) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318121808009) (lf 630578722608611336) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 7231844337501482516506) (lf 1613893) (lf 1613893)) (lf 2089087)) (node (node (lf 5838725143) (lf 116561319755860) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688745) (lf 1112485875318915098) (lf 62125695688745) (lf 62125695688745)) (lf 123159329751244) (lf 3227941)) (node (node (lf 103914654638221) (lf 9664593992) (lf 103914654638221) (lf 103914654638221)) (node (lf 9076653869361316282518) (lf 936852081955274803) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 794705) (lf 3424599))) (node (node (node (lf 9597689991) (lf 878300893584719896) (lf 9597689991) (lf 9597689991)) (node (lf 55528894308389) (lf 8265096200508301541416) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 7305631306099873546252) (lf 8523341871) (lf 8523341871)) (lf 1859795)) (node (node (lf 114908697059469) (lf 1144021519279570988) (lf 114908697059469) (lf 114908697059469)) (node (lf 12483674274) (lf 891811141637423112) (lf 12483674274) (lf 12483674274)) (node (lf 98531217821735768159698950) (lf 7674737332057157451802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3162371)) (node (node (lf 10330428900450345598984) (lf 810731505474502680) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766697) (lf 806241101060374560) (lf 106114751766697) (lf 106114751766697)) (lf 5704933445) (lf 3391797)) (node (node (lf 2080595983) (lf 126453501788262) (lf 2080595983) (lf 2080595983)) (node (lf 12416524441) (lf 5239505895649074839560) (lf 12416524441) (lf 12416524441)) (lf 1876069) (lf 3359079))) (node (node (node (lf 84122371432583) (lf 878307490923020316) (lf 84122371432583) (lf 84122371432583)) (node (lf 6641602578041397330052) (lf 810743595270570030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010401) (lf 7674737324360576057356) (lf 35738222010401) (lf 35738222010401)) (lf 16443547829)) (node (node (lf 114910844690577) (lf 107214464221236) (lf 114910844690577) (lf 114910844690577)) (node (lf 11611185293) (lf 891789696731340812) (lf 11611185293) (lf 11611185293)) (node (lf 1486246156383567882) (lf 6936768495413189017636) (lf 1486246156383567882) (lf 1486246156383567882)) (lf 3178765)) (node (node (lf 102814874558611) (lf 1144000076923781148) (lf 102814874558611) (lf 102814874558611)) (node (lf 1532083) (lf 936847139521822752) (lf 1532083) (lf 1532083)) (lf 15101255833) (lf 3326269)) (node (node (lf 18144022470681) (lf 6346391615862070296604) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026805) (lf 7674485120582419595272) (lf 35738222026805) (lf 35738222026805)) (lf 15504007367) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p33417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16842de823f048206e40aa8cdf021e00bc0bc83ff0259383672c8c7705da00d47064e599c76396473b81e7034606c46294e779c76146c1758e591cee145c63f8e7f033e38fc0f38cde9cff31fc71e8c369cb30bac71d833509f239fc0e581e70c5e13ec3f78e590faa314c38380a09cff38ec28d82eb1c2a39de0748e789c7702ec28d851709f238ec73b8d2301be1444724862f0fda1fcc3e48e7f1d07063c7414e779c76146c73b818f034e145c67e80df1d0b1444741c0b3002e381273bce831d0a072c73b4e878032062a73bc48105d639da742ce830902146c72d8e3a9cd70d3c3ab8e4b902e392a72dc2eb1cb6145c27c8e6b0c5d3a0e28d8e3b19fa38dc06f8e818a221fb43f987c91cff145c73ec5451cf716f42d04e798a2e394271dc51b0a2e38ec63b8d2305da38f4617805f01ca381271dce6905d635142408e3b039639de71a88170e62170410a4e1589f613e470a8c7e9c770bac28b84f91c6a205c3ab834f061a035c010862f05d61fb43f9877b1c7539d617f8d8c9ce7156c2d14e7181b2037c61b4e6f9a2239b60238e4f849e393a72dc5171c8a13e461b80df0c5e035472d87e89cd71fa43f688170fe61d5c3bd834f06a2108418682a907c6035406b80df0042344417f82d69cd306c40d38c5e9a8b13ec71b8d4518bd399e3c087089ccb0f8c731c32f05be00840694ddd89f63772730c2ff0171397e361863c9cbb1fcc3994e5b902e0c343ab834e9cb313ec3f388150e4605dc1978e5787c6389e16f8e2705b5395640b87c49ca7036c728c32f01a9393e17f827e9c9b035406b805f0215392e3f4862e9c9339241758cae9c930b8417582e71a12391e1978d989c8b017c06c80d09c8706bc2d04e41896e144c02485f3099d38fe02f80e101a138f60168e0c9c77108471cc3e305bd38de27c8cf505d618ba71ac7e909f218ba719c02d1ad9383627c8e0c9c63093c0154e2f8c0218ea716c0e71ac538ae016807a9c53064c6ff810f1ba91ca63f987289c4f093c1854e25849e0e4c1424e23849e0b7a710c045011d387e35c86bb0cc9387603284e49c37140430086369c330bf470bc24f050538367068d6c9c2b18bc6a2cd450141384e6fd87ca892f125c25483be9c23140c707c383070200aa706cd450c5d382e6fe8d389c1318042724e07865e035a702c32f01a5380e3ea875a9c031f342cf4dd1807237426ffc095006a069404e4dfd83d207ac1df4d27851e349a6fdc7d50fdd37e628980b89bef012c2684df5808a1342360c6990d0b1a143604df386fa0f641cc470b8e16205437947a98f5213fa6f8c78d0f5937be01c8ded9ada37ae29b8de98e121e043da481b9ada1c0c03d86f7900a1bda3b9c7731035379e40b87e887d30ddc0b983e89bcb0ddc1f44de38f06378640e881a9bbf077c0ba4ddd821e05d26edcdcf1ad93766386878d902e1e326ebc08f020937560ba8dd39a921bfa6e8c09d098a373e38487810f2937363cd88050e1d372e3438d268ee320743b84dc9827e15342b94dc782d2022a0fbc683078e07da6e2c4730c75356e15783a51ab61d1a3b1c28d1b6d1bbe37787629b87317c62e84eb18c137060ce8cbe9b7f0df421d83d50cf60e623b9c81d100d1bae375877307cd36de1e886831b6d0ac66da82b08e931fe43a44dbd8f0a202e406880a9b77057c6dcc6ed10210e761be839c9b6f0ac43498db58e921fe44074db387a21a0c1ba866f04b607de349838f0ebe20220f9c1f3076e07da6d8c19d189136be10987010ff7205c39847878dde1e1a3f1c7f90fc51bc637887fb0c951d7e40c875e8ecb1bc43b283a48fbf20743ef47f78ff21fda6d6c6a30cc936ae30183be9b5319fc1cd4da782d2023a390c4eb15bd1bb637687209b4b308c2758c1e9b470dfc34586ab0cc90e5e1be839687370df41cd4da18d360f9e1bb83e69b3f09741574d9d8fbe20743a347bb903a1eea6cdcbef17d613ac5f64d99849e0b626cbcd97025d0936126829c9b2f1e4438ec7f30e390e561be839494a32824528840914a5365633c86bc9b2711442458d91874a356c3c14d8f809202ca6c6c0471a85129e2538495077d362e3f5878f900a1e3a69bc0491a6d139625c84e49b13012428980b49b0f0f6c1ef82409b0b0c1405a4d83806e0b946b6834d0e02205c3ab4d8181a2034c046808b029e11c46bfc3df1a7935f618e863a8dcb35b438186e50f1e131a6bdc5a11af31c146bbc7f30f9135d625785e5098d35ce25785e5007e131a6b8c03f095e131c1348d6f8f261d0e3ea87429a8300dc6a08d6d812a027a6b5c03f055213b46b4c05700f5359e04b80c29acb0bec6a14d638636034a6b0c0210036357e166808c9abb192c3de88190ff91e5e40a87969ab720743b24d598052008430084e49aaf05641094d5580ba030a6a9c2c70119354629385429a9f1bfc6a6c8150e15352e0b083be9a9320543914d478e4a205c3864d458fde1f543834d438a2202d26a0c2671a7f1c0c39fc8050e7d152629480d28a8f151c28085489a7b1a3414b83be9a7711bc35583fa9a7314bc06b4279886a0722136c26d04f200aa69bc513099d34d62298209091534ce2bc81470b1934c60538229039134be1b080a7061534b61e1837504c2103c1c74d2b85960aec1df4d2987860ffc2424d278ba217ea348c6830d2127de1e183cb13ed) (ReplayFast.packedGroup 6 0x19d469644e78972139a271c4b909c5177625e85dc899712dc26544d3896e134a268c4b709a1133e25b84ce9ab314ac6ac45798d1e15e2509c52f142534de2948e768fe712dc69b47d38fe61f4a6eac0950332043c6ea80a285ab009416a818a9db30bdc6cc4ed78f1a1bd276ac2f705053b4e16082829da314ac2864e31808638c2766c2e11d993b3e2f485ef0cc93b3618d8d989d9309640964e798a5e358a2d6c0f90b59030e02e809709621bd4386879900f201ec06080c309b604f422e828d148139c601c82f30bca1b92731c6a705b938ee04b86f50e1a01e40608155039608ea6adc0611ab536762498d8b86460dba3e4c0950f91356e03183be9a7717944bb4a419c5601e41e78d5a947f1ac451dc5df0c651d461d28769101a1d441894a0f9b3a0aba4ffcd8b0c591fbe02080b28fdb093c2d545858ab616123e4c02d0f911bf63c086fc8f931f243ad45858ade05542c247c98f5a1c0404e475b89de14e2384c30d05b116b60b48093859a02460488017012516ae18e82d889f71adc2d0428980ae38aa04fc09f0512147c69142898c8202fa04fc51b0a2e1d6c04f851f17b20a240f387c8851339e404fc6b70eb602fc28d82eb066a145c06d851f17b231fc04f80cd0436079c1128d3b19be3a64507409f89f2147c06d8c7f09f6038461b802d013e1c1c3ea87ef0c62177c38487810f9a1df45ee8bd90a2e1fb40db85a10b4616ac2d682891d320c2c19783f507c6035c211801700d2019c1c28e7d13d70b141df4289947e27fc52082290d8627ac35e81290cf628ea140c28900360a02509c0690662034a507c19f14260d0450747ed97b21fb23adc51f0eb51f2669d8e628f8b19dc35e45938aa6164a3adc51b0d6e0bac28b84f919fa170424081af0b421f2c3e487c50faa1fcc40b87ef0eb61df438287310c62109471d8c7f1ce23b240e58e4a9d9707b41df4ec9870a177c06a80d1061a005c010834b053e097c1428d109ce333f42408e7102b2085a3f6c5170fd934ee69d8e649d8f1f541f1877d08413b1616783be8edf0c341a54733874a1e243b74725902e1c9237cc6f90e653b0e17f8e469d83085c3fdc7fb0f8935fe2c686131afe182a75fc4b70a1e133275ec1e71ca13ade1768eb69d771bd4380c8170e013ae625b804b099d3ade17082e71c8e319275ac15900f13ace1bf8d3a9d631f243f987909d5f1adc3174ead86560efa755c6c7066618f2754c3dd1d0a05ba1fdc37f08da0fea3f6c32f0fd93a9e1978d389d4b0dfc1fd4723865e0b6238bc723025e205438b4ea389020d3a05fc51f017d3a8617f8d889d3f0bfc74ec24f05b93a6e2a886649d330c2c1978e228ffb1ff43254e978252084273fc021050539261978e489c7713ec05047ed81ae18f40108e3a817f02fc74b87ed1cfd1be63f986f88fdb1fb4745c0e91c1939fe74b80bf1d1631dc3f685c71cfd3a2e17685c709f233d40d684fb01421c1c3ea87ef0c5a1c243c087cd1d16347c2e0859f09822ab274bc0bf0a36348a74ac59f1d2739543d64e918dea1c6640b87189cff144428b8e7e9d1f156c2c64e8d82aa0902745c5171d13143c29f4e85876e12b2741c035005e2fb238dc8050e353a0639188150f1539fe06f85448f7f20343df4e7d849e0a1273bc05f01ca034273ac723102a1cba737c05f01b2034a732c32f0c79398602f804101b2023239ac7810e6902fe35b80be9c97120410a4e4985be008406b4e3d892e1b7271dcd3b05bd1f9e25b8045099d02fe3f380bf0fdb148c65747e98bbe0e1414340bf85d602fc3f48e3b01ea144428b84f90c5e1fb43f987c9036a39f271dc7e71c6f146c2918cb69c2b0f8c16e4d458ca2196435e47e9817e146c3f48d451c1b17342a34d45817e146c3f387e901f6148c6228e3d17f91fa663f81b11c2902fe05f81a71c191dee0238e608a8312f433240bf85d613e47258d451c7638dc28d87e71c920c342408e65017e1dec28885170e62150410a477b890213e431787e90fda205c3f987310eae1dec1088351084210940aa829f07c60e1473782df0552008400d8089186d399627c8cb71cea18bc65087ed0fe61dec1c584249c6f38ec6a2851b19fa3a0471b4e3b9a8a1f9c28d8e0d090238ec0788e49061a148c7324e6b82aa01da734c2ff1b31399627c8bfd0c5e1fa43f688170fe61d5c3bd835108420aa41f18ca105fe396e12782d69c93120427c8e6a9c77120427c862f0fd21fb440b87f30eae1dec1a88425053e0e141c58e6e9c6b056403b4e0d8fce148c64b4ddd849e09fa6a2ce6905d60cd427c8d45090238d440b8757069e0c3431787ed0fe61dec72b842099af06e472d80b28ef3205c3bc47f187ba12b23f3c51b0a2e38ec70680db0fce348c2888e830fce38ec706851b1a4602ec27c8e650396079c66b8ddd1c921cb431787810fe1399606d85110a2e13e406880171a860b8431787ed0fe61f2473e45418b7a15023f3ce3b1c1a036c28d85170fce063c7428e6503ce066c66f4e65831e036c068801f002e068c0598cdf1cb714140c34e598b9a15123f3ce3b1c1a036c28d82eb1cb2072c0f38e5b0a2e13ec27c8cdf0c5e1f9c40a87231cca05da72cc51b1c1a38ec06d8e591cb714442e685170a89396628b8e4505d6036c27d84f91cb630dc31784770fce1fac3f68815100a1fcc391871b0f92)) (q (ReplayFast.packedGroup 6 0x36060288bbf178614ac69185a909be0a4c26481110aca23263db87e090731c146bb87071bf61bfc46180951b02348c3b484af1a4220e431888c90ab63b360d985a29193177c458c781002e134241ccd811a46211441c8c30908b01943c04839817a189404a86ff19621da42578d211a9a230c04d80731db63bb422e8839020a20bc42285f3061520e65e18bbf096612d435986b50c961e1c3a981fd066a12ac244883911920d84458828d0625360604a8d809caf3b3c2674d819b021bfa6e8c0f9059a0dba461c2e105e60bb46858d1709560b041b880f9186200b40d98dd08fdb079c66c851f0342348c03580a103ce33640e586ff1a9205dc1978e2d1cad02f605e8cb10fda230c0e581e719b206846c886ff01411fb617687ed1a2d36460d0809b1a9205dc1f1832f05be14bc71380211c59230e05e8cb11dc6345c1768e77017a32c47718d1705da026c5e08bc50e0e37ec1978d390042019c03482d90616230c31985df14071f741df82c50c25230e5e08bc50d62172c71e4823861a035a3f6c2f31d9a342a05ec523057202f473b87a383961bfc6a680c10eef013c02e85f58f02348a05ec2b9017a39da2f6c77710450ae617687ed1a2d02f60d985cb0572345c17687051aee1bfc6a687071bf6026c5df8bc3017a18cc31785df0c2a185c2d1855b0ac615742b28d210f4637d43dc8c3100a2359c2f3830d04ae1344185824b80360b6205ec0350572345c17687030f1e1bfc6a48d4d0e0e380c733809b012a07f45df8bc30d661ad446184fd0c2a187c2a78d211e0636441868e2707c63bcc66c8f0b07f20fd405e830b143102f6188830f061a011425b8bc1178a3c2400f810d022e046c12580bd140617b42fa86648497095c5e08bbf17862f1406086e303c21b9c12587370f460f0408883bf1a460ad4303824c9b2303146b3834d069e016c02c8453079236442434f0b8e061e3c01a854f1a42011425b82b91a2e0bb437f8d4d0e0e1d0c733809b1c4e0fd40bf8f091a160c2c16c82450042099c14f899d04523882784cbc1177e2f0c5e2824f1a6600ac691804f1ab6355408880c107820c3c188864b1e0f07843994f039a2e0bb405d809b020a3c0c782c30b1339153e2b184c6822315742b881110a9d3c0e05d809b020a276c4e985f30b2a131c6904e8d88ee3a3403b48c38d6a1acc15c8d1705da1bfc6a687071bf6399c04d8095177e2f0c31687a9096a002c25980c11ace1edc3d1830f06221ee425a84af177e2f0c0f087370782179c12b838906160e5446142b983660ae2780c1df10013bf6007826685731fb418e8ed91a161c146bb87071bf6172c77e82b90c66168c2ef85e50ab637d469042b981f22f045e286b109561b64120836f0d8e058415c4efd8b961bfc6a68c311dda0c7477e8eff9dde348a77ec0510fda1c146bb86ff0f2e1c1c6fd8efd0b4218cc2d485df09be17e43054efd8d6212ac36e4efb8bf2137a77cc76b0e193bde39c881e9deb156c2cf4ef3821e05e2778c02d01393826704809e9ddf14ac7174eed98623bae02880c09dd30bb471947ed85c20bcc3f68d0a9dcf14ac2714ee58bd617f42ee4ee381ce0c9429780d49dc305a411d4edf80a23b760ef80c09db701446b34eb78a5a01ac7024eab8a5a01ac06b429d8c060a7273bc0351ad939c66b680011acd3996163808e9c93092c3b34e3183be1f54714c007018138260358e089bbf348c164c06b0f010ae615c82c9077d3756296806b01a1374617082f305da342c68b84ab05820da41b8830d063603e4658809d1862372602886ff1a9a359a6c0c4b10ed134ce03284b91c6134a60e588009a4f0f8c520c52f1c9120762918cb090330c6c06b4817805a290240ac05f1b01203604a8dd0900b026471446e580721b92401c68f1a65200601a8dd48f9314643e4475b8a321d6a3ffc2eb1d6d07de33781f68ffb12bc73847f98a4e39623eec52f1d551f6e2e3853e8fb31a246e447d58132377a2fdc6871a4d132634385fa898b12bc26244c7895e1322261c4af09850f9625784c686ef0ddc1f246958d061a52349c6830d2515ce344857289bf12c426f43eb86ee0faa0bdc09902f505e604c817882ef02640bb44d98962136226ec4b109b905d604c8174818b025c062438f86ea0e3a063c097018d030604b80c089b712c426d47cf889e34a204ec0950139028604a80a08147025405147898a5e39923c0c52b1c111dde3c487768ea71e243a9474b8f121d2a39cc80d0e711ba63c086e88eff1e043bf47458f021d12396c7810e591c7e3c0871e8e2b1e0438a476d902e1db23b5c8170ed51b8640b86e08e7b205c39e479f8fb21e7a125c7f904951ee63fc87dc8f3b1fe43ce47b790321ff2373c8190dcd1d3640e874c8efb1f543be46e3900a1b8a3cdc8050f351da640a87688dbf205436f47a7902a1f3a325c8030c951e96400864a8f471ffc32545d78fb6175a2a7c7b90a9d1db63db854e89ff1e9c27f476b8f4a13fa3b4c7a309fd0e963b683a48ecf1dac1d247398ed20e9239bc7670749092e39c824a8dcf1cdc12540158dce0052370c6e100291ba637480148dc71b8c00a46df8dbe00526aac521012e35526fac4b71be937de22f86c09a5b12dc6fb44e9897213a2270c4b909c127de1e689f68ab312ec2ac44cd896e133208ec38302390e661be83988ceb) (ReplayFast.packedGroup 6 0x1f0c501c54f09fb187c2d140af8ac600f431186210b463ac42a740a9815a063c05e8c79015e06e466c810f0152025c50184fc9c5f3a042a74d8f80a238523bbc0150066025c25780bd18f203cc058830503b3342c2f281d90a9d0a8625f856312e619f42b681238cbe17da056c0bd18f2048c00a80bd18f202b4618804101da02cc05a818f03720bfc01e8cd91a16043c2f2854f0f1635243ea40ad812e005425780bd18f200cc02882a10036011c68585630bca131c3c9878b0f221e5470187430ed235dc37e80ad0eda345c154807702aa1ddc1738f188eef172c2d1861b0c460d4423b823c8edb0bec2d540ad80a2063c0dc80ad1c2a336239dcd6b1c5e348a1d2c60109c10a8605e8c79054202cc0798d170ef6342c00a85e500a200cc2a7878b0f2a353437e8d671ad60c3477f42a180a200540198097095e02f463c818f0372336470a82e1014e0bec17f8d171a161794154854f1d1a1e541868f1e83b31da43c54015817a31e400a8123996214bc7294015817a31e469080490a2600540c78839017203cc07682e11a2e30c4028877b1a1600c41548123002612c4691852b02c2099c39d8d4d1ace0c3471741618bbe1fca091c0bd18f2063c41c80f301da144c02480b905c21dec0ce8cd91a2e30c468582a90062014404b81610dea1bcc37e873d0ed6353430a86171ace03041868311061e07840ec800f0246098a0ecc73d00622f045df8bc3178a0e9412282df07f2133c26685df0ab619f41358389071a1ccc325854b0eda0444332856f1a46176429584e082c3345c6188d0b055200c4028809717822f1403b8125023e0e9426784cd0ad209142ef867d04d61cec6a68d67061a0b7c1fc8776802b02f463c8d210092144c25b8bc1178a00542588d230a56180428684cf099a17bc2f485530c6e1aa43324015817a31e4690851302c220e402480b905c203cc076877b002a33646908bc1178a076408681870b1e164472b41d99a2e30c468582a90062014469081d90542224e68580971862014468b82a9074a091418682df07f22f045e287a1899e13342b4867d0eef17a433241d99a42025c02882a9074a09241238031177e2f0c3b587a90ed21bd438687990e3e1d143e1807700f6359c06081d90276057418881290e66167c3f287a1099213cc2d484de802b02f463c8161107203cc68b80ed1862144c02480b905c21dec00a8d0a874b00c436f873b04ce177c2674015855200c4028810f04b20054150cd670e1a1c4c38787190e7a395470186f703b20d3403b861b0252168a00ac617021e0aa40188051012e2efc5e1830d06220c3c78f87cd0b96005412282df07c605e439587271c061d0c37b871b00ee07640aa8129047a168c23b861b06a1005608782a900621b7c00a86f302ae01da12cc0970ed61ea43868f1f03bb0c346b341618eee224c6188161096221146914161817a31e44498c3101da362417f8d0b0076144c0248e091e1a345c17081b919b2043c0fe8bc1177e2f0c5e28d8f0c2a185c0b08311061e1f542e587270e3604d40b483a50482022c09c8063092d076601d8f1082c3185c30a810f054205840ba8d47018d058612382450076043c0fe81d903ba05840bc872b0e4e1d0c38d8259074a3c4613581350bbe156c26943a58e3600ec1c4838d0e660e9432586ed0aba057c0974259848e00ec1538259074a3c44096416187c60f9c16f8775065a0ca439c83c11ab60efc0b0808a8543185c01d810f012e1ba436f86e10f9a1cec38680c703b2077400a82a104ce177c30f8e7309a53c76032802a802b00ec08786df002a1cec3948ef307ce1dd439c8389054e098a6c7c0bd18f206e466c810f012e363a786c0bd18f2224c61880ed0fd9224e05e8c79037233640878051005e3c3468b8f1d014e3c9470a81df1125385608780971e4e0c346b3870d0e4a1b8477982451c293c9e16c82db048a0f8c371872702f13c8e74f8f231b313c961738d0b049e0b6416e8f23861a0f8c6b38d4702f13c767868d1700a202f463c81b919b2025c02485131b120b8417f8d0b05523a341868f1d09623bfa746c02f00a2359c389870f1c061bdc2e58e8d06953c76017810f1e3e1f343d485cb1e461c9478e86e09e471bd43ab807702aa090426684770ab60d44790c61b0b453c7e087872d0dd23c7677982451c713c6e019870d0e7a1e34135812b098d3c66092826a9e2f3b5c1f24f15821e05d2789c169012136460238d909e231bb40af4f0f8f86167a786c0bd18f23b9607987ec9c13156c2664d9185fe02c26c7c7a914071cb43ea48c3860a0b041b848398a26363a3f6c2fb1b111e8e0c780b70162141400c8187033a336227ecd891a4212bc3d442b985c20b9c05c80471a1502f604d80bd0a2e13f415c85230fda32c227ec0bd0a2e148c6588ee31c12345a05ec2b91cee02f40e586ff0f4632c40f38d9119b102f604d8bc1178a230c05e852f1dc638fc6188e330dfe1e5c1978d390c760084027806b00ce01a42fc82d91a460c2c26e8a0309da17cc69040bd918602f473b425184a23b9205eccb1017a1bfc3828e671a9a1e5c6bb8839036613f2785c56f1b03172c2c544fd8c36185c30a84fd0b42168c2ad8d8118623bb62de81690b1936062ad807300a23b6c776830d1b0218ec78586011a453c2e2fc85bd1e13137c781c56f0b05))) (q (q (ReplayFast.packedGroup 6 0x43c7b349e7864e3ab240cc5c10b3d20362c8850c8beb30c42a68cb1101a17d469084ed1bbd17d62fa8c310a9a32c46ef84b100ae279c63c802d002633dc0d6809d0e0a3974381871b0dee1bfc2a68cb1012a2f045e28159039201dc1548ec91a2e04345178187030a141435687a10a12005c40c4a2f802633dc0e585c10425279e63c802d002633dc0d6809d0e061c6c37b86ff012a336402b84b102b2043c7648076901b30c463c801319ee06b42a68cb1101a348c296806b09c617044f3480d98f200b40098cf7035a027438186f700ae3ad22facc79186215346588d0b145e348425785f500d6348c276880c8beb342c5178d2118623dc427685f49ee3342c7b88a2f98f230c4016801319ee06b404e87051aee17042cf855b1edd279e0ac81c913ce15fc5174f7384de00aa7b8cd21095e203463c4f6f8be634b27b6c29f0c253dae35f86da900b073c4024f69875207d27b3c1cf02e93b2676486de977f06945df4f4786663932765c06700d20efa5e1c1ef1d952efe7a3809c941f0a3c50785fa8a9b31e401a8c79002633dc0d6809d0e0a35dc72e86ff0f4e35345df8bc31ece15327b0c08b1ec2023a7b3c01319ee31e40d6809d0dfe3d966a68f548f8339d4109454d8a4607542e08f4d0b6a16dc0628213042a167c02d805908be0f2c2a687330f8215ca7b1c1cd015605d27b0c2cd020d3d7e01082849ebb3d341098e5d0e213d6e021808b011e0afc0834f5980de0efa7abc6ff1a9a3d362918f4c9eab01742908f4c9ea703046a7809c9e9f3d3c04e4f519df618ea76ac24f1da93d3e37f8d4d1e9b07540604f4b80a201e27a4c7011bfd3d1e38186f71d693d1602080ed01653d0e300860e9e83373c2a74f3f8c0a139a79ec2e51ad9177612a85dc9e7715bc2ad85889e5f3cbc6aa4f3981f2024a39dc0430e753cde29181df018938fe070852f142637f471f4f3581c2017c799c52f1c0938b62978e2c9e63373c1f24f2f8e1a1c046b64f2d821e06643ea4f2b89ba0c342fc863a9ddb13b47764f29865e0b7a0eec52303b93c962c883f903153b762918edc9e3f148c76d4f1b804a0a0a729c2e50552394c1444dcd89ba37346aa4f199c663aec7154f1582d6090a788c4af10193c360f380d69dff163c33244a581ce3b8c1928a1303d607a46fe8d2b094a0dba776c4b110193b860cc8f149d1b0b946b58e539d7638ca406c1b30ac6203205ec70d0e1e1c043c686f7017a38ca717c63b0bf2137c2b7858a854301141504d8f8e0202823f1c5cb0db91d9e3f187669a97034403383be9a77095416e4a1b821e285e38687250fa902260b48088942b1ea43968174939f15a42b5866482cf059c6a549c59cce027215cc4db098a09763cb878a817b00e4276828904ba0f9200ac46b1d49004e05e8c790026005415c48938ac6131240ece2f02911e8e023830501611cee16380888573004c28b82b919620cbc28f80d300d6348a15cc52300250a86032808a802b036c40e4013817a31e400a80131962079c06d82598a5e0cbc069802105be0866759878883b3172c2c64149821e06740ba40a98d5a0fea009c015039602f463c80a901da30c4775870d0f1a004c69080330292342c2f2854e8293005405e8c79015203b461880131a42086c5e08bc5008e0bfc3bd824f1d3e3664281846d061a0ca412c80c7877e02b60a4814d0055004e00a81cb017a31e405480ed186203cc68b8eeb0e1e1bdc3898e030e1a395439e872500a2086c04b851300921dec15c8d0b055200c403b84cf099a177c2ad826b04ce003c009876b024a168c0ba861b19b2224c1a640a9802a072c05e8c79015220e469080ad1862010405882e105fe342c01f85e50a9e1e4c06387430012013c133829f0119031e00a81cb0f1602be6a680c0815b20e469080ad05c20bec17f8d171a163bac15485e51e360a82056c8391a4200cc02880b10036011c16c8d0b061a17940638dd90a9d02a600a8097039602f463c818f043202a439680ad1a4212bc72b87a8815b1ca438881cb00923bac61880ad009e022a056c1cb01571ca438880c08153063c0dc8f1519b1005605e8c79015a140400a8e531961005605e8c790152178468b80ad0a0a140400a84bf007a158c057819d19b2061c0c4811702360fe405587a303b20bfc1698d0b0bca153c3c887951aee1bf439d8c31138a2f045e2859d1dda16f431d8d950c0638f24e2c61b0b3227142e589ce938b27143bbc67d0ad902ae057819d19b202a4056850503120fd40c38117004a006405e8c79002a2f045e280ab05b20c3419483bf04b203b46184259807a01446b3870d0f1a153c2ef85e51a160b1414141d9815e005401e8097095e02f463c81d90f4502be00a80bd18f202a40568259015e30c407685cb1dc102be0578563007a141425f84af054202ac6c78a1519b2061c0c4811b07f215b46ca867d1436187c50b42a192ce0bfc68582a11a75178607982fb0eda006c0584259802a00f40548097095e02f463c82591862010407680b103b30bfc0ec4259802a158c01e80a9012e02b428284af177e2f0c02887771a2e096466c8187021a1dac3d487690e1a1c7c374878b1ace04bc2a78311061e055c0ae85e50bc239223bbc0a9017a31e43b6801b0eed02a600a80bd18f2063c0dc8cd9021e02a43ea8e578ac600f43938d490f1e) (ReplayFast.packedGroup 6 0x41862788536a0bf0e2c4b54f5f802e3d7a82ec5211ff9416e28e8536a07b011c17f80b494eb0bbc0514a718cda1a4a537c0511f5201ea0bcc10f006a40f40bc4a6787162e1a532ca6514ea29b41ff8a7094cb2994537840b14cd2996202841314c94166759863ca0a300cc78b9050a0af128c36e5055894608fa3a9c7530fc9414e0a2814100554146278803300f1413e1808012a09b00e46b6504b8a3a359a824c329065a0efa2eec5e90bfa1772718cd491a9a148c71850478e521ec26dcc7010f5a14e20afcdb902bd35be1f28d6f04d54116028805d17d9410e0878c38a0831804308503f829600aa81ec7290e0a028a81dc681073540e6238846d05bd364e19e828d1b2540de28e80c4a06b0bb417382eb18c93b5e3378ed68feb202c3fa50338a3214e2818c68d0d1618da817c05100f540b628280b900360b72815c19f014140a603684e4a04f01447e146e5895e1b92812c5a90a6d285e50b8f3689b3147c26c50238a4e14fa810c6410a75407e30d8768815f014405786fea03b18b42ef84d0a03706ec7f65019808203b4045501783663fac80acd790b3d404e7f784eb20231eb4807c78d1019403628d876aa00f12ac0b49006a0170c4c3a68746a013017426e500781f2090a802c18305bd05360a681430115400e01c8faea003022c04682951f053ffe6bb85a49ffb017426d4ffb808a20527fccef3026a102c2d14ff78d6e168a7faceb10b451dfe3bf87cc9fe71cb43e64ff19bd214ea40bc02d00a23b6c0608e2b00f2117409d8337051a205a7f7c4eb1f413fb628283ef0316009416e4feb806a06cc04e4fe980ae136a7f3c0390139280e25780390ac606cc04e86ff0e061c143b4878f1aee280a7f2c3ef03153f8e2978e6e9fc319ac3484db780ea36da7efc13b040e057a352c6a50a193f7610f80cd03f13f6e22f86849fb30ccc0f580d49faf13ac29b4ea588c63a927eac06b0a5a034a7e9c06509c615fc0454db99b721a4a243c453090d3f462238df29f9f05f41fd4fcd879a1a4c7e5cdbd090d3f2630f87688b0f172c2c34fc789f21ebc29c4fc58c821d6a7e1c51d0a723e946b34d7581e602da507c7030e021e3c6ba8a0f07c902f605e8eda9da7012c12785f31da53f0601b82f31ad93efe000809c9f7b16fc29b4fbb9f361d6a7dcc8c9099136160238d84941f015c37a879900f201ec26e83cf141d1d863a487609f6f019c2534fb58d2636f42424eb5805e3ad27d9cfb11bd23e827d8c02d1f5f06b404e4fad9f3e14da7d5c16b02c60efa7d4c0af0de53e9e05787aa9f4b1c543da4fa38f5635347754fa18b8a14da7cfc6fd0f693e7602b8bbf805a2efa7cdc79b0f5d3e666f48d6c942b043c50a4f97869a03147cacd4d0ea93e4e70183509f23148c0ea80c49da312e47684dd99a9a2f1267bc0ef0f452016019852109da3bac6ec83e48a9b19fc40240138a9a004c0d48cf69f1f002403d4d6b89da00cc6b54f8d8d4e3a927c5cd6f04cd3e0606e82fb1f013e2637e807a9f030c6c069802105b135ae6b585e51e2d30c601f85e5098d2f1602e852101812f062bb84e2900b09ec1cb454d900a15346188bc51782391602f804101b2023404581651d8a14bc691ce4508e239ba690c5b50ade138a658c01f031520166588c31100a34840098cf71f02348c032852303aa158c40c85c10f861e9c2da856f1dcd3e067c08cb0902b14b403284e5102a138a517c041145d3e0602e88051a42004c67b85631f093b5e1e386929bbf158c4068d178f2235dc40c4cd98f4e1f0a618c8051a42345c0098cf71862224c6ef4a018f221e5438e86fd13a327440974893807a015c276889293a3001c03c46ef8dde0e3a449ceb51dae203601e8892900b15340098bc1178a144c0248805101a017c06c80b3038a02342978e4503da07bc76249bb9376272426b89d0901b15342898049100a203426687f30cfa019465884b7002633dc5e08bc50a56138c27285510bb219942bd850d0b2207542e081c503e62802406c54d0a2601240098cf71962348c02e8f86900b201468b806b0a5a004c67b8c310a9a012428984b717822f143f984cd09c613942ad867d0aa217643328f8b101a336268bccb11862004c67b815900a2342e0ea85c11eb920166918c310a9a01242898f89100a345c2a68513009213342ad801319ee015c0ac802f1f02342c15480770dea395440c4805900a15327c5c159005e043c0e7871702913e266188d2300ae15340248513002633dc6588f87899a156c7c2c8191e9a1c543e64f819c821532402c0dd10093de62f982849c130bec05c4c798092144c517c0ef100b0bec05a454d98f2004c67b81a518f23de401b801319ee153404e87051aee17d62b188188a9b31e47bc80370a9a32c42fa88051c123484022809d0e0a397402f8e070a9a32c42fa805f17822f140f681ef145e3b147bdc155011d382663c801319ee17047048d210ac6167c3e68e671f0239da704c01319ee170428085f5008a38242cf87cd1cce3dea762c2bd1d893e0e0b68165077d3e067bc85f50a9a32c463c82e105ca345c18d80e31ac20b627bfcf670b823df66a48f0e9ef731e40098dff19ed3de66858c79002633dc0d28dff0e0a35dc2e0859f0ab6158c7b78d20900b31e40098cf7100a33627bbc4c112353dd60be82de9ee3027437f8d491d5b)) (q (ReplayFast.packedGroup 6 0x5644e88191021e1c5a816c5630b3d38d613380091c693fb60e785b49d0f0c041f781bd1fda40b474380b88beb06a42fa51a181321da28cfcdfb0f6642928cec46d03e9466e1f781f49a47017c06c80411a45392e0d785c121261fec7255199835608528cbc05f0086383a190c32101aa119c1b64f7384fa3dca78dc0191e3546560d085a089d31a34347806b09d1464e4068e810291373e6e7880ca32300e48c7cf990a71463627884eb182d462e34684e8a31306b440c5187a2ba3ab28c2c9d11819460e0e78176a3030e0c1bf818aa2ff13ac29c517d89d640ca8bdc4770b9608f28bcc1cb0d7e16da8bbc67f1be53bfe2c88efe802b0b7400a82d8a2eb1c043d690a38b86428a8b9cff1013945c600e802904fd0e5e33f83969a9737f46a5516f8d1e053c1df516d8d1a18328b5d1270f5545a61f28df19be244c27c5c03f1f15364e1e48d92817b148405e4f63832e3d8a40ec03d10393ed61a48fb49ce3147473850ab834242aa537c52314dd41de83b81f29fdf14647f7505189e241420bcc19902f13dfe0cb8f7e822312c40884ffd8a423ff288dc511223542de0cb90b6a2cf19ac349502b85ea40aa7eec4711fb9175e25a85d68dcf0de4373454f807a153a0fbc37503ed459607e8f5ca1fb036c87e50098a424022847c2fd211d3b4e17b8ed29fb314bc7ec5163833a3bca4ffc9ff07c941d60249074a0e3144c838503b87b240ea7e8c67b1fa145868ae8538a2bf1b7c379807aa2bb37c41f2515b858e02428acc31d06d9427e18e909e9b8b371431b510b8086442a7a0c0391e823faa8abc5bf0a75455638091538f5a42928a8c51d095e025c1bd837900a213c401985390dd21ed28a7c563186136162898d849bf301246fc514d8ab604ca8a5d0111f41452628c84ef2119377e0d48ddea28f0be41f6831905ad15260728548a28b1f347338fea9b9f373c73b51439f06023a8a0d0db1bd243e289fc05f01c2371a89ec0451abd44ee29284e28eeb202c3ba513980520b6289bc4eb1ae541e60789078a26b061c28480d0a26717b42db4e3b80a238ea898c51b1f793ab628d8fa09c0301447a64541897615024e8c1911d591c7e2e284f10066158c0ac81a91c021bf438f89d0a25f39542cf512da1ce3552895cd590b5542762f9909ca25315ec27051278962147c3b451258bbe132a3d8c59f0a3635dc3d851238a4634824f2c15913c9448602284cc9f4714747d18fa083071e2c3ca878f1a9a1bf43d78d6700f60cfc29c40a9830602a27c5cf8b07c9447e0328dc69ffb13b47fe50bd83aa148c2e090bca23b14747d050018a4603027c4cf890f293d762878d5081c7017c0718e789a6f07547ae454980be34dc80085488bdb116c34f83e70bda1a1288dc5cd01ea151288cc31d1db1445e3408df2a22b0a4c6e5511387a629c26d0c7711b413ed61e4866f8cde3ed2888c6690d25443e14682aea21b19ec1cb510b857e0a0a884c69b1bc902be0578ef0a20f1e0c6f086849e6f3e9479b4d3f9a7e09a27e6c6691f9942ae8558dd3014144161eb867f04ee0e6a881c2c702013cae2908f2aa2031bdc03b50ff908600aa87ec1e70372335c059801f0a020342800c47120010536046814d1d89350e0788d42a17b42f42da50fb87be0efa87cc1ad01413f8e1978fe2a1ef010c1c882c304fd43d602080ed215d43ce1718ea2a1e315442bc42e985d243be0db80a09e7b00dc79e405585c2391a029c05300a943b6035802aa1d70e44162827ea1d305641548076a1cf0c347344a1b94363b7e2918edea1cb3e541a640b7860202da86bc04721ad438e18080b8a1bf077c86f50e18a2203d405950df8e1a43763928148a1b7171429d50d9808e0c2405a50d7861202e286ac05709de3ad26abc1a91aad434e1ef82d0a173015c27790b8a1a314b40358dd509c6433e0e5856f0b6943361dd82d0a17342e43ad50cb87b20e52864cf490f59431e1678090a18b0fd416b50c38ade13a2860c3e31d3d3a4e74985a0a17f0bec4b34f8185f63e020e8c05903a203027d4cfa900f139fe00b8e7e9dab010c76a4d6581fa01046b250bd8fae1c5406050bb8a3a014429c90b99f3e01ea85bc1cd02ed152602f85489a8701046a150b58e023faa0f2c11703ca061a859c3d707293c8e17f8f22a1630c04857c1bf016142b617e8d98a15706840ba50a99fe23faa853c0d7044e034a852c5bf2147146c29d50a18a3614e2537c1d514dd427e1f782daa13b143c75c4f2b80ba35343cb8f2b1acd3e0606e831b1f02092c05a4f818a023e0284dc48106a1426628880f71b09425e0cb8174a12b010483a5093835e170427d5091806613c42624d239cde348c80048c98ba2185c4648dca9a431e9c6a685c11e9a07540278d20a11f093c1f782dca11b015c26e508b85da35b2844c4c51d621672843c0d10482019c0348496a10b171c2a346518ca215b2841c5c70b1927162d089c50f99420607f8546a0ff046c2ac507d8be6133a83dcdd30139405680a80a0a0f314443f75077804a045c81c81f89e7f01bc79f4f5980da3d6283ac513099941ce04383df02dd067e0cf8e30a0e301242694fad9f5a01e2837c8030b05015602a8764a0db0abc6da8692a0d739f418547b18f6214da834c35d05b137ae6f5809ca0cf064c7f3506580d614b427143a58a560e92831c3650c25) (q (ReplayFast.packedGroup 6 0x3ccc0108023097e0b7c16c82fd0152145428641759d6e0654639913f17de2c3458484bf1f1631ac1648c7f02ea008c033806901920e447c58c6b02e2290472382fd04310e4662a851504a214bc520850d07f20fd42c78665077e27ac2f88e2482eb3adc0ca8c73227e2fbc297817518aa079c70341758a3e3e2c6358033065e02645868b09095e34e40e581eb03d2089410f89eb1c160f841c2839100261ffc087819b02ea1cac3938729049e0b7c3be878f09fe0f8c211861f07c93ade0ca90c71d6e47328fdc2c9185147e68f98ff302913ade27884eb01b647ac89f90fd01b63adc8fc8c0a9c27384c31951f98b7e47cc3e18d4923ef05246939162a3eb072c6ea5135802e006406d81e7037244d28f9c563033a167a8f8c78b101942be18490aea3df0bac35b8632a3db1eb489851eb802e3cca8f4c041227d431e0ca90c72399479e76281670121431e27884eb097e0b246cd8b05160238fe0708169218e38fa8eac64123a947967d5858ca3c714b427251d79d66389a760c2fd1d65382e8d28e0a8e770af48b7858a8abf3f6450981670e750cae070805f02d21cea0cac55f032a475c760832aa3c33a1c6694ec19d82377c67851df88ee1082760d1df1bbe3b0c8f047378b82424c0d78ec08dd71bac39b51e19f1633a27c7d18d07c93e2e0198d730bca0b9c15487951f161bf47c74d278396349a500c03302b220342b181a91401477e6ef8c188657475c19551dda11a14bc8edc5f923b30cbc31d477f8efe1092702c52f009e38128ebc55f239947568088538a3a71ebc89851d1861a18e27ffc80d0ac606a47ff8790a39f073c2db51cda02244c28e1c9eb0be218328d8ce87199145e6297832f0f1245e406b51ad839605da8d3c3d705a146362ef8e17808e0bfc70b514b8d6e390a84dc1210dbd3f1e02780d293e319044f84f7b8f6e1f842fd4195832a3d1e297868b0d1a0cbc31f41959fc60654195c32b18c139960218e64832b3f8c0ca4eaf8396464a50ac09914293a8e2f28f8a9d2f119c21e84ac9c730b1c7304117822e00aa5dec37d07020a12571c641137d0cae2af8dde864f017c75342c38ade162215ac2c3056a0efa0cac55f032a31641938c630bca00fc8c34327865e065462c855f1d5a1eb43c682c700be2ef20cac55f0c82065428c83271c72315c5718d72864f38e474b8aef058e010c02f83270656450a74bce39058e010c02f808f15de34e48d28f8308da388a71cc1950abe14648a54bbd9a7246945de4e3582860efa20ece9708392ef6163804300be023c01e83e50bbe093c142837d20723e0a0cac641108a157c0ca89f118d106561978194972b0bac7514195908a317c320805f1a72072c8518e4705c20bf463b852f058e010c5808c5f00be469c0ca8c5295c71e3c3d7917e93ff0bf472341958f6a1cd43d98e030902426c0ca829f1ef608424f8cd73007e1794173878f1f8e27fa36bc7ab2145159e2b38eab08ce11d436b456788e6119436b455f8abe159c27487938f262b9c2768bdc8f2713c42758ae289d314b427445678abe159c7f18b0c8acf1a3c346805f09ce195c32683ad097e13ac5828bad01b2398416385f7172a0e6c2f282e71356266c1c583011779157e71c855f13e2159c3ca86fd0f2235dc3c58d490f260b248dd8ec30e863abc276803319fa38d46884eaf9832472c8c24e6f85d63aba722d093002516d62e085b49c6b0aa42f282e71c6938e62af89f10e5f0b24397455f8abe010402f8e391c1e141c1978e6e9c7339142afc9f1059231fc2b3878b1a92157c5848c611b4a274462a417b9c7205ea6d2c52f065e393402f91c303de07b41858ec507de0b7c00d82531e8d157e28f8b0918e6318402f91b50abe31524f8c5670f1e1ebc27884eb1b4a0b248c689f1185136966d291ac93e319048514567897e159c1d983a7076219543308da516122ec45bf91b115ca13b45ec84b900d6383c0238b970bee0b440b782a90bca05644f851b19cc20b1c8a78b969b4b13c42758da505922b7a6d2c6610caa12fc02f82c9160203640208e611c1e0b1c5c985f70bca211a2b3c2c92362159c6d2872e8ff7085c3fd85a49e3727ac78d4da59d8612fc8e684ed229e36928e6d14f1a21472e84991c99d0e004a8e3c00f026947160cb859ea37730ac2768d1c8e5f2fbc2768c7e8acf39142b346ef9a92274214ec2530539192e19983311f05159e16491b1237631cc630805f0a3e471c62a91c50abf073c04c8b07161612bc12b8043058e023c0aa803d0322043c4e887270e52352438d84ff0e5e04bc09686150c2e08442b3855f0c96120424186eea38f46c48da91c5a29e31aa8e1c05f0a5e0cbc69c82d903da07bc00d82531d8a3d1e7a3808ea3830af48dfc6030c2146be12791aea37b17040d485631e1d46d629791b4a377391463f42d785ae032c01549eb856e27aa8dcc7b321b546de08b818ca36b348c16391a6a36313ac27882c9097e46b46cd918d1852146c32085c321461eac3d391b11816073c2db86bf0f1146ce2ad81550b1146c632090a30f5a39547439093185d46b672284eb059212fc6e18c710c82428c3d587a70b86146c29791aca35f0fbc17e82d6a35b0cbc72681cb235716dc8d4c6bf0c79469e02f8043011e0b1c02f8f4706624696301824c9e8f05b47c18bc31e8d468e39289d08e2f) (ReplayFast.packedGroup 6 0x123c1b352198d1a184290bc323077d48566f49002a42735541869202a4230b3425091faa41f0e14211520d81d642121b5cd2b06d5482e69586129c170df47055209863a0b7a8d6cd6d0e021eb437f8d4d0a3a46b4775820720b5481e18e863ca40b16ac0108d38a34b1e5c37f406980d246926e9cdd31de1480e25083688e4f1c9c6ff42bb9c5a0aea6e8c4ab1ba148061bf838105bd47fe5ec84ed15c941b61e8906c9c5b38b401083251e8e12941bf82dea0f741ec73b51fd8a461da2548c563152147ee18e82f906d147b617c85aaa3d71e4438e8136a377008400d808a9dab0afc76a42b385660c5c1b34fa980a23ea28dac68b0c7146b67198ebb1e9538161c580129b9f1a2c36d42cb8f06122a15dc5ad21d2373c16584ab097e192c5738ae50b961b748d686db0d460aec3638d2b1f5616342c586790aa2053c332824104aa0d842d547fd8a56180482090291c0a34aa165d0e91b9e1ff427582ca95bf15bc2d942cb85960bcc5078c20859712ac01c84bf1ada1c0c3c791b505760b2c2e584bf0dba1b6c34586c72376308456f8c311f563a3a8ddc6010f02182c7ac86770cc217da8dac4ab235b172c7b386dc9d6f283c5fe47fd8ffa147401c8095095e44c42df87ad1d6e37ba3fed0e91b9e1ff45fa51359f563602895ceff031943a616087ff1e81420635886dc9b9f192c78884f109da373c88c908105c20bcc8958d10a1371bfc7f55081a23201442558039097e38cc38186f70b961b747b3829f00ee05542c68d810cf215442b64f678bb219dc3094dcf9e2213b4278864b1b9d3a367b387ea9c0b0c8c36386388bb3184c30885d90bed373e5078cb6977f0bdc1b44a0f8a5618046be464b8b9a42022a2c5070a0615122afc6b10b2a1b7423b82168657017c072872a82eb17042d0409f80be03842af40558592015404f8175177e015404f81751b9e05d402a809f0c96347419591bb185600e46b6851f141d373e6828da58bca3d02325c055013e05d43258bbf85c20bcc7238d048c972efc197864a977f05d402a809f19e2013c02f91bb177e30aa325c52f02ea026c069810b00aa027c67881750a5e026c72680391ada1c0c3c786ff1a922ed45d884bf13a2334c8da81ed03de3414618855b23823b147c186130c2216242fe85790ca617da20ec5cb0db5027e164809e87c3158c7fb4195894606ec11e409f832a027c0ba805505da192c01c908b0e061e3c37b87070e8614bc04d8f47065e1074010804f00ce01a416f82d906fe0c2c1f68429085a0efc7d583e1053e268403b8d110bca30c4094826a883b035c0e581e71b4a3a3420e4da59002332a325c64b00aa308c2f28f4102e9027e0ba80951c8e0bf404f8a02934313b4144441d81ae072c0f3880119bd084684d8078832b05d4325809b02163ccc10881750072015484587030dee00840278195083a13b467e90e91a21107601c87fd00f20564674419582ea00e402a864b21161bfc6a4852f0136306461181a5065e0b7c6d287fd1c9a0f8c8d681948423373c02a864b02ea00e484587030dee1bfc6a4809b0216084414f841d09da33f40ac8e0500ed1076162810b142614bc60c8ae715ca107472680d10666019c4f5441d95ca44d2108cdcf00aa192c0ba803921161c1472e87030dee026c085841d09da33f40ac81a51e66013c03b832f19fa14bc72681cb04220cf41a489a0883b00e484587051cba1c0c3c787070efa026c08582ed1832069479980210ffe131c1978c190a5e39340e582df1c8e0bf41f18013090210728bac51f2341373e0ba82ed1b9d44d65738bc32309192e79a864aa0f71c0c7b3c78f0a9d381e0c9907b1c0d369616f917505b1192e7b3805502ea017c5c18b7f1b4a192c69c816502da2e0c5bf82ed00be072c4008cc303de2f0c76291349b4b3d9c02a817500be39946748f3d1ece01540ba805f1cca2e0c5bf809b0dfe35241978d391b4a072c7708cc2a38715e42c44f6782ea00e47b3908aa2eb0fbc185513586620a72860cdff1ecf1c146bb85f49c0f064c7b340559c0e13c427590c100aa47ea299c38b14d5015616490c11c0e13ac5d68ba91c7e05d470384eb2182015401c84af19de35b437f87051aee44d429a8533012a06b480f85a0a26b05d470384eb218233bc01c805522ea35b202ac2f300a9430632090c0a06740cc37f50fd8cee17da863c6950ee71dcc34250c182ea00e4857d155211540ce3d390d09f3343248514eb78f1a0f94310876a80ab01546814eaf9f3240ca751cd6d1ca31c048f64e259f5608f2705c3d5077d381e78881749aa71e346b947ff8bbe184a397c2c70c251cae0218d528e4f1c043d68eac8723156c0ec4219808e42ba0cacc0d09da0b2466f4175832a05d406d91eb032a05d406d8a131fb214bc0f584bf1e8e0cbc79990b101aa3f54010806705be0dfc1fd8fab0cb6193c2bc856d0b1105d675b8175032a3cd439741eba26a43f20f4d1c30cc905d60ca817501b607a42978e5083d306540ba80db1d6e3abc8f581e716a62d5c0f481eb01b614bc5098fab065e3ccc85885cb092e008412182df1cbe3f3a0bdd0c122c505d675b819502ea0cbc00b8d390396079c8c98c5482eb0cbc75b8175032a31cc89f8bef1e66008429780d50396079c62a821918d635cc17382a91d461e2c0078d4902f508660ba852f01aa))))) (q (q (q (ReplayFast.packedGroup 6 0x43cc05f8e03237126461d783a7095a0dfc1c18a4b1322294c0538109019228240c28a3702e62d02204c409014e28aa3f5c37f06fa292c52880a7132109a64c8825f134505865b38269010a1cfc5ac82e309f248fc027838106fe0df432082df061a0cbc58781611ace1c343898de71c0618cc1a78413080a2a1a39fc37f1d3d09a61348e4116b118be0848ea084d305840428b6705c6190419a83af074e12b435b862f0fd61cfc32e865506fe0df435e8a6524e220e40c7838b248e003c01d8268a4e30df4053838b036a289a923c38b00760b8c31687eb0e36498c09a40859ef2021291fc4b70092383a904c03b247d474e6c48839060e07128d0c04112bd465e72a851d012e17140cb90db0ed6186c2d04f878a3a07347758d4d0f561c3472a8051012e17140cb8f6321b61684008861b0ed53de61c0837f24113c7606286d79a9a1b5a6f5c1d515d137660fc81849487376437f49f589e247324f4c30d05bd26c61c0837d1ef1269e37f8d4d13073b6c4b0c30d1ddd207e817845d051a0f3c3dfc13b0ea11c8608a8ad909de2f2208ac4f10e41044e0e785c30a3600b47038193002204540898ef10dfe1c143808d490f4e468472e87ad23063fb42db86a1042a3ab4227868509de1c9e40f87bf0ae50b5e01a8dea810b2d7c28d872715a2021457b8dff0dfe1c146a48d7713a22cf416b805f248e17d45d142d79a9a2d7c1d783b306fe0e0c58a81f903aa06345e285091a422ea2042c0850e4e2b442989270810b2d7c3938ad10082257c5d482d7010a16f41d783b3162a07e40ea805d178a1c3472a89611a6e04a42cf496186fe0e0c0c78191030a2cf24afc381070612e478e472796be0e041c181590e4e13bc2788ba9174612e44af80490056013c03581a91a162c524afcb5f010a16f439384ef17520564039853115ee042c6ff81a50e0a397410981cb03aa375458a47279bbe2e8c4af872715ed257e25b8159005e0e041c180490056013c03c87838dee474a1bbc05f248d0b5e0428b5f0a620b5c1bb810915a2257c2bd9065175213bc2c0837d0f05257e1bb82d70a62042c5688b5f074e0ecc1be9075174613c40b7878382b227d21bbc2d716be14c41bb878312be2e8c4b08e0f0082430457b496196be0ebc1d9837d00be019458a81f9175207542758a4292bf491c83a805f020d1e0e1be84b9096e23dc5d484eb17450dde16b855b010a16f45af85310f06063c0cb837716791e0e5af83af07020ecc1be83830b3e1f347338783162a041c0fc81d51f0a010444b804f00551e0e06c805f15ee491c8018ba286ef0ebc1d9837f070606140fc80cd24010b5e0428b5f0caa198c0d4837702b22b4416b855b0ada491c027805f1f0a2c5216bc2d7075e0ecc1bf837d0706269c2b18ba3248e011402f84cd03f214140c6437796be06a42de83a707660df44af858102de269c2b18ba3248e013c02f8d3716290b5e5af83af07660df459e81f5039e260a042cb5f010a0b5c1bb85c3075e0e9c25683fd15ee2d7c3c1843d06fa26a44cc82f303ee27523c1c1ad12e90dde5af82d715ee02141bf837d12c227a42e281ad136226a44ba844f0f9e1e0c3b8837714bf05c40e149e98b8626d216bc2d7173a0ebc1d384ad12c302145af837f06fa17144d889a907fe26d216bcb5f0b8a021432a866305ae25845d1856d0ac6270a4b0cb5f07020e0c25b8839009200ac0de804f167a043c02f8b150a3a3d8a16bc08516be0e9c1d98ad102de05644b0408596be14c41d3838107660dfc1c185c5010a297c0848ad102de06a438f8159174627a44338049014e0b5a52fc0d9162a147402085c50352297c02780651752404c5d185131f0d2a3e0878f6294bf195433192471c1e2e8c2b68563127102165af85c50a6219541c0866306fa0e0c0838af70216017c9238ba3242a2ea425c919700562e1c042856d0ac63d04547825f14bd49ce05381c8a4e3017c9238055174549260d79248a4df128436a526d8cfe1992935d0a30f5a49a672a85f48727179483d4281872617c41404efb9df618422acc56f0ab1499e1838d88a4cb13bc60a52638ab641d2930c6b10da548ee91d8702a4bf0b04309525d82922f8292dc5f30c25496602b84eb0f5a1eac3d7878d0f2e1bdc1f2914900f6177c2fc829f0c19495e2758f108497092c268523d839e48f44e852559c3e1b72929c1cf100149461f184229ca313bc7288fea9f3b13bc7ce45d78492175a927c56f02aa137c03b924d8bf20a7c308524b87a20aba924c6b70b493bde33d839c88ff11fc77b513f808a44fa923c4b7008a383a53ac03714e91cb639687d6a48b01149224549808a1522922cf830115490e01d81a7071604b2920c2f505e6341a91fc38b04d134fe0d8838b1a7e028a91ec7250fa216da91dc78f098d485690a8feea473050c0fa5237801e09a291ac2f905b145de8bb827ea18b0c648624e29839a38a484b513b80ca44ea7ebc5191fad48ce08d818aa4630fbc0c6522f834238c2916ce63002948ae0e78c8ca44f2c945938664a0b700e46b687010f5a1bfc3cb8d4d244e416a914cd4d0f2e489a911d03124453b562ef8ed4a3a317e48e85227a0ba48962d48bc4a4470efc18f836f244311a431e5217962635545c9431f863e485a247c48f1ab5487e25086dca43b0df41c0827ea437072c5e243678632) (ReplayFast.packedGroup 6 0x12261eb910c873f12341cf8488a55708e425652a987f20b7a756cead1f4a3d326c6c055222236328afc4b100ae13bc8af46d78dae3d32948c55b0b3935a601882a91ad14816032808e8323073c0c84f158b963c522e8c3cb0ba12056545881480d30adc0345175865e48121b3c2f906cd0ace17b82b29d2f12c48ba429d86520a7210ec21d1d2d1c5e0178716a50b149c948511181be4a123f7c0ed0fdd26c602589b09ff70ddc7fd4fdd87a24442793c1431fb92dfe0428b7e9c2b067470a40c38a42030a764c0991e4d232601d8ec88bc7178c464529f8a52144494f4fa983aa05647d452a782b23e5a870c1b921c14a9602892a39e9a49a6934870ca543171c0094a17821e067450b529f81be150a7dfc2a9005a3cf46a0870300124402787c55b1e1d348669090bd0dfe3efa94ec55b00014a6e028929983aa3d343888e5d1aad4a5e3618636a1bf437c76f513d81f244f294ac1a900ba3e12941c057250541864e781d89f4f14740288fa720c1373631e8637061a17e46e640f781ee4212949cf4d1a9e3ec26a5c523012e35343b4800b1e991f065098fd91a9506464e885c3032205643e04f1589523c52948c4b70a1e143280ed0150e0e156c6fd901ca51f13ac82d528d807213ac757528b81da05a48ad4e4d8f5a39343d5528981da05a42b4808b00c2294a6c5c4a71b154a1e75885a0a50b037402a52838b8a00bc0ac8fac9f1f0a7c3c68f8ea50314e47cf8f4aa4ff1ac41b5c4ab0fc50c8673c8067064a0c841b551ad805a46b2054c52f015149f630486389f6f39e45098fb69f5b14642778faca4f703c42a1428185fe0a04332527985fe350a739c0451ce6133293bc4ed1e5549d63008eef06b61842938c5270fb5496629287da9cb3143c72c40a99e660cbc01080230a1a035405482dea13f0be484f5247808a022a74ec2fd1d3948ee2b19227836640524cdc99d133e18944cd52258366313a53ac1b714e9485e21582dca3c7008400d808ca37311942388240a1e71e7c40850ed98f6017462150e5807248ec05150c985e60bb4680500181f638327ddd0e51acd3e5e0d48d0a9f2b077c0a48d47178900068c481ad1f0a1f340008f7b9cce3eba7a4c3011bf13c760d28edb9b5e37fa751c1b91e893a862ef907087c306d41f04211805e084269bc1591a6d39c602a81049c9b1c946a68e28816f06fc05b4deb87c6458a417c82f133a407c4cf4dd38b8a190486d87ad1af739548a54c4f9af602825ddc0ed107117461028486828b1a1c2e88f7a81a3050c0a280d0976f067462740d381a611c40684b958d3e0f9a5c9c34309092e3e2ab814b02392e36028900096ef02145e84b679f7645225acc2f3006e3a8a1c8c15507212c4e03591e295e7489426d4aef8a3a3b6a54bca2b16292a2e1c08383097243b2543c1691b0129961d98a538af23602528c55b149705a40ec4a3781c601524f7c37f070606e40c247ef8a2606e43f749e589b601e42b789b982aa36024dbc1991ba63b824c6c3b30af11fae2ad87138b7e405a05fc38106fa0b841738af3009617cc143408594561fac042816105c2190405f8713161e14748ab87ad0f561c046a68e708e27170c4db808502c20b8432080bf0e2614ec28c8b25131a05841708b95069a2c6417e8b130552211456149b7a19202fa4c6cf490ead1c4e28e87131ce2031438387011c061eb41a782090a751c4e38687131a9a1c0470187ab01420d3c106853a817f021432080bf15de2ba428e8deb1e391d562978e4c881318d430842698066496205fc269234202fc042840916de2f2432085190eaa2c7c0b081d500ba0c040608bb70e26380c5ca87eb87020dfc4f4475596de010419a83af074e017c06c8e111c1e02d41808754881309a48d08085066a14c4330865d0caa198c02a8409244e1cfc27589f1162510263308655017e021413491a10fd6263412b85f7066a0ebc1d38161060212b4204898f89d627c2204c37f06fa2eec2f2848115162a5c20489b6931b263439f8b92931b13ac02e838106fe19044f48fc28fd7021413491a116ee058427582ff13e22d623acc51920251d562568bb7090220ea134c75502c2021405f873f0eb209a419a83af074e12b41d882d105c227943f582a916b2120432089b88fd70dfc1be898d131e0ffc3f549e5976e2e344d1c4f113e109a619a83af074e12b41d882d10cc219541be8ac9159a2b5424082690bee26da3acc0850a6202fc39f83350212268c05380550eb1268e04283350a62268c084475987660e9c0b783b1066a0b445b78b8f15b20aa43ac49a3874e0ec404283350e7e0b4405f8531076601545b78b8f15b20b9c154816f02b227ba05fc755017d264632090b88eb306a44f24755860205861c0837f05b902fe0428161066a0ebc1d384ad247e013c1c0837f1d3e0b7416f82e1061a1d5432087592342017c05f8b191ace35343d590da8eb32e34042804f066a14c41d883a715aa0b44154803113220d3485c875917761bdc03580771632081428e8f968eab0e041bf82df061a0b741708e9f247e013c19a83b1074e12044d182d10fd628dc5668641172a1d547018d4d0f663f145c9806b20962c4a51bc38106fe0b7c186804f055219045ca87551a9a28ac8258ac294570dfc1c08f2893470c3491f91a100be268c90b86411f2a2e524d1d1a10c82)) (q (ReplayFast.packedGroup 6 0x16fc678482fa1e613d2350c97512c616bc4bf424d8d42093471190ca8e531ca466a819719e51ca60d781a3197d1c7e8398612830b0614375c02505bd1b8e0da801285370a6c371898b0b4e2612371c5a90b5e2732350c3d908ca382c326839889ff06cc0da8bb6892b0a3483642d79be619fc326837d0c261254695429b93b227242d8898685331a2c36941f19bb207c2148cdf502dd093612690ca84e3492c3348db50d2109361ec8463049a12b412782f703b5093688b83d907321934329846305220b4c1388e0b046e09343028298849b093403782998af2160a148c46307b20e64326867f06fa3c6c110822b07b20e64231864d1c16193c7528653046e445c0c385091b320a6c14c858309ca15e20edc3d9073205bc33f910a828b0f7c8398087219904be4f281450e3e33ac3948d1305ae20e40dc8ccd021e026427f8c25005e063c5cf8b9b0a3616fc83a855b0b3e2e843e187c7194a35243cb87a70e363bcc0a490d1025e11640ed8d1502ba12c402b91491d2e1b8c14886a10dd50b5e63684ff184a06cc4178d150a3e26e400985bf05ad20be3948d130e3e33ac0a2882f0026149472c482f98da26dc6528feb0e0a35dc37f85230e52344c0d98095028a16fc85487130b42156c3588629105e1804458830b04ea18424dbc4ff184a1c7c67581451baa072c0f389b719991ca64dc80131d6a13fe27f871f19d6051478944ff8e521c7c675814509fe01146e344ff9e76004c68984ff18da3dee2df92369e771c7c8008cea8e53019403080810e5215e42a8871f03b233aa394c71f1b0233aa27fc71f19d6051427f8d1310721fbc0c78ccd021e1ca465281691dea4254923855b0ad201842bc8ba10b1617240094ba18faa16fc7be47298e3e33ac27f913f1a2513fe38f8ceb09fe47a465244ff8e3e33ac2578041012e2e8483c90e1031e333408785230faa1ca472b84fe9743025c009871f19d601045d08ef51a2a3c762df8563101a1e2c3c8878f224e35dc3d7859d0c36428277ac16900ca40625d0c71f19d60514275911f1a291c7e38f89e5802626e60a29084902b3dec3e6471f93ca344c40a871f184920564f28d13137232942e28145102a31b480192150dfe34543d3851b21a120564dc8ca513ca344c0a280410a3620548098d1493cb279463689b9194a17140a28dff0e0a39745d08c251f3a355c8fa8d14974305145d08b9d008a034a4f2c9b9194a051428980a8937327944dc4d379d8a4aba4dcc9b91a2a01740d48f851e7642f24dcc1a90b8a26e461280511a6d26e64dc8d13028a0a844f2c155035226e468985c503aa3c741098c6d0e6241d472a8ef493731474809871f1a2a21146124145828a26e468a4145828a3eb463680f100260364652851d01da33ac4f290131a2542d62fa81a90f9a1cd41094fad828a3eb44228d149f5b279468981451f5a329407080e519d648540094fad93ca344c0a2805d1f5a004c07d92c69f5b279492b8d1299ff06a440c49e5828a279467580fb01da004c63681690fd607624f2ccff18da27946528145008a07f4083929d1d7d33fe4f28ca5028a41d42ad8845252a3452537c1a91f0927960a2804517422e7407080e501b2017c675801318da06b404a89b91a2a14644f290db0fba47048a182c719fe3f0437f87051aee449c500c61b02e927960a280d918da42d43d649b9908a05122b0c6c30f1105160a28561020a0b240a28c6d0ac2004c61289b91de21c0c37b86ff0f2e042c0168d150a3613bc02b89e4937305140d98c6c8ac305144dc81fd020214a42b08d130a1e1f6a4dcc5611a2633ac402c5c90d3b143c8114561828a31b42b08ceb01d24b3a2b0c145184a07f4500810109da0b2468a4145984a26e46898fad002603d406f8ceb259a037c6528051012e03d46758033095e2e6c29084ed1e9a170485e8a6f03aa1c3438787110ae220143c6876b0f361f4c262908d0b6e158434e81449f5b26e46898eb593ea30924dccc2525a6004c96a8d1509de44c427780570a321eac3cb84db0ade1ebc37b85bf005e3ad47d689b919d54b563f990750a262e845ce85691d9e14ac76886010d5218da969cc2501be329402880f5254e33aa796c4eb1e594b369668d14a5a301747abcf571bfd0b5e27782d6a59f280c65252cd994a149492c850f0a22344c636900322461bfa965c05121794b2628887daa58f33ac7ab90029f53148c7d45197a0223f5a798c0331e6238ca6e6c05d0a4237327b1c01b0ed9004628e81cd1ec60304008870d1a9a1eac8cb50fb8082036405a40d38a5e017c068ca130116023406980d121f54b1628e878b0f1e35343cb87af178a4096812905ca5870c7416d52c184e21222872c5e521c948de2b190168dd30e2c01d9237026909ae1bc837b0dd109960188076800b09ac0028264a57f39542d05287a50e35ca410c64f0cb217da3fac7f50d251fde34f86848c871a1432187f710414af61da83a905a14aee28e8e4d22393e965e28fa51fad4ae606c88149a4315bc29181ad1a41419e0c98e310dfe419a796c05d1d59351e7968d471dbd4ade1c589a49dfb3bf409752b580ae3eb2958c51d007a027495882d6940702542918a02a1cb0bcc87252b3882619ba958d2290dfd4abe048808d255b018c7c14333866634e26cfc5910b1e3b3a3fac7f50c85123614683371b3d) (ReplayFast.packedGroup 6 0x2cdc5998bbd198201947ad81651a660bdc1278ddd171e076c79f914722852ef65d48cc3132e495c6244bb197523dec6614997902e30040778d85197e33dc0c78305057e010c4ec881fa3c602442ef827f02aa0e144cb47bf88ba1efa40bc8171892207c65f80490a262cdc5998bb11bf21e840e286c30d7249ba5d8c81705f6312240fc8171892207c7c08c80864314bc190481f9752330c2788051103e412c386878d1ae62ec240fcba91986205c624833516622cd440f85df0bca32e41608e16903f147402884f100660f94828878b0f2a353437e881f0181205e5d48cc3177a320428e88171982269c04d871f1de1205e5d48cc3177a320428e802d16622cd42778c250f5a1eac3d787011a9a1bdc6b68fc1102d30965d4913119852ef65d48cc301361c7c77886ff0e061e5c37b82c9198213bc8a4924d05112ec688c8cb897532ec46008ba922ca32fa5d4cba919722ef46d28c48977b2ec46b28c0097632ec46608747197e13b478880f718912ec659b8b330ff92ea684c8c49213a43a465f4ba385be48d47594b9d8a1e133a5c3c6b713892d7e04b91fc967b0804243407f80fe042a538c3cd041a3f2c53840c788e2031a58ac4711c692bde0a2825703ed2b462218ab9845e49ca54bc17d019a07ca0a8c151207d2a4621a8f8c94cf156c750416782ce018c03091e682cf022c04682bd02cd26c658491a117b11d1e2e3869c8cc3156c841465d9ef202f21e7d27f076316fc4e2438180a24a4a1bbc051254d0dce4b08d66817b0dfc05e8b8706e63a7c57b4373817a2e1c1bb8bb106e62c5402a8ba30096198456883cf175213bc02b838086e70ddc5d883cf1752198456880bd170e2ae41b983b1008e012c57b865d17450ec61e7866106ee2ec45688ba9017a2e1c55c837307622e8c675865d806613bc82d80c30f1a1d1a1d8c3cf07620ecc33080bb00e212dc70743cf8cc22b441bb8bb1017a2e1c32e8b15079e13c45d185f31c8234b43f58af68cbb0ddc05e8b8700aa2a2c0258ba2879f0f3c57b80bd170e26c4533804b0cb9299e25c8e0e93630f3c3308ad115ee02f45c3801714ce2a4476f8b3c87030e041be89b10be60a7c14382e11e312a463308ad100a20ddc5d8851d079e02f45c38af714ce03040e5837f0706063432e850520f9299e028870d0e1e1c0437b8e331c560b8414f921c8cc302f45c383831a662ea405e8b8700860ddc5d8838106fe0df41638bbd136209fc2ef8ba305c213ac01e83e50f2a399c74f8db086ef0ddc5d183cf15ee19848608b5e8cc30f3c57b8377174638340748a03162919767888ba2879f02f439f8b8686ef02f484e8b86817b02f43308377162a011432e8af7006e0584170838106fe35b437f8d4d05be257c18683ce8cc32e8c32e81610bca2bdc170907a8cbb058412b86610caa0c045ce865d174617dc2f28ba304ae1954331837d0ada299c548465d82c20c045ce80bd04ae197432a837d091a2ec404280ed0d7a299c35b89ae891b144c293927a817b095c1d883a707020dfc56882d1017a2ec454b8af7184a2e8c02a84f11ae62c543c580510919309691f83b107020ecc1bf82df065e41040384a97817a2ec4568803102c20b841c0837f013636c416f8a970dfe0c340288c249b6335b457b40bd8762095c1d382d115a2198432a92710a1e14449008ba30bee2bdc1868f43152e02f45d44d1581e63622689cdc91c6533ae39f8af6934339dc75d89a0977b010c5de4ccd8b7e42a2652ca3706ee2f42636c1bf107130966a6904a956714747dd448d9a9a27a482543cf9aaa2ea209dc4f10066014428e86270a723f0c4e490bb0f560a341e78d4d027612323a3c4ef00a2147489b83e50c4e14e47e189c921721eac14683cf1a9a0abc09dc0c10e8e117409d8764946b014482849e583662f9a11bc4b7097a17da041c08307b236a411b84271d39271e01c8ddb098d09f625d84b70ad909be13e826f0cfe0df47b989c7139b1abc2a049c1896e17da158cfdd07a20ac24dbc66d0d21265e01e854f0ac647aa1f4c1b307d11c7e0d98c24852306746284083846e0f6438f8237086e0a440418681136d1c7e251816e81070a4481d823707b208cc839816f0106386221dc1a91b810a4638f8237087210dc21d899707b2273438f816f046e10e421b8b9f0522279421d8a3513820fa44be4a358c5618a4559859b146930960d48db0976f06746264b9f808202c24f2c9e50e3f08cc38f4b9b821628dc08349e5846e10ec21c8437132e06cc4be862b12ed265e4cf89670b36265a067c46708ca033a4ecc2bf12e526de1ec89b70735275e039816e939b128c11b49c98a3a4a024e3c50b0055270e4e186129383271c4ee84c11381270e69e860a80ff041c03f80d69373077c8fc49b7858e25ce73f872a8d43170485a43e9835231721dac4f1232108de6df823685af213c419833f105908de4b986a10b3608da126c45907d108de1ec82d7049a0ed42568233046e275c350859712e70f6416b824d076a12b41199117138e0f6416b824d076a12b411b91170466270c2cc86a187b20b5c12683b5095a08ac119911712e60f6416b824d076a12b411582370d4208cc2ca89748d430b5c12683d9076a12b41198221045608dc4be86cd0d41262e444802a930f220401540cf80be033a4c2c013185a13bc68f48b18b82))) (q (q (ReplayFast.packedGroup 6 0x10c40c64eb5806613c48b44ea18ac63a82752d1450b453a867fa854e9d2f1bac0c54e13a0ea1fcc2ad85df1c26168a740c52f065e217a73fc32d05be0b641f6830a962b0f7c58a4bb783662eda731c3cd22ce36f66de8dd89cb311941ae87f184661fc2729c1b118b9393e12782fd21ed1d860da87609c9b1a9c35e43a38cd23f3434983a31b751d860d481b318b5045e0308116866f19cc12d838f0ec20cda2f5c1711bc90d661ac85ea9c6b0d242424da19b42201a715c3cd0d2911b60be846d1521383e22292c09bd30f4c6dd422b84561fc26edc3db06be12b2130c26103ed376622884849b930f5421b84ac9b8f0f342458dbd22cd0cde19b910e9b7336e4050485f9d96035a195c12b024e217a0b9c17304060caa6e0c71f222210ea6dfc8071dad36d63208c589b632a8c55884051531367628e8e4d0a750a7614e91429b1b011475f4d658d1e162a6accf37214935460d182f11c26168258ac2951629350e01c908a9a5b128c3f14ceb846a023a661cff11e7933060a78578997f422c6f49020997b1a3c34684e085cb0b947df43a987560ea40fc4cbb828611d469e4cb987be162a640d217017106660cc80c69893118c23282de98030c0405a4b9d82a619925c9ce630cc92cde3c88d77166b06d47fb4b33821e158c406878b0f22352438e8d771ff11eee28c84ef1f411c9e0de83071bf11926146833f2495191e23381f8855f0a3419e82ae8c8b192440386930c8a191c39386848c9337843dd86850c9215ca598c4511f992c46962880c8f6316fc3d849d993b2478c8bb809095c70b3407c8d9d02cd27a62ad9124934316dc18691a8932b0b9c097481b89de394a0c1c0510a3a00cc27881828f371eac898431987ea0c6416f460f87922e4a126c69b049917ae1ed829505a110be74a902084ab0b6416d825507e2273a0edd1631d02153a0a9c3f11d3904ce58884e916f5046633d8398818f046465f879b018e010419582e11a86076c65d82e719720b1c4ca8e4f1c2e33041c285df00ca34cc2b1854f007a023c086879102aa1c7409941198f360cac0ed8cbb1c820462063c32b03b632ec063811985ce32e2063cc010f360cac17081db1976031c28885131cd2330c65f830d0c8213c46c690271901031e3cd81db19760cac17082eb197a1dec86c8047049e43ac3078c01166e2ccc7348e9f08d610bc1438e4f0bbe17cc2f585f1056e27ac65f85410cca031c82981511b1a153c08c8153190204243c58f590a4e49dc660479b8656076c65d82ed1891183e1f88e9e891b00cc78b902e872701bc30384e486570e4c65c860f197e0cac7208c488657123466083931972183c65f909d19860cac60084ef00ae00b440d829f24b5183e3078c49065630040198d6d091a330427687030f1e0f942ef8f6d1341183e1c98cb903b6183c64082ff1b19183e1c98cb9091a3304896870d0e1e1e3437b879b065630042468cc10a4213b484685f90066015c03d829f07ca177c307432b872632e4195848d198249e44cace41197e076c65d8cc3146e1464640912d1a9a1eac320917e86570e4c65c8c49058e0cac92d8cbe8657123466081db19760cac661864125190cae01c839319721234660832b0a4e3204797830d049e388c16c8ec10c791236422848d13d230040ed8cc3072632e47208cbf00aa13c408482ff132927a61c98cb90a4a2cdc59988178c0240a48208dc513d512361648c49091a076c356c101210918b613a860a891b30040ed8cbb1dd21c043d6881719850e4e0ed8cbb166e2ccc1c98c49091a18b460082a915c632fc25b80490a262cc4661864109de33043d081db19760b243c08d590a561434640804f0d5a14744f48fba9663144c9384ae38c5a30042468393189213c42768cc31982144492c462d891a0e4c62481db197618b46618641108a33042758cbf20ea156c85285bf0f5a44bc0c781b51bf20c0465e462d872603c4624448d872631240ed8cbb091a32fc3168c0113e2330c078c0f1132314446a8462d83b63e2c65d448d83b632ec5ce8cc1091a300401882a90c5a2644661462d973a33042468c01072631247ae805703b632ec154803101be01ec64086f30a4235343cb908d1aaa17e418685270c7512361c98c490c5a1234661462d8726312428987e70bbe2e7466081db19762cc459a86410a322b8c06c853919021eb43d987ab00ba379c39e8e031a9a1e5c7e1862d178a41748048311061e185409f84c90fca1ccc153800507860d42571c1db15c632ea5cec39318921fcc83a8513096e2cdc5998601074a14ac28685511d9e1a9435491290da50e4e0ed8cbb0726300471987010f5a1c1c3a182a9173a32fc2f289c71f7e04a40024b9d902e1d1c661481783b632ec2a4c64121490e4e2a48393197d15264228cc1006e2cdc59984b7008a205c6618ebf0a1e2e742a48527190235b437f850d1a9a154c6aa8ecf061a2ec6354863c902f211466081db19763cf432085190e021eb48ab41db83b632fc40b8bb11891205e40b8c01184b03bc5d4cd610ed9076e40b8c0118f231240ed8cb905e600dc6b687010f5a1c7c5d48ceb18492ea65d490a5198533ae40b8c0101c632045d48cc303b632e417980371ada1bfc04b8535108a33046278bbd8c36449a4cbc0ef23a5076e0ed8ed3197d076e40b8c0101c62ea44cb82bf0086) (ReplayFast.packedGroup 6 0x20f442088d7107e114c6e34841881e23fc31388fc907f231c2368894907b240420788da904b244420088de8d77115422789108c1b20c41a3884e8a8704bc4188401106d13fe21b814d1eee072224ac14d0cf620d212dc25b1085118e115883a886f10dc285882908c619748c0884f0a8a1904233c1b31d95118e0148027003a008c87f8463045620ec41483fd029a3e3442a885108aa29c413e883e88c71aec0a64437829a142c27f91811052118c41a84370cf204ac41f44378052009c00e802321fe10dc0a644638052009c00e802321fe053433d84379f1a096a204c8130d290f5633c8f8c872f19e413e4355a006221a115c14d0052007401180270d9a1b4411541f188ce050c0f8422b90aa08ac87f42d789da43a212dc855045716bc41585a7198221020a6c14d097a12ec115825b105a214c427883b07921b54428869510261e1c71a88371b4619fc892428f84f608da138c98b111d096e115825b086e41f212dc22b04e20f5412d839507320b5c12b866710661254428427184560f541aa8465095a096c115814d105a214c2e586d310a20a3c31a82710c1a095c1cb42d7829a20b212dc14d105a214c115814d1b420f544278345106210dc2a68542845708ac0a68da10a16009c416884f068a20c412d8f3f094610f4214882903161c7a12dc14d105a2144115883504b6213c1a2883105ae368416988370c82438c00988550d9e151212dc22b029a20b4427834510620b5c41a885308160b4c41b422b86aa214c4288835219a1024412825b07fa4384783840b0456118c41b425ba1ee2144429814d105a20d412d8fdd10261e1c41883d106aa04bc308883d0daa20ec31a8dd9106520f628580271e7e10f4214882903162eda204c14d105a214c7ee88071bc210246db883ca1ef0534416885310a220d476b88071bc2102413850e989d630aa870c853106a106c4144eb99d7222fa12fc82d106a097c4234da1905a213c1a4883a829b214c0a68da120f942d685a8625129e07dc47e50b591fe07dc4aa507da0fa214a83cc8d9083223fa6d0c2750a85053642990e10a0600746d0835920f2053487b80b4829b214c1aa814d216936860a6885306aa368485ac30b20f9368642990e106aa140c00e8023016a0b4c83c808b1b42119485a414d90a612f425b814d0caa17dc2a1414da23e43841ac8f3f0946119428584bd096e00740118027224a17dc326814d2462070c87451258a86214a88fd11f10a641e46d0511fa1c2214c169907da0fa213a4c5c029003a008c013898b0c4a222a888c4bd0c5609dc33f89c0a21f12f425d837d24d9416e46584131189241682d89049b43368441d510b8d161b5287bc83b05a63682874c71f1051438e22d87738d3e1dcc76b42378cfe08da870c8530a0e18ec3048542a1b30f4c34950cd8ce619a448050b58a0600740598f3f04550f9e34d844f080a0f9a6d0c851106e0f34349844f080a368284cc3cd09161e1440586930cd219ac4a84fbf994e13ac6554cc1897612e4660462b8c5623747df88d88c5718ac314862712a10d7e22883cd25650d561aa8335097a12dc429884f05822144334869110261e1c2a186290bee20c433f835f06a620d441d88330786104c6ec4543909e1894423440987420a3c360885486ab214c416884f10a23f744038de10a86102436a88551bee20cc1aa907d8c5220c2204c6cf08120dba147c28d051e20cc31a88488a87214c36e84a10052009c00e802321fe213c28185070a8620f429a86b7002541e625e84b70cce19c433485f7129d41b60b781c5028646da323c1430c8d416e209840511e538d61e4844f080a38d275cc8ad082622ca69fc6b718e932ee35b8c5a8c87117c32142ef80760bba4e6c46913992a5e1ef8cba8437086c54b42af87920aba05fc0bf0cb910362f98eb886631494272424d881a0932034c33100d10e4e2958392818700b4061473b859e1cea177c2ef1a7d02fe17680bea0330154084493980520d8c16c4337916e239c467833711f10f1680c8938866f0f1419b505183be031a118d051046208e44145051805200740118027110e08b487f426f884e09ba4e6c50b0772118c4e6503f928213044a84943926e254c260894291d723ac26088e6a0772284260889c844711d41119238a04f404c4808581024a21b280cc4c1128d25364a684c11279404e25b84bb0d0215b2801c8fb025624e2195c32b11f204944324ff9804e063c285818b121e252c0b988a69fef0b7c1808eb29fcb142c0138fe49fe3225c095889c9eef11240148f769f9b141c7e5c46524413efe31288d69f5b140c00e8fac89ff13fc414462b929a18ac4ab429183660a427d6c0b9045a02d27cec6790ad93e3634586a30a813d8600e80231ec13aee2858eba9233246444f820f11313df63b384c89eef10d416e490591ea102c4824f739eee24527adc40107fe231248cc207040a24627a1cf43118e10644874f43880e102c46e4f3f8a06007405a843d016536762e28d9c9e77140c00e90e29e6f20d41ff88369e0f20ec42984131069060e15282ad0066060c1f2805d0a3a19047e2915116ce3f0c3d586870bf60c446a687e51e0e3baa797c00f04c53c6e27592b0966705a480c419b83362cca78bc0a31af2168a599c03d1665138e03284e29d97067462a4ec180520b7275dc027030e)) (q (ReplayFast.packedGroup 6 0x4a442d42b18a06141c34d82b108d21b3c29f877311fe23ec2a1882b016a007401183630fe2166443d8693845a19ee0538ddb011e042a2a1c82d087a150a158c68b056219ec47a42b18ee624043b9869b079a19a44148083016a12f425d88ff105a1a4c20b890510f6368c16985f111c234bc1a088ad051a0ac427887f48d2723fc1e686690d26201c3b880b50f9e0d84097834111c20b4c3fb482d91fe20ae31488c490531a6c3b988f511fe240486683cd0d26201c3b883fd0f9e12f425b8629118a09d42fb867d11f2166c43d84310fef0f9c47947cf920223fc4568611069218d43a488e08ee71a2c33d47498cd20f346de86928d371a2c481867b8d86443a13bc67f097a270413b86108a87166443d44ff896e12ec3bb44878412121a24ac9090982242a220c883098222221bfc5991119089e25d84b920dd020e11380830db60dfc11380830db90dfe1bf82271226020c494893112660f346e785070a0614fc25e8029003a12ec01180271f1a387c33b867b125623dc76b880910261d7c3c38675119a110448382d311ca0d047318d350822226c236898688833b5c409878707fe1f3c00989f103ed0dfe1138913126224cc25e84b706fa0dfc32a865d11ee241c1a083ff11ca18d40fb82570bee182a113c2270d9a13fc1138083016a140c014801d0046141c013853f087e150c1be83a7075e23dc3f884ad10c608b424a443f816a140c00e8441087e128c324c0b91735150e1138937010624a428385030a7e13fc05a84bd003a12ec01185430d36486470f80551cb2192404784a902111a6e1ed84bd0976141c32490311c3d192623280b5095a08942d7889a8a87141c31e44ff89fe02d2113c0b5044e13fe1ae8542851f0a543084227851e24d411389330cd211a405a84ff0fe2218c86c88070ee2192430684ac8c9302d42858029003a008c0138225045a226c4c38187049a3acc483460d897612e42a2c3ab0af113fe49a8227126211a4251854510c613fc2d3c629119915161478935010624a42be859512490a3e49a8227126624c428380830a0614fc05a828f125a18d4472858b0466101445a833f051a0ac403990190a8724e405a428f8106141c281853f051e10142c544ff8052007401180271b9210f447b8495824a261a202c0b506ca021c1199018851f17e43084227810624a449b8227126e24a42d78cc11135089e2d3892681070a3c4998227126e10141e683d3078e244c43188f70106051c0a189270b62226a202c933126224dc05a8029003a008c013840512260d9411c86d107b624d433486990d26201c3b88de11bee239423284ad07fa18a44668429087a241c4c3845b033a3792202c933126224dc23b86d50d2a201c40987710f0e10141fe8495120e0dfc353854309fe23da2a1c495120e141c20788cd05a618f227fc4bd097619ec1eb910d0cca09dc1de83b9138512561ff840111ee383c466440588aa12141a0834711ca23341698b95120d089e14789330d961b3c49a89130cd20f3434988130f0e125420280b5005200740118027045e089c4c3889b082e2cf224ac0b5066a0d841ad88cd11ca10546ec4405880a24c414786cb126a125405a8629119a09d40a2449588c624c2202c931051e1b2c49a8863092a249423189330d9624d433486cf12260f3434988130f0e201c3b885bd097a12ec33e8da3120e1a6c202844f1bca17448fc449590c624d4498812911ee4414231c62512550a3e4998613116a0a3c48986d10d9e24d449b8fdd100e37846fb88e50b8e02d41ae8935047224c4014801d0046009c3148b9b119a029c21b89870cfa166c4924437896e0bfc2ec428f916a0f44498834906a624d4365893708aa1a544098787090a0ff433b843711ee0a3c72688cd0802241a21bc3fd0cee0ffc726890686a711dc49884bd0052007425d8023004e1ac47ee910b0daa204c3c38e35120e1aac6d1910f0cfa23dc49284131f6a36cc0958453119a261c44d84311f9d096e49f89330982253a0a6c863098221a205ac0b5029a141c365825b0bf218da130c3cd07fe19ba12dc25b10a1097e1be867b0cc9096e42788490d1a096c1308463016a053436584bd0976215441a882d08aa3b5c7da880f081e3cdc3a4883106fe1a9c1698665106619dc12f864884c3096c21b868d08c602d40a686cb097a12ec28386090c7a197470f8353106a211c418840f04c10d4e23182d306a63cdc097443788c602d40a686cb0c1a125442a8835089e1dca12dc0b5029a1b2c231868d0cf612f425d837d0cca1a9c35d869704b6201c6f0868510a9096e71584628457254c3fb890a816b096c0148027003a008c87f822b029a151427f822b1076213c21b814d003a140c05a80b3089212541ff86410025096e12d8029004e007401190ff04560cd40a6843709ff20d41be867b1f1a1b6a21bc22b107621441e6814d1dae204c3c38d350f9e20ac41b846d10520834208839e84b708ac41d8545086e05342a1844904b604bc0098641109d096e21b854309fe07f412d8495029a112441b86a708da1f14415884708a6371c4284495906e213c16983411065096e1ff8495029a10dc2a184490d7a1a8c12d45438456373c0a684bd0976183432e8e1f107a19ec7268542907b13fc0fe84370c1a12ec1158dcf029a12f432e8e1f025e3d6c36d8f8d0cee) (q (ReplayFast.packedGroup 6 0x1fc36980b50a0600a400e85cb04160e8c309805517360c540a683011901082e03f86d4829b02d400e802300aa042404783db1f9a12b208ac07f1286096c0418507129a04540a68f73079a1154818863d041613048b38807101237843af86850d2e1a7c12f849511f20b4c33a88ce841711541e6893b136e201c6f0868504561a5c169825f11ae23f41a3840f0cdd053608a807f0da2141c281853f016a18f41ae843f1cb2163208ac25b010640fc03f8943129a1b5405a861307b60d9408a86251275045681f89b7100e3784360859b08c218ac220821d207501fe118807f0416096c041894d04361a2c05a84bd0976008c28386130c1618d408a80d720761b3c3618f73079a114c47583410cba426433281fd040a199c0a687f5010e14c419b8108829b05344324315846a021c08441158462171c66080b500fe182c309820b010612e42c48087152e04548ff42318416086c28185070a7e0f1c36e84050b19057e4a78869128e22841e9820702bd082e105821b00fe1b7423485070a0614fc31583d5062a251c2cc8889087a08c218ac3d500fe086c315868b04160c5425e84bb0d86199434086dd08d2141c281853f0bca189485a88ff07fa106c118888a87ab01fc10d862b0d16082c18a84bd09760f1c36186650d021b7423485070a0614fc202895912a221bc48185e503ee04941fe8231111d0f1e03f86128747418c05a420b84160cde03f821b016a184c1b0862a845f3b14309420b8d9e01fc10d82b10d1602d425e84bb045e171c2c0857b0b9601540848073078e082c30586350d8619943408337204e223219bc6710d22204c3c383a310fe222c43d887913ee104c19b43a3874623d409288608747105c4fb81a916620e8c42e420b92b22484447894510de3f841e6813d041636ea1e3c9511236253c4348889079a105c10583a2878b1adc85a422f816a08bc03f821b0b8e2e6c053862a8563195413e421b8d96086c351807f0d16020c28184bd0976141c25c853f05620f0c18a83d51c3e253412d83c51dae14d440980130f0e0ffc2078411092a11047e7903b1a6a0d042d4880311a20b4c47443158a0e140c29f807f010612dc25d84b90766184c2bc8315010a2a1c3904315810602d425c8bd909da2b94043858a8563086c34586a304be01fc04188fd11fe130447c83d50cba0d04305863511c1097e25e84bb04bd086e03f808304360f543668f728437020c03f86550d9a09f47b9407f80fe19dc25d84b90d9609f4837407f896e12ec2b186490ac612dc25d807f0eee250203fc2b100fe1b3c18a83fd0ac6150c1e384bd096e3b5c0fb881304ae1e1c10d85f7066e19f449e421b9dae204c3c388070ee207dc12b8385016a12f425b85f70cfa239c31a861106b6102c432832b0ba2220c44e821b07ce24222a1c4bd096e245433e81f704ae17da245c08721a5102e11a8af6866f0d046ec431581060ac403f86cf0bbe0cdc2a1895712b224841e3840b1dae0ffc20888071026243c447874d0f0e1aac1698fcf11e2229c1a084510916075418a45438d9e150c25b84bb0ac619263bb893e8a8719cc1c285df016a008c283840b0826106c482887f0d560b4c7e7822f014e035c47185c7020e040c19a836100e61d8c75c440b89724a842e584eb19ea0d562b1854f0352345a19bc2b100fe1b3c19b837f0816172c1aa440b8c9225521bfc3850832416a1aac2b100fe1b3c19b802906aa184431a82d886ab02d425e81f704ae270433e83550c520b9c48e8749025e0d6c4764355816a00a4467812910b62bdc1ad82d8866f02d44ab8959124223741e68347081e36cc337812f117e11441ad88f080ff0ac404180b50a16140c25b8507004e14fc36e807f12ae252c29a833709460d54170843d0852223c34d818b1ff237040f8435592b20ff436e84a30942141c281853f016a007446e8b9b1b6602e445f842b080a1dca19bc469016a12f401484bb00260cdc7a18da30cfa0b644a08e59025221ba19bc0b506c61fc427f858c846302d41b187f1003a008c349407f8dba11a428385030a7e0ac404180b5003a008c03f894906fe0d541b187f110ce0cdc20d8887046219ea19bc2e1070a177c05a84b9002604a42758337138e029c63b435586aa25221bfc385066e10f41aac62911a50cde27f835480ff0ac4339807f12aa0f1c34a88090ebe0cdc1fe838f04ae12f44e0867d0b2a24f219bc07f12aa020c15883c70d2a204437686dd070a12e42a184eb09e20cdc46c90791b6607dc61788bb05ce0b340974337810613c423480b506c61fc44358fdf11460894256860d0b1501fe36e84690a0e140c29f82b1010602d400e80230a6a0cdc1bf80130836102c20c888d121a236c11680a70d560b4c1b18ddb02163f3c03f808e86ff1b74324843d06fd192631488da866f020c29a86dd0a0e140c29f80b5003a150c25084a3066e10a42158648866f0ac433980831dae20243af83c70a6a150c1fe838f04ae1b7428385030a7e1dcc2028337087a13fc2ca859911050cde1fe8385097a270433e86110c6a165419b47738dba00a434d843d05b91a6e1c284ff0656220c09488568a871b7423485070a0614fc15880b5003a008c009841b081610642a183630fe21a6c349887c8d3712f425d8da30cfa16322a1c0b5097a00a425d8f431b4619f416c88cf1cb2) (ReplayFast.packedGroup 6 0x349428d85cb19f216f42ad80b50cf219f430981a90c5610bc1b08d1881f312e403f84b701c2140c28387db1a4a02d407c86790cfa1b7430983651a3216fc320894881f312e403f84b701c2140c28387db1a4a2f241be854102b603e42c584b700fe12e467c80b50a1612ec0118507004e33042bc83ab076e170c433889f123207540e78cb319b6035c0c683f306ba12b207cc4b701c201fc25c8bc906fa03e42a0415b816a057c11983970db9038607084ff0c250386281850701c2160429f80b5010e0e8c1be807f096e056c27781f101f2150433c86dd046609c460a40f9816a12f425d850701f107c633e81f10a81056e281850701c2160429f80b5010e0e8c1be815b0a8212f425d80f981f21b0c72f8e1f1cb21b6a0adc581016a19e433e86dd04660e82070c0b5005200740ad80e10b160ebc33c867d0d021b74369860b0c2611a4301860d06ca0b4412b82870562096c1e28903024a223a1d7c15b02bf057c2c543a380fe12dc25c872117a10386070827c82bf0df41cb84bb097203e44c6854081c30074011808f02b6038415e82cf0b1601cc32a86670cf219f434086dd0da6182c2348d3d22de04e40af86d30dba11a412d862b05620e8c29a862512950e8e47f8125111507c628386c303e103e636186d281c312dc281850702b614fc03f80b5074603b407c80e118fa346c65a803500ba148484586ff1a9a1e5c6aa830d1c5d0e8e27f83a1872e01fc25b8cfb04e318ac05a81a90dba09bc138415b8ab601fc05a84b7097616f42e585c716ee15b433c867d074201cc1d18cfb09ee06a412d862b0f3e405c0ad881118fa1a54053888c87470074011808f096e12ec2b686790cfa404c2ad807f0a320e8c166825b19da1904217812511fd0e8e00e8023011e02d425b84bb0ada19e433e862b06c20df42ad851900fe12dc28381a90e26206421787c318de35346918f55194d0e8603f80b5096e184c1d084ef0a32305431581a906c210bc61343a180fe12dc67d8c3502b2096a1bfc78902110df625b84bb0c9a15b212dc25b10dd0d8e2839030866f01fc25b8bd10c821972195c5bf1f490c7e28c8fd71f361372134c51904d214da18ac941127a18a4467430980ba42f2158c0b5045a00741b1843d014e376c835426f887a49ca12dc86b0c4a21a211cc3ab1d09086e446887f10f6086c0fb42379c9a086c12d423188922ae2115c4bd0611086e10d887b080623ca10dc41107fe21f20a6c95712420d2445f4115822a24841bf88f4822b0454481840f11b9045620a905a81070fe40e2407f80fe02d400e8023029a020c11881150daa1b4c11c821b011e08aa105c87510fe0d244454115841600a41189219022a19dc25e84bb003a08dc90e8b92846f08c425b8f6684630ac416780b5010e020c0a6811500fe12ec25c8237046209bc33e83b7238508de08a84bd046e0c2625b90fc856308dc08a8083029a01fc05a84bd096e4af487e826f8daa1b4c1ed92aa846f020c105814d022a01fc2f882c7058a08c411b86db0b9608aa11bc0b50a06141c368853f00aa39c47d68108846302d436a86d325560ebc4e64083866a1974105811500fe12f425d82b1010609bc33f82372432095c332869704621b54353830907a210243c3874b24960c541d0892311be2094307431587a2492c1d090c68613256c48f88db121a1aec20086851bc6183a118c07f016a141c1ae863c810701fc08a82b1066a19741058083097a12ec11888a9117a230445d867f243219941848629117d0c2634b88bb066a02d435388af06121b441ae88b9115614d4321430988b622a419a88b3079a10048838484856302d425e84b706ca1b5433b82c10bed08c625b8029003a09fc7b3823084df082c03f80b5096e00a400e829f04fe3d9c83486d4841701fc1058507016a0d5c31e425b922e248c2d888988417140c28387db0415093645b8915067a239a105c07f04b61b6c08a84bd049a19dc25b85f704ea10dc105425b822a12f41268677096e17dc13a814d00fe02d4281801d0046141c36883630a7e015431e8e59086e375a126c14d00fe02d401486d50da608e41268c491bb5093605a814d00fe1b5436983630472140c00e80230a0e086c04787890fb6042210dc0b50a0e396431e414d822a01fc0a6850703e3182431b414d80fe053436986d5022a12f400e9219043619540f8921d138107c61be80b50472142c21e9181056207c210dc07f029a1b5425084910da602d411c81150a1612f425d8027043610f46e4842903161abc332867d03e307c44468f3b0e3d07c621e81f111f2240c2cd887a83e310f4013850b0852062c05a84b71dae201c3b8825b02560cac6e08909128207c41268ff084b7158c441421b80fe053436a86d3016a08e41fe81150a0612f400e821b046e270433e8ec1085602e412d8fe50e3e223443a8db310f5096e46788c5025621da118c8bf115218a445d422b816a171c80c421b8046009c1379170829b045425e84b70052007433b85f7043a053419a82c10606480c32e921921d60c7a0a6c07f04361b6c08a8677097a12dc2fb85030a0e1f6c0a6421d897a12ec1d983bd1c3d05362e58055016a140c5cd810921ae0c24163814c8437140c28386d1094214fc21f420b816a00740118b9b19d639c20a6c44722e1045628381150a061f6a08ac115072e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4c67786411c82317c17691551c6508de081896684630de41bd86de84571a041eb839a844f11142a642238e36471a10ec1df0a4606847a9420b90023172100c67d1d3507fe1808d8883e3036c636415f8d6e35420a6c2db07f21e8209cc2f1026f0e2c8e3920882630b5c68e84f11851049e09b8003026104662778d68822b019477340f98dfe3f02070c3ef0376061205ac42d222d01fe8a491a51c6501d60718d1880530144756402785e22652011ce87018d007603f80b5096e12ec0118507097203840af81f101f2172c014856f0afe15e46608139004e0534407879d00ea035c08a8127003a30547b080ef023105be18783110ec900760af80f900fe07c42e580290ade03842bf8027029a203c3ce85071982008c03a80d7022a049c27a851910261e1c2de80b5096e00741848bfb1cca3d840478c9f01de0a7c7df864120420b9c6e9886b11461ecc2e88f92824f01fc25b84b909de33e49658cb2822b01fc25b8cfb09ee4b2c65a407583e200a425d84b90af20edc1d58cc10d1e03e411385cb016a04541ad812700e601d2093c0e102be07c4014857f004e0534407879d00fe049c27a414d936e1a541e98864824f03840af80f903e2172c014857f097612e42bc8139004e045405a835b02323304093886b10ca21644db8807102637843c3814d10c20f3442c820110ae02d40b7834710b6029c9398ebb038505be22980b5096e087424281d507fa3efc06c81c8829b1b44367886f10e21a642308684824f03840af80f903e2172c014857f097612e42bc8139004e045405a835b02323304093889d03fe0814441891504de1b4418a412782be009c07080f903e2172c014857f097612e42bc8139022a02d41ad81191982049c094814d02de21cc44b910515a22284313889482df07c42e584bb0972057c0148579022a02d41ad80271982038407c857f027204640a6816f040a21fc47a910515a2246c31388ca82df0edc368823902de21ec6e4911082df02d41378439118a18a4481414d9146222c47f8205123a10e411c411980fe12dc25c8cf919f60464277893d10d637a48894115897612e40f880290af233042bf868f01f2089c2e5801d0046023c18e83b7075602d403ace810211009e25d84b900fe07c40af80290af233042bf80f90b96038405a84b7003a008c452886d004e053404788bd022a01d460a832503fe08140e7810b111a247c60481bd047105364368955127e02d41ad811903fe0814446891f047210e40948900823301fc25b8cfb0c8233b2013c1f1005215fc4368cc1114a141c0138205123e1b3c31e402782be03e403f81f10b9600a466088a50afe21b4283802301ae045408c88ef12aa02d428584b7004e32547b082cd03be33b4063833b030e06f493988da823301fc05a84b7097204241b2891f040a33e49328cfa822b07c40af80290afe21b403f8cc1114a172c25b801d0046023c45e8075182a07545fd402983e2046436786cb01c2162407c82270b96057c05a80290046141c0b78115045608c4309814d0416029c08180d71eea088a105c33500fe1b3c36585cb016a142c25e84b70976008c283802705f6040c06b82230316368c33f83e910f6223c43f888d06be21e20a6c0b502160874053814d049a166c1054231816a008c28383610212035c54b863a8457045408c80e10b1202d431a825b06ae18443058275091504560af80f903e201fc0b781190d9e1b2c0708589016a12f425b84bb097244e431a825b0c22182c13b83df06b6045416889850be2368c225421d80fe12dc25c8c271a36086e2778d1882df046434580e10b1203e411380b5003a008c04391c10d8e450a08cc0e10b1202d40b78087243203842c4816f02da02d4043827101f2089c0f885cb097a12ec70f8613023201fc36880b50a1612dc01386770456393412b91710462062c394821a82df03e40f8827101c2162411385cb016a142c014801d043a05bc1d58143023208dc118906d1c9a19dc30982870b56051211bc07f0a1612dc01381870e5221cc44285b1112105be0af84b9096e03e403f81f10b96089c070858904e208744c286d1016a00a400e850702de41cc1ec8613045619dc31e827f1e4e08c411b421d897a12ec70f821d075a05ba138c0f904e21b540f885cb016a141c31e835d06fd09c636a80e10b1203e411380b5003a008c04392190c22180c7e6914284bf06b47a7425b8c6a0a3a113c15f01c201fc25b83a314962dda0f8c0e1044d057e07084bb097241bc0708925126619b4498815f06c603e43488337100e15046f0869703e23e343538937120e116c34241f1926224d4231893502be24c42e584bd096e17dc2d380e1124a24cc05a827504f622d447b83530256244c137888082bf24cc333869112620d8c070892502be193c32a80b5097a12ec33b8e1f04be24ac47b812b025222044318d310c4e23320afc0e1124a02d449a815f07fa07c447b812b0252106444088631a6223320f8c935126219fc231415f81c224d449280b50b2a166c49488810b96057c33f8ad10c55057e49a80e1124a166c44088070ee224c447b812910c61acc05a8629119a34c413780a70862244c0e18907089e17aa070c0e1126209f433c867d08c624d20adc22d0fc503e628185070fb5038625b84bb0ada038425c84b700fe03e428185070fb6) (ReplayFast.packedGroup 6 0xfca202c51d0a723f0c3d6830d0e4a100e6f582da87ff00ec70a43f39c2a00ec672415f817214c4084815f025e1adc1f985131c821f9c126907519c2177c2ad802707fe1694200c7cb0f8e1d0c38d86e887ff06d409743f382be02e42988cef0a32324467684eb079a22c429b43e79b2a16321e6c7ad0f561e346a68d731aaa439c670415f82be02e42988109079a0f5e32083d50172062e02087f320ea177c2ad818b05d61adc8cf863283171474289808516d61e846cf85bf085e0fe40c7818b20ee06221eac0b919260f4e175864122a61adc3208e551bce18cc2ef90710ab60f462df859c879b0ebc1b7837d99f233d417586410d6e0f3467382c7214a0df43d643cd8c821794746863286df19041b743c78f563534896436f86de0f1685286b70f5a39542df83bd836a16821b2c6b7036a0d921b7c05d19e613ac32089f106dd0ebe05c8c97192a146427591d4875b02e464b8c95074713ac8e6415f8172031c0af827719de3e546484277818e02e41d0827719e90e860638f95192609de0d1819b8c8209da0afc0c70172057c6778c91065633b20afc0b9033633e40638cf50c820e8467385e50b7e057a1d0ccf50d6e0bac32082ff049e48b453e437d9bce28ec70b419b818e066c063837d0e5219048528e310f550d9628c83650a710e5e0878f2286fb0cac063436f9f86439c67143658f5a1eac72a92290b41066e6498c9509d6066a195c1df065509de175835e815702ac0bb40b99f020d942898277017236221b4c55b0f6109de03f836501b20074565827686cb3f8c03f853100aa30521b1c5bf0b410d7e35b8e12854b0c9429780d51cf2008481c80671a563edc1b741838f8e1c6c09340b9860202a204cc56b073901fe15280b900ae13bc04c818300fe30ec04b84ef0555060e05c81830a5e14642778fbd069f0d3c3d5435d9a9a1e5c1ae8bc485570aac898434f8f2e0d8a04cc183054a00c405c834f06be0d9418387271bf2031c04c876d2586091421591fb053e043c8af42ab8062015c25882aa86cb00c402b84ef09620d9404b913105571eac11887ab05561e5c34391488107020c3d0436586be0124289803100ae13bc64986b705e244c43d687af0ef21bdc03d82fb063a4b0c704829f07c6063c8ef836886bf13bc1be8307072e13bc1b2835e86fb13bc1be876d048a0e5c1af82f109de17941c58d70872f32541bfcdf1226d0df62778c9316d22d941ab437b8d1a46d2190c52f01ba40c41904379a58a44da1b2c4ef226e1794246878b053e35349094363a29217e46be435f96e22db41ab435d8b523fa21abd1310557025c01880570a3213bc25887ad0f561ebc6a687970dee35545e291491fd201ec149845d027e0aac39987e50992174c806434f9f02060a152c2a503063b4c1a78c571ca202e21a7c2a5030602e476984ef069e323c1ab879b00ae35343cb904b23a245221abcb5b0092144c04283538d861e821a7cb5b05af021413842a58172060c88c84ef04d233920c1c0b900ae13bc0c182a505ae316403fc2f31e32493403f42d78062206c1548db521710a9603985310216015c27782a518b2338416b8ced069e17cc30989bd053e189c78c434f83661f22152cfc50f5a1c043c68ee918ae0d4c017804b1f8a1eb43808ee915da13bc28c87ab0f2e3fa43d786f70f66380c3bc8de70c822d9c3438057217201e414f82a5055a04f42f9824f1c3239f41418c5b19760e1417086330bf61f943998479069e115c20f435389de203462e41838172015c28c84ef030600c413e824d0a6e1eac3d787970dee4524926807a849b14c445841838172060c0398531049a0cde761862e849b13bc83a855b0f6206d40ce802319c5060e2778531030609f46768055226e4b14648418389de14c40c1824d19d9060e02b84ef030600cc6728641066d060e320805709de42e43ad87ad0f1a060c40683379d8639a464a830d1f85060e277853119ca01540c18c8e862b0bb475742d789de3c42158c02d0066317213ec4ef0f060462134c5bf04d1093645882688473464c06340b9817208e4673824d006209f417c8c5f19ea06dc147c6b7076109f605c8c5f0472339c1798fc10e0a35dc37f8d4d04fa09340398531051e325c081851d00a2359c4ce830d0a6a0db4250827f19e90a3e7e087010f5a1c146bb86ff05e60c94297851b214a16fc13f8cf524060a3c3048d7c851f025491286250c3623543b4427f836e13ea13ec0b9047209ee62f8b5919cd02e6126823919ce00c45bd808504f633e402485130fe641d42ef855b0b7e09c464b80b90b3e1f2c3e187c70e8638c438d80c70e4e04e467a4271803a144c192852f04e102e60c781b501720c1c67a427b849a0cd411c8ce716f22dd427885e51ae61e2c6a68f81192e1474028848d146a03046b382a305561efa126c23919ce33bc1268c5f1e7a1c043d68548849b09342788cf919de2dec03980850a62012428990750f42156c28d85bf085e063c361837f1071093611c8ce719de0aa401880730a620b9c7c5864119f242ec64b827b18be042c78c8d83049a463a13dc01d16f609de04285130a5e0cbc138c50d04b7144c0248bb10f4108e611c8cf909e2096c7888c5e84df1634100858a84b7446411c8cf909e200cc2988cef00aa190464b90bb0a3a0a7c8c69160849b0c3428b8fc68473)) (q (ReplayFast.packedGroup 6 0x7fc5fc44038a26021412dc52f065e3d1c12d83d485af2fd4567840305ae306a201c5c50a32374c8108c1d0f5a1c941978e870602100c601442b88562fea216ce87185910ae01185c50a323e0461390210f5a1c9428c8dd3185a0cbc7438301080630221b4c36920e910a629791d8834f0bc409bc1a7026d107e32086d6883713ac7f7803f22b910660199186882f13bc02b8eac82332fa4097811918c90a161428c6e882b156c7bf41178a5e045a209c05d035e42f4204cd0b08123e12205c1af0efe05d2204c56f23650a165f5811918cd09ee0188159256907062c0857d137504663dd8f9f0231062e7438c0880ff1d64011c18b00fe305c0e082cd0046317c5bc8b7508120a1467c840b0c2618442ef85f30bf2339c13d8fc109ea14d4733879f0366313c30d86b30d6a175c3d2855d0e25102e0c5807f182e008c62f81c101c6325c28e8ccc88130bcc88c8ce6850b062c0118f7b18bd07060c58cef0c82008c62f8035215d062e0e09119031508de36186d88317070411b82cd2432062c0428035050a35b437f87010f5a10221b3c09506cd102601a809503660d9a142c2e105e60bd496185ab050a338a1b3c3b1224e186c8524237838244640c5807f181e070417980230a620d9c08181b30812427c17c81c3046d10266078c1303920ffe1c586b712fa3bdc4b5436780fe062c0e082f30656304c84f82f9018e34a48ba432b836600dc147418b8382062c011807f17c60b3492d8023031601fc5f1808515e2315c0e080e318760b3418e86130bde3e54063909f1b3e316c65d81c90ec20e741c58e97053b3934513428587da00841954283859a01142f982831bea0a141819116849b0d9c95741c18316070414e83ff0382025428c8ce1006e3f0437f870103661eb4126853b177a0ec21ffc1c10a32190466641178c12476200ec01d022d02b600e80ac82a300740a843d9803a414a1ebc01d0d4909b600e826c87ab0074286402b803a00aa14ec7eb1edd07060c5802300fe02142988be315e20a7408381c1016b17cc12882c70e56456c3f38df512e63d7c2829117016a0f642228d5b139e1b2435741c1808a2bc404281c10042018418ace7f1a6d070662c8c570bba01145788519010a0234045829f057a0b3c0b29245209239fc12283150f5a070218ac03b05ce2bc4042873d04ce177c3f38df50a02397c4e7429d8046062c03f8be300be3164320804515e2021475381cb053a0af41678bc306290f3686e87ac853b017c75381cb15e2021414e81ef062b031c0a490472149082e14f82bd059e0d345e18822838316fc810418b804601fc0c581c10416495c9088c14841701fc011818b03820214298831516e6305467682ed079a010c163820b020e4abc1f6832d05fa396a1e6c18b062a33b428c8ce5075b00dc1bec5bf197d0c562988055062a0bb464881b31e350c562988055251a4a3c3208c9083830df418a84eb19e6070488c80e3192a0174166851919ca29d437f87051a9a1e5c6bb8bc50c220e862fc84df072f16a413f41c1862a13ac67982f516e602142988ced072e010c163820b020e4abc8f1832d1ca60b7c1fa81c112ca31244b7833d12d1082e163804316e6017c0349143066607bc0e5820b018d0e5e18a84eb19da19042988cf305ea14641858ce5006e32fc1cb810713390e5e2de8b73010a470402f8ea7065e0b643ee801b1f061cec14e4315862a495c679911924ae038c64a805d05ea1464672803714ea37b437f8d4d0f2e2bca18ac519062a33cc67682f50c82394c6dc43158a62015418a8641025e324417a928e862b00e4946831505ea04ba1bed25718290de6320918e86df0afc02189d886570b342d5827780360a720c5c0230a62370c62e85bf232d057e2fc863e81733fd42614083873a2692011c08300461fb405c40998132269205cc0830046362418080b919de008c0af83d704ed02e604180231b120c0404180231072063c6c482e10a260de40af80410172021417f818b16c604bc67086b70fce093483a85df257e156c38685a50f4235543e581c507f20c343a182df048a48220c5c3a10c82062a011c08302be2ea401140b19ac2023404890c52559008e1b7832b19f2008c1bc815f0082020c1be830101610df60c78563021e2e82195c36f06f20df41958cec86fb0e5c1b7c15f06de0df4677436f86f214c41b78ced09d60f344588fd686df0dbc1bcc083075a1fb41d680b9192210241ea419b8c8240448be415f810602e403f8c1708161fb441c818f1b12057c1808c1282bf066c608408380fe057c0778c17096202e45f9805d0a3a020c1838e87018e44641ff8c0e8107057c077807f182e2b2c05c8bf3010a0de460a851300920bec96180831c110de61bc840fa232303a205cc1509d62c445f943af9d8a0a720afc0b902be0ebc6778c910962146402e832b19da008c1808df9031e043c1ff8f2319c10cae195802286f313ac1bc43af82be02e42988109075e10241808e871bf2031c0c7810f20ea156c5d044098172325c28c83011bf2063c83a855b0b7e10ba202c18f07e70da484a43af9d0e0e5c1d78b7b008202e4042830107e6339c7348e4f058e0cb46ad829c87e7031c32082e703e6077c51e43979d0e190406383af00ba14741f98e69061a3f0c275843b072d0fce18080c700ba12c428e840509d6) (ReplayFast.packedGroup 6 0x1c642d183910259106e0ce810f0962106c60f8c9f00ae00bc32080db16ce17e42978f33065e18fc0108ff71d91106e89884050f5a1c948fb440584fa2fea1a9c09b09aa00748e68f9506a6106c2028bba81071f9c1c585ef0105106e1a980ed00821904858836519a90d4e20b851300920d4c02e84b1005e0ebc59c8b3b0c823f147e190bb13922d9c3d58b5f061e0c4415681570c2a3df21a9c05d0a322b1c56286410a723f0c3d5830d0f2e40242fc83530c71105e604827d198d1026289840181b607c405443eb8ea613221e3d0b3256d0ebe04b82aa863f03b4599804f02ce0c7c2fc8dc4869f45ac89843098d6e1672142c5bd1c75093627584ef17f5007603f801d05c60a1488c8085058e17cc8b680b50a62041c2f98df5058e010c02f824c850b008c03f801d0b8a14641428fef20424464637428587d64464184828485c701fc00e82e30046171428c83af0be60f1c1a783eb9eca1eaa1e3c4ef00461eec3d582e300fe00741d785f30096133c2808f2a875f017429884171b363ab2171c0230b8a01fc00e851905c61eec7f78beb0be60d3e810925f17cd0b8e011807f003a1ebc37b82e300fe4464011807f003a14641a78be71ba627fc5f4434f8f5e1bdc86a802286131464298805518de374c4ff8c7485c743545ef401da232008c1718309058e390402e8011008e0d3c8968d4d0f563fbc6678ba51d0e093c7348e9f1cda385c00e8329065a0fe433f8e0b0c221af431a86d4869f171428c83c720410c262988337078e171428c87bb1fde408461342e3a2323904011830909d60d3c2e28519058e398465382e320410d3e27784eb1d862fea184c0230a323e843ac82e385c63b0c65342e38f5a1c9428c8dd302f63b0c656908f19110a163ac8c4284f746bc00e89e6849b09347104277885a3022126ce19222e39f2125c6bf0c71082e0e586bf0b7107be29783d4823315bc0d4811880ff01fc0e0c02302ef01740d48409061104667c291b31a1503465e28d5503960c34058c6eb031901fe03f811902ee02c40688c3d15d614640118085038230fc166909f063a310417886b7035e424c3e5877d0c26367c0e4838b24a23a5a0e0c1710046171429883350c82374c810810718821eb41f78e55035220640ba86b3136627841f58775136d03460118c390a32065c2e281cf23461cc43e882131fda05542b785890ab6410c7bf40b18232017c0718177008a01fc04281c115f2034407180230b8a1464626852f0161070601181190b8a146481087ab0f4e017c8bc417780fe008c0bb8c3d0836310a0bbc53100fe145408c8023146e14bc1ea85c518ce14640718c6f00be3a9c0e5832f0a5e40843d98e0305ce190457e808502ee09340e0900503de09da0bbc5c50a32038c63783cd2041046601185c500fe04645ef827b18790466011807f041604640bb82851582008c08c8177064a14bc2e28519010a092c5f082e30f321f4472f85dd1afa45e44e787dd0bf2007c02780672416137c6cf85591d9d0b8e72a9093213e2fa2125c023023205dc192852f0b8a146412587d1039e46aa125c3251caa47148a5855b17d20be49018117049505de2e28be704f6318a08cc5c50a3214c419a8dd32042042c08c87ad0e4a0b8c1978f330eaa00840e582df07c60fbc5f0819702ed0b8e19a85310216190427789be8417082c1428be508362faa142c52f069e1eea126cc510836312a105c53100aa0a120e0c05f0415034675381ef03da0eba058c32f235248f203fc023016201fc83a855b252901fe058807f01a2144c01185c50a321f9c0e090750bbe0b8c12690750ab6144c2e28a2f1d0e04bc01381af08024922126c55b04990b8e83a855b0b8a14641268997190a471437787c2849b171481087ad035244ba068c5130046171428c81c101a209345178c9a849b374c21540d1a0ea156c2e28c83032e10bc4cb8c9a8163008c03f80d105c602c4796824d1d0e104c20f443f8d6e171486d87ad1caa390a20fcc25025d093601180d100ba00442e28ccf059a093466a82f10d6e03bc220424d80460174008804101de0b345a58085049902c63ac8d0100ba004466382cd01de2e44020808505f602c2171c05d083e008a068c0d1087e0b8a0dec0ef0379110617d899f13321b441b8443f9fc6106c6128ca68837179420d42e38eb2327c0718d0081a314646e982e3131e03447f1843b9d0e32b2068c08505c6263c28c8dd3087633546448b4b06020342171c5191ba614c421d82e3085628dc7438d06887714642e290210f5a1eac3d387251ba6065c0e79133230510ae7438c9c85c7320c51b8cc6837b0c1c0de8b9e838341d428987e70082036402f8e61011618240e0413780760b8c09b4403801e482209cc04101b2017c09c40d180be036402090fb0a02034209cce61011618242be89df137e135c4e5407f804601fc09c84170856008c02e85c51eaa1b5c201870d20ea186c72a9290886f1c9c0de81091071095612a90748857008c02e801118123a1c2098c2c8807025c28c84b11df23d520a6c2fb063a053209cc02300fe4a0c09c842a85af2fc47438bf88273012428980230b8a0b5c21b9075099e156c2ef840317ee06a401d859f0f961f0c3e387431a921c6c4e88bf10e4e04e45fc4439864a0dea12dc51304b510de01185190a620cd46e984030212))) (q (q (ReplayFast.packedGroup 6 0x1eb47e1830f062212c413e8687012e00bc7a582310dc205742ea8e4880e303cc0dc87a2802b026c26a801d002a4a2c044401580e2022404d84d505c6135407987a303720052038c09b09aa0b8c03882250112146429884d509de13ac61380831812067408d824d01b604e410c89848237043c0ce805d1e45020e11284ef09d605c40c5821080e30894044808303721dec74f83f90a0a0794734824f03d6096c02384d5065201c4015811b239a39a474f846b0e7e2c8c4f582510502412212dc51900ba439c6b38d4d0f3508967208088813305a412d408981361354044801d01323b94112831f837e1782112c5ad04490b5e0da83fe844b03cc27584ef0a62135460f898507160bc435b82fb075d0266112809901361354044801d059e13ac2778c1f184e093417380db03d6105c0ce8139185a06fc18089668273309c3208138844b026c26a801d044a0b3e599826b82d2018412dc1d921e23602112c099011213ac2778c27044a0ff47ca8276844b0224108c4d509d6190429883c5130904e635b80b38b7e3a4c85240998422026c26a801d013204e432e80ed0a26012489f8b1702d23c4c59981670f4246ec167806107ee02ca09cc09b09aa00740768d8905c21fcc28c864120ea144c7a281bf031e156c024813907a610bc7098b19163616f435881670f421b14369421180ba026c26a801d01321464108865d0a263d140df812f0d6e03b40c787ef20ea156c02482250b461f0c6a68d491ace458c18683e305be00845994225967e059c0b487a123760fdc16f85cb2371084604d84d5003a02647ca80ed0fe6144c7a281bf0fde01241e98b431682059c789832d0d8e49f2059d04905bd0266044809b09aa007427780990166197412d8bf68167144c200826b07a62fe204cc0990112026c26a801d09de10040598f95180902ce04c808909de0f4c7ca8c0681330224277809b09aa00743f990750092144c0dc80b30bd2026432e8ad31b3e273c2b481e507f2062410f8a52813319043f985e91d0e012428981b9016641d433e856901322b5c56a86651b3e1b0c1fc841d044a062204ccdf905c206d41af408985ae084404c80890136135400e837f010607ac07981b908760bc40da90be85af026404480830136135400e81eb1be2203464f42118132022410882d70106026c26a801d03723a8c28291810a0201040f58357194e2c5c2df831e86af020c04d84d5003a06e407681eb131e19047438cad036a25e216bc2110106026c26a801d03d6026404482d7239a329a16bc98f08090846041809b09aa00740f580990112146464f91d5193504760dc80f310710266044809b09aa007404181b9107203cc3f781eb02e2146404c8bf70c8214e43d68e550b7e0b5c35b83bc8133020c0f587ef037220e4079811d010606e441c80f304fa3a1c09781b50131047664d8bf50c8200bc85c924d16cd022604d84d5003a020c0dc85e1011208441ab8097055604721abc2110112197404b82ab0092144c0418b8b0f42164489887ab1a9a0b061fc80d0842302247e287ab0c822d9c02e8fc3061e1ebc37b87ad04fa025c258900d0c2a13243f086e7005e08444e486e1023f047c3d840898112020c28c85bf0a6e1eb4743812f0d6e06d495f411d812e3c746804089810602243f7811d1d0e0a9c60e411d8112020c0dc8df905c21fbc02485130a32190429c87ab1a9a2f140e589ef0f2e402482e813f0f66380c3d6873d0e321ed402e8fc306220c3c04b84b11d0e0a9c08e8ad7021a3c943d040898a32190429c87ad0f1a020c7438089101a0a9c683408981063a1c4c7808900820a9c6164089931e020c74385190c8214e43d58d4d178a072c4f78797201217e402e8fc3061a06e41538bb9185a3a8c07685010a0a335c31f81e501a2007c2378ec501110a9e320836484d7036c054411d8d0e00ec36f826b049213243f2873307120a9c00283510bbe0f2c8a684d28107026c26a801d023a3b94041417b9f022fe208ec09b09aa007404191cd09aa03cc08e82fb002a331c0bd8c0921ea0f1c66a417b9f0232245a28b4906ad047604191cd09aa05ec00ac0f304320c140238f81049e3b6400a83170cb6193c1608e6d1be60e641d5811d0056456c038417b8b5a067408784b106d2015c017817a878f0bc435b838b075f264c77b899e86d3067408783350cba12c460f8adb007612945fd805d02f70bec18e8ec88107020c8e6809b09aa00740bd8369021e067472085192516309c02b8ec31e46329a1b4ce41199d05ee0bd8e411d86322402e864121ce3f0a0bdc51902f61eb4320853882f71c940bd43538b9614bc5098fd91f56421a0f8c5c50045020e8e6809b09aa00741a981f101da0da42898c6d025e0fcc0418cc486d303b46808ccf033a3c4c4b881bf078e04ba0f8c3cd06d2331460283af190a036c0f88839025e063c04cd0750ad60ff41c5839d0132288c05382f114d110060df8f48879b333c7ca8ca701b614bc19780d52262072c1e643538136135400e91cd06a6106c20080ed0856144c636913f1906020c6434401882e144c2008c8304fa2fc2215d1e91911106e1a9809b09aa00748e6836908350fce0ce83f2883f0e742b5867f20e1026604c907486d306741b4441b8a32106c8f48c9f007603b4020819d021e42c43208cad0a721adc1c587ad1caa) (ReplayFast.packedGroup 6 0x68e0d18e3087ef427c61743f380a2097a1f8c1df0b7e3e9a1f5c0071ea50f962e283d3839a47e21e6c57919710f1e2a78eb1205904d61c581b102690f162df8e9521490db663080351e2d0c8e191849306d9088e1c58a7505de088c38143bd83461f5209acf2f02690ebe3a287cc875b06a460c43a38cf2273c353912a84d3148402e82688737068c62a439983aa41421c4cedd19950e1e34382631a820e1c3b38dca86ff43e48268cfa86f33d3467d43698d621f8a1b3cec522850d9614b82d086c706fc009435f99ba2a3c67d434f9846332c016821c8157077c05542a7986a4a9c67d4269839a02aa121c0331f120f920e0c2f505da04ba0cdc1b30c820bb48aa80a082bf08fc58a824282730bd42e2835e802b04e400a409f836e04ba00ec2c70086393c74e90ad07da356c1949142802b00540fe84d50039005600a9119004d00560af8015038213bc04f826918dd027e00a815f013e0704277805d004e19040cd8fc3061a42b41538c7482bf027c0e08027009609442f98f6f099e15a42b5815f09de005405e8af90cca14043618dcc82bf009c12884ef0c82057a0e0c1c1004e027c26a8023002a0d3c1358be6869f13540118027069e09ae02182c702d209ac047434f8c82017401380150a3214c426a8d9b157e2aec5f58fc30a720c3418787ad0f5642b46f3879717d241748048e6f23de15c42f141c1813e009c7b7856b0ad2156c2f98251002a07041868d550e1a096c3978ac1157a2e745f441c1804e012c2f984cf0a023dbc2b5856904a2388c6d1863c82bf140402e802721423f0c3d5830d0f2e388c8048da302bd027e013801504a2027c27781c1187e2bac5748fc503361eb46218f6f0ab6273c0a9825b188107060e0809f89aa008c01380150a32027c61f8bdf00860b1c0b4808f009e19041998c4309d645f43d587971e16136a199c2c724b5027e01384d500460054298809f227e2f9c3208332813f015457d8afd013e2faa199c9ff078a2fa2141d13d00420a0c79c411f8bf2423480787988237172c01140c38b96401a03fc4750665009e00a80c302722bd408d84ef004e0cd426a807f0cba14642528c3d012e44c41a787ab1a9a1e5c6aa8bc5211a078c14985d307d60c4a061c11b0062009c26a813900fe015c2778519226216fc3d592b50f2e1e9c0aa831d0185046e01384d5027201fc00a811b01c60cd432e8ac10949046e01384d5027201fc00a85ad17be047c5f48027002a04e426a807f0b5a2f7c84f811a823f06d400a85ad0b7e0c7435b83fd00ba14641b187c31caa3534718811f17c215bc1b585cb010636542c1435f835a0d5e35b8c4e85c715bc89a42d79e8e1292161c65320dd0b061c581b1024d0aae19a865d059a011490c8ae2804f0e8c0134285a01a454a140c6b11a5909f60d6917284b7395459a424d836a168a125c1791a4e2002105c78904163a9a118d1c10d7e1b1c2d98f83058508960b485cb1b0207642b7855b0b66167435f926084333eac0ec40278272009a0c5c02106161c8a09cc0950271009e26a807f004e00540c58c4318ce2bec6378afd1c7e09f45f5418b89aa01fc00a818b187e005489f8be7038313bc28c91310f561e5c8ee418b8c82135403f801503160b9c13e81c102d244fc5748aeb0b7e172c0ec85dd14f2273c18586c30d721b4a0e0c4d500fe005428c8ac1157a2f7c85287ad0f561c943cb832f0bba10a42fc86030382008402787231cfe0b7c26f830b1f560fc42b78211939e16220e0c32f0a5e3a9c78681cb24b9062e00a8519187a4294297913f0f562f943cb84ef23b6423209fcd4d010504e62df8519006a06cc7f590a9138a2ef437f40d1a0fe3b3a041c5910581009e013808300ba1354068909b0b7e05a402e85191a9a1e5c3d38d67061a030a068cf570045030e6c0856f01a1009e041801509aa01fc0618c6f002a16fc0b48c6309aa172c6c081d90aa215e42b58f950756053c626839b032a0c2c0138533025d047e3cc87d101a1030e26a807f0106190428c805d214a1eac6a68d67061a1e9c3cb85bf0186034626f85b30bf2092a061c56f150d020e061818f0106034408f8c1b1f8200dc37f87010f5a0d9a08fc0c30106034402e84d505da190408f86d70045047e29880150176041408f41219f56273c2c6411f933a0c2c21e84490fc5034629880150176041426a807f17ce190406880150376046e7ca8be081a32f9c5f282e71e09020e0c7805d0a3213bc041802d1de23d4c37f87010f2e1eb481240c38a62005405d81050a32030c0688c1f17d60eb461340d18a32135427780d1219200b471991ad1bda1c04142802281a30054633827d18dd030e29880150176041406184d5038214c400a80bb020a017428c80d10236306c4f282f3006e3d4c4b381cb0616172c82a411b8a62005405d81050c8206cc4bc40d18a62005405d810517ce190408d80d117c206744bc40d18bba005455e8ac107de42943d58d4d01a214142c88d9f139e132a08dcbe505ae2fa2061c51909aa13bc06181fd1f660072061c4d5004613bc28c802f010604e406182f302363f02061cb89170a3fac38080c2810713bc04b82ab005e13bc00a8c630c82020c4e48121023d04e61768378823737b4380828481133d8c70440838a32017432085390f563534060879720ba04fc80487af0dee)) (q (ReplayFast.packedGroup 6 0x3db40ad416f9832318425d80951dd206cc37f857b0e09056e2e0901703522fbc63f8819005e056402b91010f8d055e2ad89bf1096276c4f08fe10cd6203c3dc879d0bce13dc2798615224e1bfc3e18ee919fe3182046c081011a15ac2b481570216182c309868d0c0617f411582d1074e0f6c33286c30daa1ae43538013061607243b0840682af02342b4855b010212740ad8b8316fe318476781b3202e1b0c1b685bd24c1023604081570996134400c850120621274085860b0c26180c2fe82d107560f7c2c485790ca605bc1d383a9011a44ac21d81c904f210c44cd4157810212fc2ef815702b630646308ce90976025477481b305ca1bfc3828155224e35dc2c6861b1cf5056e2ef818b02b607547258013044231fc61b8d110a320b920c5c10b02df08440c58f3282af127408589bf133a15b44f0830b0d06089c403880f0f3a13cc1108b7d18c233a415482e50422360c0ae815702de056a110c10b042205dc0ad42119e660cbc3ee802100ce1d548cd82de82b7311c5ff8c99194605641724081908a02040ad8167a0ea0114944415b810241d42ad87f30bbe39042b48fe30297052c10885ef0bd201740b38b8316fe3b3c3618b7f17063e5406380831dfe0fe4743870d0d5e004c72a86b10499052e64c8ca302961f2c3e187c70e86352438d89d1026e056a108c4bb03aa059c725800700263dfc7438cde82cf3e140c781af209e37e20adc0131d0e32320a5ccff1931033e28980450f4241d406c805f1cc2491c15e8f830b02033c2a1408186662114040409982d21172040c081161a31fc58480452382084489f8169149602646238d810ad60eac1db916f02963e540b38c550bba0e8c0ad843a842331841088177188d08468e08b0d008a2c2402f87dd06ce3e0c19387890bba053c361821081a718ec2208daa811b11a40e1871f12c5022e0078d4081030114045816902da00d406981070102486404691e3009e097c73f8d5a810305940b68169010211c42ad85810afa11e411083b90d1607e414d4479965600045bf42218afa16040b28ec5044214046e284410bfa11e414d42218afa160402287a10d92150c110829a88e301146fa84cd0c121404708863b20624122069c16502da05a40228ca500be034c90c89e70eaa11c4297863d0a161e82238c5010c761104301836681a701140438f4701a5022e022808b08e2023c0108a4b0ad205446c0457ba24e35dc7904471893a0a7c5258569006a422c3838e0308e21f9c28090310c1629942fe8315939e1b0c72f8315083911c601a8569053e18242f4908b0e0e380c2e58d8108e235944c6826e88e31b0c20e8639062b11dc3b742238a6e06cc1118012811711c402281070116013c2bd87e70a0200d412f9031062915ee0228471020e46ec048849d0c12164c2ad856902a215ec2c5425f96562dfc291825e862b0114045806123760c522c9c045011601848dd84cd0b12140434781510cc6371469b4471808a017c047849d08e216242c5855b0af716f491345618ac2273a238c1171bea15a42bc814f064d11766c085cb1496011423882bd00ca1a3c2bb8367092e1f8c2a187a11b2a140422e4573892e150a2b6c9bf133a278427b90f3044d0f061e08b128a871b1436d43c1a0ca18142bb854306cd089e7f086950d223b5c33489db078226b411389e28927009424945678dfe1e9c8bc45598aca1bc22abcab71fc21a5476b8ab5078236a4549449d85ce0bb463543fb8a5a01ac72389ff0f120cbc7538e990d863c341fd4491893a124422b448d8c024104305829f0bbe123229bc4a30a6d15560b185771b01103620685538726410416883a70a911536300862d208114de70f87e289c70b1c29b449580ca15ec2c084e70c1248121ebc04125710806289852d20ea1fcc03584e50bfe4194100857d0bde0f5c2bd86d3092a0f5222eccbd09c638742ba86050bfe387c36e8491093a11722a4c3a50c0214ac34785750c164a5c76745438aea2c4c2ff84e91c3e159c248857b0daa13443628ece83f707ec712454194a230c229cc55b1e0514de3ff854e8a6714bc743878907aa1b0c2c9451982b230da286ce8708d1142e35483d48a0f35742b94503a256009495444ff820e274a27dc0151a3113d62788dee880f25ac4b6840712cd13be0988d1a89c306ec91944dd8aea138226dc1bb0311135e0168039186904a64fe8aab02522a32269c52f0f8109a60cb8268883313c420c42a59e8e0a92249c019092510f6345843c84031a3c100448d89e2123225eca2b097908861108646804f095c0134299853238f201fc03f1add130e34385e2897b3d1c74040ad815a07ea25bc1b3096d12ee0118cfc813f027c63844b9836a347a25bc19d18a512b668e871318e1125634586a90cca15542a985888927155c0a844798d92273a0a8c1510af111d686185b288e301946d34469873248ac64c4463873232540e78c8888c314ac03284470726450a22ec06508b7111c22944578a560e4c22accbd08a73d645e083be8897112c5168a0d067a2882225c44b06820cfc504444b940e0d2450e44478d1e462a1cdc39b0025110623a84710c7910f633c8dac873706dc1cd443b9dfe061a217c0510a4640bc3858d66885b0644645442b83520f1a20dce8719b5105e0288f96880b15bc1d243ff8a3a35343d389a1206d) (q (ReplayFast.packedGroup 6 0xb9600682e505920c9c1a7cc6117de311c199c40525950c9e13d84d721161bfc3828d77062a35349178327181a423c7228c18864f148c4c143158bea3262172c00d059209ec1408bef057a1f0c2b1813507c2168c009908f08cd0af662382b780a2148c6a68372850309ec26b908b0e0a35dc0d98563026a168a13dcc7d186a32d426b908b0a46269a123cc7d186a32d41c08cfa84631bfc3828b5f1aee13f2048c5010462470431e86370daa11943048f83065e041c04840a7871606d44d48a6b014e289210cc02d07e5082e58990650bfe15d429b41678b962ab20abc5cb13a500ae8198fb0801b082c0ab802b001a41d42ad816700461904123420b8056144c0ab8049001a190472085bf22421f9c26a8073097e125415e415782ae00ac006820b0046190413d90748417003401581571c8216fc28d90210f5a379c72a80150c82082c10c8401185d0866320851b20421eb46f38e5504161ecc70180150802342417382a906a211dc3f985df06d218ca0abc1570055082e8f78a67061100ae00686410a36086415b82810416008c2e190a3002a1eac3d3802b18d20b9c1728107188a26740ea830b13120ff40f983ef226626ca172c05f0046190485187ab0f4e170c28d917884f7156c123c1a9078900ae0118641002a01141238107188a075436b8989009e093c83b802a848f008c32090a30f5a1c9400a80850a36374c63b8b05008a093c72789d104f6314a105c2b704320034320820b020e091c150420b801a16fc10c80650c82146c832856f214a1eac3d3820a848f041c02285bf048e13fa15bc00d04320adc2df80730c82005425f85cb057b2ab44178556856f0864135804512be026214dcd950db90866006821905020054320810b0a360a6c0118bed21461eac6a68e011ba631141088c76853702142a442818336003213cc51b0b7e330c8a08c0e84cf00b41be422ba0ca433c7554219801a099c11580150b9619040cd8b0517da31a458082a905ce16fc4e98a7914c2041418585dd0852180c10c848b03b1099e006822b0b961904133830b206a16fc53c42678b96128c20e86bf0a3616fc85289d30f5604143d38adf20c9097e3f18a3f02b508ae11585f31ede182c2ad8641002a097c0cd8c77036a0f1212fc5cb094642b4126c6350db509260e58d56848f16047e98501224108de0db8356843315a44e784a31c3e08da100c5db02a104de0ea8e4a810306b42e09014801b0204006813702af144c206414b80922a2c1004137801a39040068081026e052c17082eb06c637e20a5c081001a1fcc2f490750ad204dc0a5855b02ae2e5c6888b99026a273c29b8057002606d42d187c31a9a102465180830711055e15490750ab61fcc2ef81350802004c1c581b50431052e83a85690ab61fcc2f485df15ce308c572853705ce04d4009838b036a168c70987cb0e861df40028349084904de83a855b0fe6177c289813702960b841758d89002614cc084414ba0ea156c3f985df0a2617a40a5852f02ae2e5c5cc8ce9139e1c5c1ea85911995052e83a855b0fe6177c2b4814a82af0aa42ad8157006206a40ac88190f961f1c3a1871b1df9055e7a38b7f0ac104de6118c19075a20643e587c30f8e1d0c6a4871b230a04dc8e4400d801a055c115c5f302b5089e2e58cbd0cca15cc229415b8c02182a0abc00d0102154a046c39320820e9c168403b861a072c070400d811a0204006803b0be6012c7b785690ab6172c92d860b056e1a3409a81571612056c6c081631f56125c2a187e3083a3654110c6352159056e127815082af3ba43828d771d9904d635886b70fc6128c009403b8be6012c26785011ede2fbc5738ae505da3fac92d860b0e0e0a7c2fe8e030629003624e808d0102056c0ab800d17b231fc6888e831dd20aa40d987070e061c143a1871b1aee00ec2ad81350b460a04009403b8b9607640aa816305ca177c30992bd1afd0036040808d02b6055c006855b0ad200ec2e582210c16184c14b82d107560f32110c5df0bd2088201dc51f1dd21bfc3818d4d0f2e1bdc016856900ae089c6c0815500ee0a7c30985690ad6015c2ef85e900760b945cb8b9919461994041834e844f15bc2bc84df07560eec2fc811785a2184201dc5df00ae045c0aa816b05ca2e5c5cc84d2801b0204046815b02ae00342ef81d90c16184c0b58364801b015c28f84b1093a089c6358b07161600ec15485cb03b2160c0aa856f100609942a586f50de61cf43cb800504ce137c1c6800d048e0924264876b0fc2185c3db42278a3e00b477486ff0e061e5c37b818b80ae172c0ec924f0b05055e24e84bf17de30dc6118157012a3cf401a851f03662ffc2b687070dfe3c0402e87431a9a449c6068f531aaa18640e5830d067e00140708e0482b704140ab815b0ad2062c3058613052e122c16885451b01088e30586130bf20a5c26f848b1e15062e2b4855b0bbe17a4110802d03162f645ee82231a21088624e8b0918d62c3429b82a900261b8c35b838b0433168c1d780048317015c28f85e90bbe15a477486ff0f2e045c0aa823305ca1f8c20e8b970879045e6c0856f09be17e408b861082df07643058613052e122a0adc1d902d608cc10f841d0d8e12f20abcae715ca177429787dd065e397c31d89cf0c060862046c081021612fc04682570be63dbc2ad815702de) (ReplayFast.packedGroup 6 0x4c3b583011d0e07cc4c4861d1301099e6748d6b097501f66118c1905ce04dc0ea801306023a1c0f98980807f015400e803b007e01f45ff805504ce32dc595815084cf13b42e5824f165e2cac0238e69065a0ca47d581fb0026128c74380ad037e08f2113c6010a5609442aa904109ba0e4c30582c50be2089a03ec07d007e00ec12fc73f02a34104162815083f70f84758880c80fb00fc02a801d00761cfc03e81fb21ce021e02880330a46021a0fdc24f008e1e4c0bbce69065a0ca47d58d810236076203ecae7049e011c2e5813502ee004c0df84a31d0e39a420e847300f905de12782ff008e0bac74f83e307c20a040da87cb0bbe1df49078286810f359c2178f8f0e1901f619480ad1c4900fe02a801d007600340438bff19460aa4173803f00aa2cac03e8013037e02e674381fa80fb015412e8ca2807f015465185e517fe00cc65b851f09da015c6b9803f0f161e543cb86fd1fd201f42b78155026a161c2ad81250171021e00e803b010e004c006805502ee06fc1808e8702c207ee25185cb0aaa1f8c6e78f6707264af40fd41779d0e05dc6118d1119963b7c6a6825e82ef3a1c2f282671ad605dc66f42678bca30340bbc1df1039021e00e80870a46099c12e8c2300a23bbc18681771acd0b3e2e58eef0c0241041c9860b09160d64410826b85360762133c4af04ba308c688805109da097c6a68b5f1aaa186419f8242810f021c29182eb04ba308c0288eef20820c3414f8fba810f1adc13380871a21099e35b852304ba308c01984ed04be0d742b1908884bf13b48f8425d8d6e021e2f28280803b00ec006808704ba097c00e8e391969007667d8bd117aa04dc00e801284bf2114135425d9a1e066c12e88451a49097667d8225196a097400980d917a22f540208d230a02300212ec2e70d6e12041c5840a844b147c67d805d026e004c743835e83373bd41674087908a021a0a8ce69065a115a043c0550076021c65b82cf097617040ea813700263a1c8fc8cde810f015401d800d02a2021c0cd8225002632642e08e870a1a47e46464225993217048a587c70f1e138a0cdc05d0336004c9518e691d0e0c3450b80c6833739a41868d5502ef1c3472a83e0810f021c65185e502ee1434743881d191905de65185e51932170417e4087808205dc00980870d6e04dc5c18b7f19d217948e082250b7a066c41082011f061f14123419b99d2004c4ee861309120e2c4d5417782ee33a474385e508d22074063408780ba147c0208013026e2e0c5bf8ce9238208942de819b104208040438f831ece091e36386d28403162c2c6826f0aa208020cdc6130c16021c2fc858b0b1a15bc2ad819b09bd089667485e505f9066e12e8c3082a30b3c01d411b8aa2054201dc00d04be00ec0cd811b048a146c00a82671865046e0cd803b0c82097c02a8e71002a0ba45f68c4509e216fc0288ead0236274a0cdc03b04be0034112819b048b005463d42258076097c320851b0b7e42943d687ab1caa1e9c11285f5004500ee12f8247007601541228c7f188e017417192a318c10b8e6238c7f04d631ac171878b0a810b8e63585e500ba353476e8d55178a315418681cb01c2004c35b8281836a3a82122c2ed05c600ee123825f001a31f41768d25050232d402e803b06f2353c1bf403b98fa349428f8281196a01741768bcf04d6343c01b8f3d0e0e1bfc38287430efa35343cb803b1aee35545e2801306160c34188830f03c206dc35b827f1c4e0b642d483e3048a137c210833d070d00ee6a6922f1aaa2f1401d8cdc8503147c176805f1e6a33ec1bf85c10acd091e12f824700aa0a045f78c4718fe0b9427691f11ad631ac2768523012e2c1c6a68797224e35547fe908d061a0c3c2b890ad09860bf637183c685cb2fbc63f84ed188e148c1ae91f08503091c02a84af04be0254176904d0dfe1c147338d7705010b8e82687051aee399c37f809500aa12bc12f82818502449c71b87a8848f003412f851518fa30d469284d705c6042c123821101510b8e63e82ed1c661bfc3cb87051aee1c0c37b8d4d0e0e1df428f805717a22f5409a82e3196a35545e2922f061a072c66e80e10026389c0db83e30b4610842ad833d1cd60762171c0570fba14bc197863b04f717e4301827985c6137a12fc84504f61904172832700aa39c417e86410a360bb482683b5133a1c1c13c830b1bf6128c12f432785ca09ec320800d069e0c9c6338c4317d60b9c154805112c22aca193c00d04f60b94193434f8c82146c296806b064e319c5f582e7055216fc85287b30f56380c3d38351069a11dc1868eab1faa072c08585b7214e3daa193c51b0b7e19046618cbf005a307a172c27b0c820b9402a8e7105d20bf685287ab02ae26fc2788bdf057a2f8a0abc5bf02ad0ba628d803906f90b9613d8641001a0b9408282e918862fac2df805113a61b5c2e58c5c85d3041432082ed133a190428d85bf214a32fc3d6802d0e020ba417e8c2c85cb09ec28d800d05ca0fec0858c5d1ba6084463a42e584f600341fd82ed0c82146c2df9141197e00b460a42b785022d7a13dc84504f50a060d98f410ac613f213dc00d05ca0a04164834f04f6135c84586ff0e0a35dc15b8c1917fe0af62959122856f0adc18a4281864e01541408c6b17de311c15482bd00a21bcc3c58265072230c2193c2c904f5))))) (q (q (q (ReplayFast.packedGroup 6 0x59c68e851f0b9605a489f8cab00ba06cc7ca80351ea6334c0e5819482cf346c02a8cab02ce347432e800c82cf148c01c805d043a334c2e58169032a04f60e581b31ea5027e002809f0279054634684e6827b04bc09e81510a3622c40b38c5921261f0c6a687a702fe042c5f380151c0231c48688c3e827b04f40bb8c6f002a31c40cfc65d0a9105fe00a884518e105de0b3813d9a3631cc0e0812f036e1adc05087051aee168c2ad8f6f03b20c2c68290cb071628441148992813f0154002813d02a2027c0b38c59187e2f9c0ea84f11f45027e422809e82cf059c0974151825e31cc67881c10b8208da09ec0050cba04f40a8809f097e00320b3c1c102af16fc11b4151800a04f402a8e71013e055c0a88c3f091a2f9a0a8c12f0382413438287011aee1eb4898853504fd027e00a812f013e31c401c828e827b04bc63981b70072070405187051aee0f8208dc0230356347a086c32f23ae1e22076c4e91799036615a846081670b9c1768c66814b067c37f902a808f10b4011403f804201f2006c1690b9636042aa8a4b1aca15d4006403b83aa49a45e2400d9f3a091c3bb822e800b00fc002800d0076011c05980d90c820294761810881b3190407680d9014903b600a86410a3603b40118cb31ba6367420d8d1e81db190485287ad0e4a146c699810d01da32546e98cad1d0e118c84b8c8881db34cc17f8641214a1eac2df852b1d3e0ffc0ea8463023605fc0768cf28167011c002803f001a00ec059873f0a36190485287ab02a2353400a8c3303d60144094d0e71acd03b617581b5143102ce32080ed014b21340b34047800a00fc006803b014a02cc02382c90c8242943d98e03002a146c61980231a1a374c17382a91a3e0d44241847d214a1ed439a87ab0f4e00542df851b1d0e0c0466d8a7b039e065c7f691cf0c8a04f41094047802a011c32090a50f561e9c6a687b31c0604a40fc40b3802a05dc05d83d7016505de00a8845008f146c01180471ba6347a052c005007e1904006803b214a1ecc70180a502ee07ac00e81f98c822fec64f82e7055225841a641eb802a00746594177802a2114059cfe3196502960028641214a1ebc37b87ab1a9a1ecc7018015007e003428d803b014a02cc32090a50f561e9c6a681298b7e146c77786010a560c3431b904b0d7e013c23a40b3986634340288edf1dd60b9c154826519b6072c1a88155037245ea052c04101da42c477a8641002a347c35b84b9016500fe01f80050c820294257803b025240640b3c84b050a0bfc6c8899d031e188c0594129800a00fc01d80a50c8242943d68e55002a16fc02a81770e7e0bfc0948e8702a247cc64541298c8204a45fc84f102cd05de32090a50f56353400a85bf05fe39a4186904b1ab2013c02881771d0e1e04605417782521e04617412985d6172c53c411b9d0e39a4063830d1ab1029602a80050c8200ec01f811b2032278405283fd025207dc4d6804720820e4c8d341298c820b9c180899c814b190485287ad1bce1eac28d80a5137e13c4094843f23de1794607412998260af45fc411b807e001402a803b001a05dc0f581bf0c8242943d6878d023616fc25781f91d6a13c4848892f137e2ab4518855b0b360a1411a8ab10c4204a42228a7683f306fc56680b883d7190485287ad0f1a07e460e8eb509e242442ef855b03d507e632090a50f5a379c72a85bf23de0c242ef855b098207ae0b789be82ef190485287ad0f1a453a08dc5bf0c82005485287ad1bce1e3405281bf0236308465083f12361046e32082e70bca30c431985cb0b3628ca052c641214a1eb46f38e55002a02941f08d08814b19044d185e523de30ba01fc005007e2114320926b0045011e01180150c820c0474381f3008e328464582e7039e28f2023c0150c8236740ea8cc905ce28f201fc19b0075001601d80051d860014006803f0076343c00e8cfb008e0b24692404785ce147c2e0832f0f121afc023801306023a1c16d8cdd07c6065c8e7872d2305011e35b8e4b212606bc24081cb0f963b1c520401d81b607ac12c8f33002e42c2002c01d001a00fc61a8cb500a20a9c006803b003a00fc002825f049e011c5e88bd502ed021e7d5807d8b1a046c2c54005996a30d40028cfb044a4b2c2028d24800b32d461a80511a1e0aa42918bd117aa0014300852b1dde371431b830d06521afc6b3870f0e221bdc3e98781074a40a41328f590ade125c0aa85bb0b6618440e585bd1b0e08f40df82ce800b32d469280051a1e3e5466e81b91d0e3c540098395036a417a002cd25196a30d468782e70552148c5e88bd5026a3e5466e8e87002606d41c580050e1a01f46aa801b014a1c22002ce550e7a168c002855b0bbe05ba03ec5cb00a21bd4386879904ca020c1118155040100fe02a801d007600fc80c807d17fe021c0238c990b820bfc1278d91031e0c543e3856302b20f1c38d87e9024d021e02a8bff193240646518d6b055232dc29586012052410495e81f905ce1704777830d010e004c180850d1301021e1738d7b09021d5c1a5407d803a00fc80c8055007601f4257873f1cd20c341338287010e13b40a884ba84cf39a41868523183204dc0ea8013018a3a1c3868725230901f680c80550a4612bc03e8051050e33a413385e51dde0c346b3870d0f1a153a143c523012e380409b81d50e1a) (ReplayFast.packedGroup 6 0xa3480582ae825f01242898b27029904b60ac8417195d042e0d481832491033e0aa8264815702ac00a8a0f186502ae067810b01e602ac00a80ed063e283c68f86b705e20bec96185e106462a444cf410b821604a65078022821719740678f81021600547c38129025a336a094c015024e2f1c5e5805f1d0e347a093c52b197a1ff2085c015141e32ca055c0cf1f02042c09380ab004607c400a929b196502ae03880aa824f0054686410b9f02042c0938333025104b60638333191104a688c8ce4824f446464f410b9f0202ac076c1b90bc102ae17d91192586178464f8cc707c6063c28e80510155033e0678015141e31ea067d119019e03b4616832b183d03e60db83ce81db033c88c865d024e03b400a92411f821bfc6a6810b02522bbc18680f882532c8c3fe40ed802a03b46864127819e446400a92410592042e0ab8d1e819f1974067801518662b6c3fe40cf819e042c7d886ff1a9a00545078e011965042e06780152232283c0118d0d1966127c28e8fc10dfe1c143d38d770b960dac20e86b10d7e16fc2d9853907a103e61bd87fc81db2e443fe40cf8cba033c00a8a0f213e044c66d40cf819e0b2401140cf802a03b425240c19fd602e63828d77212500f6087803d032e0f1c2a7881d040e365a05acff51861029e69983f5171d027e1c581b10259024617689c68057005463440299f921bfa001c1a12156000c1f5401da0b2389a006ca4301410016014800d005600740028091002a19740a58023175a033c614809f0322334204fc015175a012428987a10b2207ba048c005003a33c45da8029001a00ac32e80cf029630ac2e08d1d0122334c04cc1cf13a239d46ab40919856015c2e08baf176606a4017815901221bd439880771aae085c1e481d703a641d42ad8e410b3e34143e382a30e361ce4093878507161212048ce5523950046006801d002200aa014c02b001a001400e80118052067c00a8ca900462e9c5d5805f025e3a1c668801120ea001c20a402980560074006800519e232ac0148d1d1956170483a855b0352167c15e87c2805700ac1648005001a007401580910132211407c409999da3244422848d182102466788d1b00aa32ac5d78bb300be004c20281d50a4616d43e887d70e4a1c5471491e080bf148c2e0805e80570014015809100aa13ea048c01d0056003400280230b7e146c00a8ba71756346465481d500be04bc74391f919a1017e0ea9093035e1f0c3e68d4d0f4e352c39a8f4d03a203142db8617042a016c7ed845f08fd00ae00e800d000a33c468d8d1d00aa32ac014c1d50a3e17045e2870d0e2239543e990930b6e004c2f68e8704d2334a00ec00d000a00a432e8549003a16fc32e8015175a172c3f990750bde15a4720802b1a0604bc1ce82f1014d00a6002800d0052017c00e80910b96128c6e781bf0cba0e4c04c80db1baa3c546fe40998cba06fc11380b8812302645d2865d01210266097865d03f613c456980918aaa172c11386010726182c24b88210f8a1b7202fc01d09f600748e681310436309a014c19b001900760cd802908020072015c5e90a6d0076097802b1072063c0dc8cd3021e1adc83a855b0b461f0c6a483bd003a32aa015c12f0d6e30ac06d8cab00a2148c83a855b0ad606d42d187c31a9a068c0608d6719a6072c18681b9005634141ce818507160a72014c19b0052017c32e8227037e346c02a865d0171017e68d8055195630ac277805123e2353476e91e08053066c68d8055195604bc6158051005100ae6a6812880531adc29183e105021f0c2f28d4d02523412006c0050cba017c006802b18b205fc5f3802918de00542a48c70805301542788029187d00ae006805f013e0014048810b016a197445885490a36026407c80550056309a07cc7810c020e94027860b0ade177c85e8bf70832329a04cc51b19da2d845ae8c1100aa00e427884f50132324205ac0151852008c085851b043208446544091801a017c00280b500aa211428d865d0046170c00a8bad1a3201140d684ad1bfe00d42ad86ff076237d426687a70d62024205ac845002a041c32e802319522eb42e181d5026a0114000855b099a140405a83ff01f2340a04cc13b22d100360028099001a017c04f84a30b96373c0fe83fd0cba16fc0b3820b0209059e4da839f0f0a202c71589d48133017c0028099001a017c04f800509460054614802d03660da41d84135802a04d2006c005001a017a04cc01518e10036006865d0132005452884ac827b18a48ca400d802a197400681359a32158c256405f826a001404f805f021630ac6788c731f621bfc6a68e01042232aa02fc05f19e231cc8608d1b19e2170463981ad027a3fec1508cab02aa075476d413d99e231cc68e813d25a232aa02fcb9b1a360114083805f176a19741e0813d99e2170402f8c731a3a147c2b38fea81170bcc04590aa826b001404f816702d230ac6398bb50cba05bc09e8cab026a06cc7f587051aee168c2ad81d902d6134a09ec02d027905be2e58c73185600b42518bb50cba10743f181350d4606cc7f587070dfe1c0c3828dfb0f2e1bdc6bb85a30ab63dbc0b785831a0a177c76782f30c6215d427c818b1a3905a66398c2b005a346c02a8e71195604f602885cb0a46128c10e8cd3037604f411f4167800a027c639816702d2197404c416998e6)) (q (ReplayFast.packedGroup 6 0x46120f8c00316a907ae0018b5083af000c57241d380062b9a0e8c00316ad004e0018012839f000c5ed41cd80062cb20e2c00317ad07060018b7c8363000c5c041a380062fba0d0c00318c1067e0018c548337000c59741978006346a0cac003186906460018bce831b000c5e9418b800634920c2c00319f5060e0018cb48303000c5e8417f80062f520bdc00319e105de0018cdc82e3000c646416f8006332a0b4c00316a5059e0018c0c82c7000c66f41578006334a0a8c003186d05360018d10827b000c63f412f8006306208dc003185503e60018d0e81db000c61140d1800633a2062c00318d502ae0018c7c8117000c64c40758006328a02dc003165500ae0018b28804f000c65b402380062ffa00acc47000700ac7bd813d000614c400a801f81c6001200ac015000601940458027003e19743fe8ca6802b007c00a8027000601d4659401f827a03e400f91190a620014015805b1b4a00ac15d8023002a419c664909f0156055c684405b8006005428e80271a1a2f1c5e580371f821bfc3828d4d1cba0c746e8802303aa170c0e88f4d018a001c02d8e0719b6427c068811b2332084c22883cb0ea100ae00f802b184a000a015c01f223200aa02fc0ed06e100ae09785c300be00ac2f2842a8057000c422802a825f000c09788450045017e001884500bd052e255813985f6456209ac0ef060a0dba01ec563007904be2d680028227193432b85f722d9034601380151a3d017e12280278a62001401391ed04a6008402f80031ef2011416692192285009e07c8015004e000c07180d1025e32ba068c027002a4464055809b000604e408982ab0dfe1c140118d77035a04d40684139804e000c097c1390556008a013c0272422000a02fc2f907da4b0a013d119025e000c7bc80e318f2049c0118027002a2bfc581805f1889009e632802718ed04be1558002825b03bc93341298b5a0012089cc771f823422076c499091d034687c87010f5a171429d84f90006011487c81ad203902167b78251139d000e042813d0005021609e80ed003e0214068812909d627d484f8a0f07ca302a042c9f5022602140968022825314c409d80d1003e044c07689f5213e04a488c911d25761eb46a98c02822704f408940ed8a6204ec4fa801f01a2197409780ed060e0c82097c12f13ea146c0898023002a2fb401c85c304fa27d4089812f002a2fb40118039012a12bc0d68faf0762407c37f413d8a6204ee19a8004825f1974093801e825b2b2c3fe411381a2007c18f80f9003e04b4001801505762fb207cca0f003d03b600a8eb681a303e4076801f025a000c32e85bf1f0244640688113183a17941e34113825200540938bfd15ba2b8402f40f981da007c0968003002a04ec07c812902262afc55d805f17bd03e600a80f90b8a04bc09dca0f185d04be507812e81f30c6c5f18c13036e03e2097c04917d903e65f18023025e3f9a076c01f025a000c07c813b0b7e04f40768c06827b26e40bd413b81f2007c096800301da1adc0da81fb09d604ec5078c0a8277158c17d85a30f8635248b183e3258503e600f812d0006197409d80f9002a049c5f640f9807203e209dc2bb17d104b64fa8002823b446460f410b85ea43ba055c2f305ea3422045c68f02a1011e2518e1f0899000e001801f8a620012001c0ab003e042c0018f81002a000c32e8bed05ae008c0f8851b02260fdc6058c2f035a04b4250911905f247ec6109175053e00dc0e5808b0c4a0ec2001c003002a2ff408e8c0b027a30bc023802303e2065c09d413d85f64b0c68a83e3004607c485b8ff3229504765fe853115c22b7408e84370046017c6174003827a00545f68bfd0b7e302c0248003185d04b660581a122e600dc88c8c20800714740ef922f000604b209ec0150b7e04f402483f6827b00545f6413b839a052483a8d491e1d04d65008d4a8007000c3e1813c82630f8c1798178825b42943d687ab0e0248bc7e0909f2232300a089c2f502ad03460da81a91825011e0798c6c803f011c16480ab008e044c096865d003e008c00a832506f609c40c88c52803f146c011801503e20c941bd8271213e31dc84987c30f9a1e9c39a82490a5e0c9472f837b01ae007c00b80670f4218f431d87dd0a0a1afc2fe920b0b66273c2b780d0822702ac023812d004607c4192865d1f6200b40d687051cba35dc37f87a7012a0054297851b022646247cc83b10ab61ad4359861b06f61da425a84b31aae072c06b801f002e133426885050c7a1afc2d9856f0d121f6406887bd169a1eda068c18d0d560342097c5bf0a361bfc3d3822a825b197416b40478156011c32e85cb0956373c20e86c70d8604b42f4826f02c63eac69591be825b12ac20e86c30d8e172c6e7920b0c16058c2fe906082431b1c361812080930bd411b4047808e19740288127004607c494c404780921974096817102160054023412d8a6204b400a8103025e031c64581c30b8a05644ba895d0afe0e92097c015024e31147698ca105e6055c84f8cae825b06cc0d48c3a80933b94024810b0322008a085c65d024d012632e810b002a01242898a0f169e0c7417d8e0904aa0712085c5130216008c17d92c301120604768410b805e1c9c32e85c503524a0c0ac8a0f025a1adc097805120ea156c92487fb02161f0c3e3847b0716353437b904b00ee) (q (ReplayFast.packedGroup 6 0x35346b38083061a365431d86030531025e2e490830b06087c2498186809b141484783ef203601340c48e9705aa3c9c03e405f805e014404b819102fe06040c6852300be02ac7f581b30dfe1c1473380af1a9a1e5c6bb81e31e3e00141b583350ffa1ac40c589c50b46449c08885a90aca185430b84df0f6e0a4c3a7831280bf017c00240bd801a03c404d803b017a01cc05d86ad001a00ec05e80f1005e06cc04e86ff1a9a1c146bb879700a202ec07b8b7316de148c78f8b8d061a1ff40ab8cf881ef00341c080f1801a00ec05e852725920ddc62e40bd86ee0612058c1550cc101962e4839300c900ee501803a80cb3eac22b84a907ce1b7201dc03b0a4e019488d8065001a00ec05e852700e640c40588093074e05842a68116816300ec00680650a4e03c42e480b1096e286c62940b180a2149c078853f0a0a148c07b878b0f2235346bb8eeb1ace0f840e5830d016231da07bc52701e2158c291803300a2153c61885df18d2184c847824f053e31dc1f087c30f8e353437b8d6700ee0c340aa82d904e601f2032c00d007602f403240f189da3cac8f840bd8c9603dc1bb8523095e02ec05e81f30732070c38f80c7140a285430c881c817b0cd432e812718be13b40fd909f18b5024e2e48527012318041c984dd1b8a3eac30580718eee1632032c07304be02ec356403b80760194031c2bb0009017e079814a8077019400680050076018c0fd8013093e017c0cf80f30271017e0ef9192807713b45078523095e04f402f803b02c5017e03881b900be0532032c00d027619740328399017a13b40498127012205ea05ec0331f5208e2032c65d00ca13b404983a5024e15bc965817a81274a9425d406580663ea40bd806383f6089a006c065001a018c619805d0a4206542938093184e02f45f5803521163d5c0d98f950dfe1c1460a8f53181235343cb8d770396355418680e1185a0e8431d40bd80ba14840ca8511017a03c460a40bd951e04dc13b409380ba06540498beb1eae192c60a409381ee0652031c093007212bc03181132115018e049800d00ca02f461482bb00c6305a05ec09b095e04d44f280bc826b0aec02e8f570ac606cc872840e81e303d43fc40938126097c049800d00ca2fb4822856314de2f8c7ca8be10b92158c29390230a0a03c45f2825d18622fa43c583ef1a9a486c26d40f19f2a2f842908abd1582423c5f483e10f8635343cb8d55061a18ec71185f90c060fd413c4093801a068c006806502a2158c7ca81671d0e004c12e825b01da1c34896405f84ba004a01dc19d03be285472b8148801b024c032803b01e204d402f80bb200233e467681b30a420174176800d1cee1bfc3828d4d0f2e35dc6aa830d02af072c293846324e218ec28285f90162137c1cb8cf281e3019401d813500be40040788c5c826b04d402f85271fd61bfc6a687a702ad04d602f81fd017603c487683e90b8e42f468585851f09024e032803b0126017e02f800480c315bc77d405f8316017c03092d1015501862d6818480bf06040bf80ef00820b340308d5f00be04d20abc52303aa17044d08f908077280c01d41138366158c1188f40817b158c7a082311fd5018e2b180008077019403180f1200200ec62f90011f2a031c05e854f0f161e446a68d77178a35541f081cb061a316c058850524e102f62ef85e50e5e315a01dc563007607542e086a114de10ac0aa804f0bca3994634409381fa149c19a865d059a024c0b681652382488a031c063000900f62f2803c812317040ab4063a2320244077804100c30cd432e82cd1abe044c957806300c2362a048c0c50bca153c3c88d770b5a17d40d0406580ca02f4422809103ba307a048c0bd108a01940ed815b012207767e086ff1a9a1e04777804f03b902460488c1a82b7177c0ad41db908a02f415d80651b4a14ac12a8c0e8123158c04840d99b4a03b205ec0a7108a02f412f8bea817b02f412f80a6817b0194053884517ca08042b1825d0b922fa493884a30a0a1b7435880b5031e06745f083ef19621e02053ca0f0009019688c81db00ca029c613803521161c146bb839305da2b6456d852b1e0230248478c2d036604dc35b8c150b46156c30081d91b8a3eaa053c0a71a861c146bb86ff095e0ada053c0bd0a5632f43c08eef048a4102032c251227615dc2958065088e010c053895f01b1094688c800483b7076c422825104bf144493842518a5632f455e8816840314ac12a8be283b714ac10081a3032a39a474f832d06520f8c0ed81d70bbe385c162845483b7158c2a781db166e09440b34255a24646f2128d08f002508062958065088e13541008043022a15dc06c80a7865a029c71141b983720cd432e80f3060e127c19183711aea140428281e5206234aa124c2ab00090846293850f0a7e180410842478092089a117c2f3045d07a612881e88247194c0914245858a01b4824423fa2320cda058c3ef016108f688c80d0846f156c6c6422b835a08aa08bc3930c02045a02fc30300bd08d688c80f8845f4464076422b9b5e0282113d09f0025055e1e98156844b3a1c0bb42239b9e4952069c37b01a5087651582a48437163c27042198b1e41fa10ac5cd1d11027e16089e9080600dc04f421385ea028a108c52509ca44a400b8ebe84172a0c52783491501000e001839a8403000c4d841f98006) (ReplayFast.packedGroup 6 0x458f4121800205c208dc001188904660008b24822f00045fe411580022fe2089c00117e904460008bf28217000464a410780022f7a082c001187d040e0008aea81ef000462140f5800232ba078c0011959022e000808a81df00045fd40ed8002329a073c001196503860008c9680eb000403a40dd800230f206dc001191d03660008ac280b7000402d40cf80022c72015c0010055009e000802680470004011401580020052062c00115d1025e0008b0e803f007c01e408f8b82068201ec0050002025c03a803d1daa031201ec001007a005404b807500860afc0cd805b05c20bd4009824f1bba393c8a3808f077e0c5c72d8427177d023e000803d002a025c03a824f0086016c17a80131c9e066c8a38d5b057e0f6404740c58002025c03a803d002a41ec7698182812f000401e8015006e0bcc06281ad01461c146bb8097000200f400a82f3006e03140d680a30dfe3524000909f010605c41f19182808300042ef85e50fe6060a01ec001008201d401e801301de000412e87ed030500f6000804100ea031409681bd030600f40b84041800203bc02082bf1b0a33dc1828183031e207c4b940c5800216b404540c39e8e28ac5e184bc817f3e0488c8a0f018a04f42768d7280170004011800b032a01547c081a322320362043c16b048208ec24d81c680170004011800b010e00147c080e7034604bc2e08246810f0004005802302ce043c043811b017e068c06d812f24c63dfa05fc00100460bb412540878002043c01180dd01ce068c09780351c0d002e000800b034600d40438013001a1704097810b0dfe06cc0e9802303ae030c0b381e706a5021e00581a3006a06cc05f816701861bfc04380a2818700040118d491dc2349c77940bf8002008c1f78f3300423ca2005c00b0a2600041fe80a9004502f600085630305018603085828077041c01d810480db0eac1db806d08b501be03786050661011e0dd80468007012c00140bb849e127c8a3824105663eaa052c0a509bd011e1f7821b1a76011a057ca3914b2082452b409d8bbe027484240a58c2a185c7dc409da206184a04bd093002502162b1805080bf193c32c83f90a0501760aa908280a306cc75240458c2a185c2d1855d0ab100360db8b86801707fc00940038be639f2000c00d0002201402e809b008a000402f81c70006027404b400380ba017c00982f5013601140e38003000207f40f881eb0a46042c35b87070e061c14912877d0dee35dc2d1855b010a05bc1c58425013a059c00580511a2607840ec8d93019d02760618004810b004c022852300ba0bd404d80030002003405d808502ce002c68985af061a446471181051d6625fa04bcd471e02021e1178004810b0a0c002405f80ba0114000800d0492021402f82f301da351c0b7405f80ba39dc3828d7700bd020e17c92c280bf01740228001001a0924041805f0366172c002836b09461ac436d85a30d8e156c0ec91ed04a63eaa042c04500ba000400682490106017c0a980848107074c6a381d080bf026c05f8f0102d10176002800d1ef2049c00080451dca067c7ca813c808b01140024059866a197402c4045801a00042e584ab1b9e0cd432e80450a560e4c36e909f240e351409040458002172c2558dcf001a0cd432e804480b33b3c9054045a13e12ac2e5836b083a177436189cf05861af2000c00d0e8e0002005c523014a02bc0b34001810606cc041800b0a4600040978051006a07040d8809b0176040c04e8f530dfe1c146bb80450392004c41386b700922d7c2d185af0c2a185c2b2855d12fe1edc361880900be3f844bd40458016020c000812f1a8e0114063400b810606b47f5800b057a1bfa000c083000201641cc80c710020bb4179823d02f50166000808303663fac37f87051aee016442284ba80b31e5c6a68523001a01745e28d55061a011400986b704fe39cc2d485011ea1011684f80048003020c0d2800100174b440054001801a0114000855b099a14046908114801700042e081d50a46073c0e280351fd63d5c2b2855d138a1bfc00580590d661e9c5af85b50c2a141a041c00d0106021c04b8377017a437c06340bd8a2614ac65e8b7f1da2367c3f9409786ee12ec04b8f95018d025e0068073017610dc11f8013036a1adc00680d1083e0bc41c5809720ea156c6ca85a3027e1f0a04bca6d135e49cc513408786ee0682041c00d010614ac65e8845034604bc0eb851320ea1fcc0d4855b10323b443e18d491b3e07e2041c00d0176020c0d1812f02a2104c00984371f2a059a041c083000a31e40064083827a01740d081192179017e4be87c512ed01362488222807740040024025835a066200cc5c70db9003605e800d0076017c02680191c1a149c006802f007603d4148809d0dfe1e5c6a6903100a2148c6a38f1f168e0c34049863d0c76020c66d4019809a003401d80bd00be149c2e4853f2062141470685231fd606cc37f80af1a9a072c78f830d0c7a397c777863b0d8e180c00c818701c208b4114826a803300640128383010d020e363827a809b003401d80bd00be149c2e490311c1a03d457d809318f63e54628804d037608b4114841d0fc616343518d94809b00ec05e800d00be38342e485270a7e03d4039903115f6024c63d8f9518a2148c282805103ca013463a8d3f036a025c2ad85a30f86)))) (q (q (ReplayFast.packedGroup 6 0x1140ca80ef213e3a1c4ff83ef184e2fac0598a410396079c00b85c1010202c41154045832a03bc02280e9002e30b406f80c117d50116616819501de01142888beb0182005c0268258809f0474613404d832a03bc2948ebc808b02a40774017825e4214088812f0a52005c0108ea7088204bc08880df17c6005c0108ea7039603ac60882ed009a005c0888253018604bc08880df17c603ac60882ed002e093c60780371ada1bfc3d380211d4e072c3c08789182e1afc28f85b70b7616f42b7804519721764309867d0b05005e097811101be2f8c19782df002e3a9c02783ef200a304c9428c150d6e0212027c1cb025e044406f8be301d63044176804d9002031a00bc11100d6305c28f80c9009e005c19782df025e037c5f180eb18220bb42948acb159201341f7805f182606dc05086ff0f2e18ec2e385f909be15bc03e85831d520a6a026c0c702220cbc16f83e3025e037c5f180eb18220bb40bc404b865e3ccc06a802100ce40e480281f4808f158c83d861f00a101163a3812e807743e46bc81748057149c515802b25920052015ca2b0056046401d8127008a400477680d8808b28ac01d81272182025a01dc09b1456197419a869d1eba16f42e48101046e405a015c65d066a00ac2a68160805721140464029803601bc0368cbd0b7a0cd410a9085092e1b6c3f186a3074a3bbc82086c70aea4124162848b00ca013403c90828037149c00d852f0b82022a00dc52f0b7a027400a80290036018c096401b8a02027400a81b300ea04a400581fd0056006c002402b8a0201d400a81b3027e00ac002802d05e6028c3828d770e061c6c383877d0e8637ec19a82f900261adc1c5809f0122108c212815d008a113c165401b857604b4094800b005a0bcc05187051aee00ec00986b70b46156c266801b0b5500ee179805b0272011c090817907c6020a014c09d002a06cc28b80290096029488c803a80970bdc0024029812a04a4005804b025a02f425782bb00223ba402880291e81029612782dd1b3211ac1f18129001600b402d8139014a004c8478121015a02ec0bc82ed0021029623583e3049e084c17a86b70e0e1df42118421070a11dc6ee815f052a3eac120817d01590276280809d014a40f403a40a58a02027405b801304ba04b47728004813b03cc00240918b4627a431840498ab61c5a021c9f9153a081c522403389da00ca01fc5c70db500d644980268067015c1214015802a171c0198107002a211429391c1006a3f2c36386da806b00d41638043018a040c8a18f83007d00ce00a8073006600d40248546806700542938035018a040c0198817023500ce00a9001020e173401a909d01ee13b401940798cbe1942024d119020100d600a80350e8e03da01ac049006a192c00a4035806a046c024810501ba00548008d6b020d012606e85e506aa052201ac015009200d403c8525018a040c2e3806f00da421408084a70db61b747b3836106b634ac23782da80f300540248525018a040c2e680908093084400a4035802a14943008e1c806700542a39023003e027407d8107006600d42b183a5098a046c3c5879500ae1bf403c81550091027600a8547204605246ef801e806b00cc2b780350236147c02b8563057100d6019809d002a151c81180c502060e4c2bb84970dba1ac401a8597098a1e2c1c980150a8e408c062810300923bbc1968faa813b00542a390230ac61314554878b0afa012600a853d0f2e143c07b80c5020616342c585510ade012435f86c30d8e027408d884524ea15dc3008107020a07a47c580dc813b1e9c3cb80150a3e16cc7f485c1020e40040a440498a02386c31b811b0bf2136201ac51101f6041c00f85630066168c3e3878f098e13142ef84ed0c16180408d402f8e061c143c78d77229e153c04e85f501b5007e287851101ee06cc287801f021603ec077851101ee03fc0768ee90e0a35dc01790830ab6168c35886b70fc6128c078401f8b8200bc287851101ee14f401a86b10d6e03c402480fd01da420c2ad801e809307f490f8100806b00bc287851101ee14f401a80ef1f621c146bb8e8f0b4900d607e80ed05da02843828d770cc21692017c50f0a2203dc29e81b3005e042c2e08049006a2712024c50f0a2203dc29e802f0216170402480f10366055435886dd08ee128410b80ed0e620bb46c7402f84660da40d980fb01de03fc0768ee90e0a35dc37f8233012a168c2ad855d0aca1e5c0b580cf029604d409386db0b061b1c2b78fab08ae0a2c07391270a3e015c052401f8d6e03c435882ed0dba128c040810a801f156c40a918880133ec43828d772311001e0c2801f032a00bc0ac813b002604cc0cb814d015603e4154838b000e098c004800f00ee3a44921400782b21d043a1871d0df6490c00382648157043c0558ec30259053617581968277061408780ab044a007c0ca80998b820262099c12d021e3e04055410f821e04ec0cb410f821e0bcc11a410f803e0654096810f02b2061477181cb03ce20040bb410f830204b408782d70309043e00f8195005a38cc38186f7026601dc38d86ff034a0a7c04a911901f2283c0c584b11192003c0878177213e004c3ff82ee8267015c507818a80030004099414b80022c8a0a4c001187504fe00081cc827300040cd413780022fda09ac001164104b60008182824f) (ReplayFast.packedGroup 6 0x17e4149805b00120cec5398e0f15123b5c40387df222a132454f85cf04ea43f2022c53d0016009c3a380450096016c004834714c618b4305812300ba01c2025c04500162a1414b853d0036009c36e8011068e298c7078a7f0096287c02ac4490391012e20881f7024a095c03289f2809311b42248e231a5d011600583410021005e1058045002e2a8a022c33f0682295a011c37b004500b61fa8044805301cc016400b8052002a001c5090005011601d8058806b0ecc01a402f809218ea00fc03b05b500762c6861307be182c2c181471a79004600980098082004402580091dda224c00e801b0089002602580110ac60104017800904be007a025c041004e0116842804180aa0046008803d8e8e0012008c045210a011400d8041004e00f4014800b1f621c146bb8e5d035a46240ba855b0b8e004200ac0272109001e00380148007012c001404d809a000a002c0070009019e4ff800280cb001c24540639d4e000a030cdc10005017e42f800280bb001c0a240558006001c02a405b9626000a02cc0071c4d01460658002809f019c00140498a5e000a022c007032d01060038c6e807b001c676403b865e000a01cc007061500be0038cee805b001c168402981ca000a013c0e9000500860668002803f001c638401d800e316200dc0df0005003e2948002801b31a40408ce6800f000c71680030036001c00680c7003a446406882f30495003688c8003003a007c003801b0592058c28f80e30016015c0b78fc10dfe1e5c192852f066a19740168d7d240e17e45d184df004215bc69c800d01a6050c0078588803f000c071800b0036064c0168f708037000c00f801b01d6383200fc01b003b000c0758529000e0c6c6b180d50042019c8ce82de803700740148003064a14bc0d08007033e0cd432e80e30016481c5d1802104a6035c03f800d03ea45bc0a180490b11004e1648002801b0eac7b4400780060cd432e801f0a5e0c9401a80070fba34aa003c003003600a4003801f066a19743fe84bb0a3e038c0058057003a0684016852f064a00d472f909f1afa004c30181b70426003425386ff0b7a1e5c36e8d9500c1001e001833500361974014801f003a1ff4013808f027a147c003821d213e0324009917919b2424a003c003003a006c014852f064a397c0178003064a14bc06b80210036007c19a865d0ffa04f428f803501c6002c3e187c70f4e1e3c9038d7d017e0c6435f85fd000e16cc02c89cf0ade086201ac00307560edc0f6885e804f000c00d80e3004e002a017d093044d00a67168002804f06b42e0802d170e089a011c0031786217a00fc439000500767c0800280374834001401983de000a00ac10d0005004602e855e8007004400c8003003e49c2008c019000600440059001004603f400d4011804600540088003003a17242b18eed00a21ac435b905701e9007600a8eed2182038200cd0850005004600880030a4e32f400c87fc8023000c2938cbd002200640118845003a1ab2011c25f000500760498002803700540d98fe7005e000a00cc02b000500463a38003800a004400a8003213e44640418121026201d2008c003002206fc2f0800480230044096808b0046029c01a40118116000c01e8023086e02640904003800a44640098005003a000c0c786b700ea004400a801b0076022a008c005002204b400c8ee50115006601180310026004409690930f961f1c3a1871b008241d42ad81a680230014008808b097e000c0c780130d6e12ac15d801501e600a446180748023004c00280230006063c35b805b02721ff401384ed0b824a1c00c4003800a00e404585c1000604b4011805b0272004c01c808b0ffa009c27686b71ffd000e0098039011606bc35b8003003a004401d80148023000c28980888007004c01c808b035e00f4008810905d612044b3883912de0c2c1278c491b92376c00140398026094403a80050036178400a401b804600c435b805b0272003453a81b70b7a006c37f87050f2e35dc2d1855b1afa481c2fc86c70072009c28f80571e1100e630391e4805304b405e80b4803b0bc400cd11900e9005e19e8a5a8017013c00e8015003204dc17680391cee1c146bb800b008a43042b1907b002e168c30f802880171d1c0054029803a013c00a8095003204dc1768e770dfe449c08b80d9001600a491d401d803a017c02290c1002e3a2c005405f8016143c29487db0015013639184331e5100e602781b3002900de1d590f11971007602781a3003a1d1c022401d809e00dc2ef85e517ca013c00a80690346006430982c50fba030c00e4037809e00540d180370a8e03a41aa8016806f013c2e381a280330064906800a8033006402f80170b82013401184a1006e42140278015007206b4011853d2102271201bd27100450066027801500be005c0d6804d0046427408982f3006e028c3828d7702ea1ac4250801880bf192c011404d809e00540118115009a044c01b81b7170e17043258016809b013c00a81150046427401c804d002e06ac05c8212809f013c12f8022809f013c06f800a809f26440054023807a008a026c2bb008900e601c802d00890076294832f13fe0072022c19501de4a7c0228c09032a03bc56d8ad917d60134027801701d2134c40081cb0b92021a027cbeb009a01149298c08809b0bb4179804e808b)) (q (ReplayFast.packedGroup 5 0x3d9c110861080030004003c0150009000e35e8d950585000600280330002005c00d851100050006019802d08ee00043a38b73000e0e942ba85c70056008c92a40078e8e171c015803f0dba1b1c01d8067009a00bc7b382530c1200a401b801c8003004423b82ed008e413437f8095224e00043828d770e0e37ec04d800f0b8e421401f9271000e1b7435886310bbe179426086130c16168c31a8025006a00ac00986c713d60032008c011008200ce0059084805b00142e38477004f00ac36e803f0d8e1b0c35e8d950cee007200fc44b089210d400f40238bfe016a00bc747002e317200cc579009e053c031400380060062010c015002f004c62f803b0a3e13b408f802e800f14f4282800b0036009c0038011002e0084021802d004600cc52b8a45068a29cc02a82d314522a540c4817280670d241a38a4d147201541698a0b031205cc52a402d94b20d2454e4023804e010c00580330022008c00380170042006c01c82ad06920aa45398aa7005a1664514402d805a291201cc03914b9010e003800b0022005c010853d0a0a006c0138aad1546296c52483c9068629dc0218ab10092121c3c2880b1fba2aba024c2d31b61010e53b8a4900aa0b4c518818902e62a62019c0070a7a00cc5568aa30412083c1068a4913fa28c401080171506114455786dd08da3f4454c8261151900ce013801b001614f400380330022002a019c017004202bc156834905520d1454e8a4514e6080c5148055154e00b616981c9152a0ff42218459151219cc1c7875d0ee2297c88440078e8e009c00d800b053e010c008800718ba00cc774400780160a7c003853d00860044024802d05da3cc2024c5df049a182a022c29500a20112021c0070a7a1b6c14a80510042002c0138043008b01941ef89d7028218d4136860a8087011402189ed041227ea022c1550086083c1028a468073002c01387470c4a00b471986e500671c0c37b8013051233e2016c00b0036009c3a38c5d0066004c62f4023868e18a455340078a7a1414005801b004e1d1c0038aad15462a0c36e802306720042011ca770046095c016820d041228c40248a48805b29dc7078a8d07860dd45418451053e0ac45578683005a38cc38186f700f6014c6df402d98ba07ec0fb4023807210cc2248e9700c228c2003c53d0dba01143a3800b154a2a040258aa10c122a7c003862714e5001e02287470036002c5528a8100962a8414b8e0f1512001c01183fd089207dc5148257024a01944fc40239c9a0162003c0450e8e006c0058aa51c1e2a24540804b15420a5c00786550cf22a6c02e8039000e0b14016802280bb11240958a288097) (q (ReplayFast.packedGroup 3 0x8600380130012008400e82ed003641cc30985df20f5008601280210b8205640d480270be900060ac8000803b000c00cc58b003a154400c40278f9a1cd400a4005804e0012010c0210009002e0058004804b097c0024023807a0fa200ed0830009006e84280048003000439b4017807a317200ac001042d004601e8c66801f00f463d400d807a31d2001c5c70009000600280130b8e00343a3807908ee00fc36e802b087a15442c58dcf210a00cc007800103fa1b1c0019073197201140a1805e80071d1c23b803f0b8e1b74351800300ce3d9a006c00108ee00fc84285c70dba1a8c001874703fa420c2c1814720e6) (ReplayFast.packedGroup 2 0x36002c001801d000e009400b800500ce00040064005800e000c00e8025002e1704009800f00ae002400882a90062008c0ac80770df20052001c01300060064003801b0006004c00481b3004e41cc4eb861107ba1b74002824d003d0076009801d0042009e027814300c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33417 : (runProg 6 (evenMask 217) (s33417,get4 s33417 0) p33417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 49] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h47 h54 h74 h85 h100 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u118 := (R u54 Z2753 54)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3840,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z780,Z5066,Z780,Z780⟩,⟨Z1502,Z6764,Z1502,Z1502⟩,(R u119 (R u116 Z2626 116) 119)⟩,⟨⟨Z175,(R Z4152 u100 100),Z175,Z175⟩,⟨Z931,(R Z5532 u100 100),Z931,Z931⟩,⟨Z1620,Z7053,Z1620,Z1620⟩,(R u121 Z2982 121)⟩,⟨⟨Z400,(R Z4460 u124 124),Z400,Z400⟩,⟨(R u85 Z1129 85),Z6066,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1889 101),Z7502,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z3373⟩,⟨⟨Z654,(R Z4769 u8 8),Z654,Z654⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6319,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2262 108),Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z809,(R Z5111 u120 120),Z809,Z809⟩,⟨Z1524,Z6797,Z1524,Z1524⟩,(R u54 Z2760 54)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4232,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z990,(R Z5712 u100 100),Z990,Z990⟩,⟨(R u128 Z1647 128),Z7086,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u10 Z463 10),Z4548,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1182,Z6131,Z1182,Z1182⟩,⟨(R u37 Z1971 37),Z7689,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3437⟩,⟨⟨(R u46 Z680 46),(R (R Z4822 u8 8) u120 120),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1371 27),Z6452,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3660⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4020 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z828,Z5221,Z828,Z828⟩,⟨Z1542,Z6890,Z1542,Z1542⟩,(R u54 Z2875 54)⟩,⟨⟨(R Z322 u8 8),Z4312,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u116 Z1028 116),Z5956,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1726,Z7298,Z1726,Z1726⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨(R u91 Z541 91),Z4616,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1210,Z6250,Z1210,Z1210⟩,(R Z2059 u100 100),Z3493⟩,⟨⟨(R Z718 u74 74),(R (R Z4866 u8 8) u100 100),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1394,Z6502,Z1394,Z1394⟩,(R u47 (R u46 Z2439 46) 47),Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z901,(R Z5399 u120 120),Z901,Z901⟩,⟨(R u27 Z1572 27),Z6938,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2943 121)⟩,⟨⟨Z384,Z4372,Z384,Z384⟩,⟨Z1095,Z5995,Z1095,Z1095⟩,⟨(R Z1812 u100 100),Z7399,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z3319⟩,⟨⟨Z596,(R Z4744 u8 8),Z596,Z596⟩,⟨Z1239,Z6303,Z1239,Z1239⟩,(R u46 Z2134 46),Z3568⟩,⟨⟨(R u47 Z742 47),(R (R (R Z4898 u8 8) u120 120) u124 124),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R Z1446 u124 124),Z6715,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u54 Z2547 54),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z787,Z5077,Z787,Z787⟩,⟨Z1506,Z6769,Z1506,Z1506⟩,(R u116 Z2677 116)⟩,⟨⟨Z188,Z4168,Z188,Z188⟩,⟨Z935,(R Z5598 u100 100),Z935,Z935⟩,⟨(R Z1630 u64 64),Z7058,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z404,Z4480,Z404,Z404⟩,⟨Z1138,Z6070,Z1138,Z1138⟩,⟨(R u101 Z1895 101),Z7513,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z3380⟩,⟨⟨(R Z668 u69 69),(R (R Z4780 u8 8) u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u10 Z1321 10),Z6355,(R u10 Z1321 10),(R u10 Z1321 10)⟩,(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3980 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z814,(R Z5138 u100 100),Z814,Z814⟩,⟨Z1528,Z6820,Z1528,Z1528⟩,(R u54 Z2768 54)⟩,⟨⟨Z288,Z4256,Z288,Z288⟩,⟨Z1001,(R Z5754 u100 100),Z1001,Z1001⟩,⟨(R u128 Z1651 128),Z7109,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z475 10),(R Z4564 u100 100),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z6137,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,(R u101 Z1988 101),Z3446⟩,⟨⟨(R u46 (R u10 Z684 10) 46),(R Z4831 u8 8),(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,⟨(R u91 Z1379 91),Z6458,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u47 Z2389 47),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4032 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z840 1),(R (R Z5273 u100 100) u120 120),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1546,Z6917,Z1546,Z1546⟩,(R u57 Z2924 57)⟩,⟨⟨Z331,Z4327,Z331,Z331⟩,⟨Z1032,Z5970,Z1032,Z1032⟩,⟨(R Z1737 u38 38),Z7311,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u119 Z3252 119)⟩,⟨⟨(R u91 Z550 91),(R Z4660 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1219,Z6255,Z1219,Z1219⟩,(R (R Z2063 u100 100) u120 120),Z3512⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4876 u8 8),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u27 Z1399 27),Z6534,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u108 Z2479 108),Z3746⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z908,(R Z5433 u100 100),Z908,Z908⟩,⟨(R u91 Z1586 91),Z6950,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2947 57)⟩,⟨⟨Z388,Z4392,Z388,Z388⟩,⟨Z1109,Z6030,Z1109,Z1109⟩,⟨Z1817,Z7403,Z1817,Z1817⟩,Z3327⟩,⟨⟨(R u108 Z609 108),(R Z4754 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1249 u120 120),Z6307,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u108 Z2145 108),Z3575⟩,⟨⟨Z755,Z4914,Z755,Z755⟩,⟨Z1470,Z6720,Z1470,Z1470⟩,(R u116 Z2570 116),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z798 u8 8),Z5089,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1512,Z6781,Z1512,Z1512⟩,(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124)⟩,⟨⟨(R Z192 u100 100),Z4188,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u27 Z951 27),Z5619,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u128 Z1636 128),Z7070,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4512,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1156,Z6112,Z1156,Z1156⟩,⟨(R u101 Z1935 101),Z7531,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z3386⟩,⟨⟨(R u10 Z672 10),(R Z4788 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1344,Z6364,Z1344,Z1344⟩,(R u101 Z2322 101),Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3992 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z819,(R (R Z5153 u100 100) u120 120),Z819,Z819⟩,⟨Z1534,Z6831,Z1534,Z1534⟩,(R u54 (R Z2778 u38 38) 54)⟩,⟨⟨(R Z294 u69 69),Z4271,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1014 u52 52),(R (R Z5784 u100 100) u120 120),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7120,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z3158⟩,⟨⟨(R u10 Z482 10),(R (R Z4576 u100 100) u120 120),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u119 Z1193 119),Z6233,(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2011,Z3470⟩,⟨⟨(R u10 Z688 10),(R Z4842 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1384 91),Z6462,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u47 Z2401 47),Z3692⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4040 u8 8) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u65 Z866 65),Z5341,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),Z6922,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z348 u69 69),Z4340,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1036,Z5982,Z1036,Z1036⟩,⟨(R Z1762 u100 100),Z7334,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u91 Z558 91),Z4688,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1227 u8 8),Z6261,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u121 Z2093 121),Z3539⟩,⟨⟨Z729,(R Z4884 u8 8),Z729,Z729⟩,⟨(R u27 Z1403 27),Z6538,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u57 Z2490 57),Z3752⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,⟨Z920,Z5452,Z920,Z920⟩,⟨(R u91 Z1596 91),Z6973,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2951 57)⟩,⟨⟨Z392,Z4416,Z392,Z392⟩,⟨(R u54 Z1113 54),Z6044,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1831,Z7426,Z1831,Z1831⟩,Z3341⟩,⟨⟨Z618,(R (R Z4758 u8 8) u100 100),Z618,Z618⟩,⟨(R Z1253 u120 120),Z6311,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u47 Z2181 47),Z3589⟩,⟨⟨Z771,Z4946,Z771,Z771⟩,⟨(R u85 Z1482 85),Z6732,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u116 Z2582 116),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,(R Z5098 u120 120),Z804,Z804⟩,⟨Z1518,Z6785,Z1518,Z1518⟩,(R u54 Z2754 54)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4212,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z979 91),(R (R Z5668 u100 100) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1643,Z7074,Z1643,Z1643⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z447 65),Z4528,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1176 85),Z6126,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1959 37),Z7643,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3413⟩,⟨⟨(R u10 Z676 10),(R Z4806 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1356 u74 74),Z6372,(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u46 Z2345 46),Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4007 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z823,(R Z5198 u100 100),Z823,Z823⟩,⟨Z1538,Z6885,Z1538,Z1538⟩,(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩,⟨⟨(R Z298 u69 69),Z4288,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1021,Z5907,Z1021,Z1021⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7293,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u128 Z3188 128)⟩,⟨⟨Z512,Z4596,Z512,Z512⟩,⟨Z1203,Z6237,Z1203,Z1203⟩,(R (R Z2034 u8 8) u38 38),Z3483⟩,⟨⟨Z699,(R (R Z4855 u8 8) u120 120),Z699,Z699⟩,⟨(R u91 Z1389 91),Z6496,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u47 Z2407 47),Z3706⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4056,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z885,(R Z5375 u100 100),Z885,Z885⟩,⟨(R u27 Z1565 27),Z6934,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2939 121)⟩,⟨⟨Z380,(R Z4356 u120 120),Z380,Z380⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5990,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1786,Z7345,Z1786,Z1786⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u10 Z576 10),(R Z4724 u124 124),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1232,Z6294,Z1232,Z1232⟩,Z2112,Z3547⟩,⟨⟨Z735,(R Z4888 u8 8),Z735,Z735⟩,⟨(R u91 Z1423 91),Z6570,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2516 121),Z3763⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4136,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z925,(R Z5490 u120 120),Z925,Z925⟩,⟨Z1608,Z6984,Z1608,Z1608⟩,(R u121 Z2978 121)⟩,⟨⟨Z396,Z4436,Z396,Z396⟩,⟨(R u85 Z1123 85),Z6056,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1880 37),Z7444,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3355⟩,⟨⟨(R Z643 u45 45),(R (R Z4764 u8 8) u120 120),(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6315,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2222 u111 111),Z3599⟩,⟨⟨(R Z775 u111 111),(R Z5002 u100 100),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u85 Z1493 85),Z6737,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2594,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z781,Z5067,Z781,Z781⟩,⟨Z1503,Z6765,Z1503,Z1503⟩,(R u119 (R u116 Z2627 116) 119)⟩,⟨⟨Z178,Z4156,Z178,Z178⟩,⟨Z932,(R (R Z5547 u100 100) u120 120),Z932,Z932⟩,⟨Z1623,Z7054,Z1623,Z1623⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z401,Z4464,Z401,Z401⟩,⟨Z1132,Z6067,Z1132,Z1132⟩,⟨(R u101 Z1890 101),Z7503,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z3375⟩,⟨⟨Z660,(R Z4771 u8 8),Z660,Z660⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6320,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R (R u108 (R Z2270 u100 100) 108) u124 124),Z3614⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z810,(R Z5117 u100 100),Z810,Z810⟩,⟨Z1525,Z6798,Z1525,Z1525⟩,(R u54 Z2762 54)⟩,⟨⟨(R Z272 u38 38),(R Z4240 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z992,(R (R Z5713 u100 100) u120 120),Z992,Z992⟩,⟨(R u128 Z1648 128),Z7087,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z465 10),Z4552,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u119 Z1183 119),Z6132,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z7697,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,Z3441⟩,⟨⟨(R u46 Z681 46),(R Z4827 u8 8),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1372 27),Z6454,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4024 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z829,(R Z5237 u100 100),Z829,Z829⟩,⟨Z1543,Z6891,Z1543,Z1543⟩,(R (R (R Z2884 u52 52) u55 55) u64 64)⟩,⟨⟨(R Z323 u8 8),Z4319,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1029,Z5958,Z1029,Z1029⟩,⟨(R Z1733 u38 38),Z7299,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u128 (R u119 Z3239 119) 128)⟩,⟨⟨(R u91 Z544 91),Z4620,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1212,Z6252,Z1212,Z1212⟩,(R (R Z2060 u100 100) u120 120),Z3495⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4869 u8 8),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u27 Z1395 27),Z6503,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u47 Z2444 47),Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4084 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z904,(R Z5421 u100 100),Z904,Z904⟩,⟨(R u91 Z1580 91),Z6947,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2944 121)⟩,⟨⟨Z385,Z4380,Z385,Z385⟩,⟨Z1106,Z5996,Z1106,Z1106⟩,⟨(R Z1813 u100 100),Z7400,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3321⟩,⟨⟨(R u108 Z598 108),(R Z4751 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1241,Z6304,Z1241,Z1241⟩,(R u46 (R u10 Z2135 10) 46),Z3570⟩,⟨⟨(R u47 Z744 47),(R (R Z4899 u8 8) u120 120),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1447,Z6716,Z1447,Z1447⟩,(R u54 Z2558 54),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z789,(R Z5078 u100 100),Z789,Z789⟩,⟨Z1507,Z6770,Z1507,Z1507⟩,(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124)⟩,⟨⟨(R Z189 u100 100),(R Z4176 u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z936,Z5602,Z936,Z936⟩,⟨(R Z1631 u64 64),Z7059,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z405,Z4492,Z405,Z405⟩,⟨(R Z1147 u118 118),Z6071,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1898 101),Z7514,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3382⟩,⟨⟨(R Z669 u69 69),(R Z4783 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u10 Z1324 10),Z6356,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3632⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3984 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z815,Z5142,Z815,Z815⟩,⟨Z1529,Z6821,Z1529,Z1529⟩,(R u54 Z2771 54)⟩,⟨⟨Z289,Z4260,Z289,Z289⟩,⟨Z1003,(R (R Z5757 u100 100) u120 120),Z1003,Z1003⟩,⟨(R u128 Z1652 128),Z7110,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z478 10),(R Z4568 u100 100),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1188 85),Z6138,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u119 (R u101 Z1996 101) 119),Z3447⟩,⟨⟨Z685,(R Z4832 u8 8),Z685,Z685⟩,⟨(R u91 Z1381 91),Z6459,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u47 Z2390 47),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4033 u8 8) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z852 u21 21),Z5316,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1548,Z6918,Z1548,Z1548⟩,(R u57 Z2929 57)⟩,⟨⟨Z332,Z4328,Z332,Z332⟩,⟨(R u116 Z1033 116),Z5972,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1759 u100 100),Z7312,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u91 Z554 91),Z4668,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1222 u8 8),Z6256,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2064,Z3515⟩,⟨⟨Z724,(R (R Z4879 u8 8) u120 120),Z724,Z724⟩,⟨(R u27 Z1400 27),Z6535,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u128 (R u108 Z2480 108) 128),Z3747⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4108 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z909,Z5436,Z909,Z909⟩,⟨(R u91 Z1590 91),Z6951,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2948 57)⟩,⟨⟨Z389,Z4400,Z389,Z389⟩,⟨(R u54 Z1110 54),Z6032,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1819,Z7423,Z1819,Z1819⟩,Z3331⟩,⟨⟨(R u108 Z610 108),(R Z4755 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1250 u120 120),Z6308,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u108 Z2157 108),Z3577⟩,⟨⟨Z758,Z4922,Z758,Z758⟩,⟨(R Z1472 u21 21),Z6721,(R Z1472 u21 21),(R Z1472 u21 21)⟩,(R u116 Z2571 116),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z799 u8 8),Z5091,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1513,Z6782,Z1513,Z1513⟩,(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124)⟩,⟨⟨(R Z193 u100 100),Z4195,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u27 Z954 27),(R Z5634 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,Z7071,Z1640,Z1640⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u1 Z417 1),(R Z4516 u100 100),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1170 u21 21) u55 55),Z6114,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u101 Z1938 101),Z7633,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z3388⟩,⟨⟨Z673,(R Z4800 u8 8),Z673,Z673⟩,⟨Z1348,Z6366,Z1348,Z1348⟩,(R (R Z2325 u110 110) u111 111),Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3996 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z820,(R Z5174 u120 120),Z820,Z820⟩,⟨Z1535,Z6839,Z1535,Z1535⟩,(R u54 (R Z2779 u38 38) 54)⟩,⟨⟨(R Z295 u69 69),Z4272,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1016,(R Z5803 u120 120),Z1016,Z1016⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7128,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u54 (R u46 Z3166 46) 54)⟩,⟨⟨(R u10 Z483 10),(R (R Z4580 u100 100) u124 124),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u119 Z1194 119),Z6234,(R u119 Z1194 119),(R u119 Z1194 119)⟩,Z2017,Z3472⟩,⟨⟨(R u46 (R u10 Z689 10) 46),(R (R Z4845 u8 8) u120 120),(R u46 (R u10 Z689 10) 46),(R u46 (R u10 Z689 10) 46)⟩,⟨(R u91 Z1385 91),Z6463,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u47 (R Z2403 u45 45) 47),Z3694⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4044 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5352,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1559 27),Z6923,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z349 u69 69),Z4344,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1070 85),Z5984,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1763,Z7335,Z1763,Z1763⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z560,Z4692,Z560,Z560⟩,⟨Z1228,Z6262,Z1228,Z1228⟩,(R u121 Z2096 121),Z3543⟩,⟨⟨(R u47 Z731 47),(R (R Z4885 u8 8) u120 120),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u27 Z1404 27),Z6539,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u57 Z2499 57),Z3754⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,⟨Z921,(R Z5454 u100 100),Z921,Z921⟩,⟨(R u91 Z1597 91),Z6974,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2953 57)⟩,⟨⟨Z393,Z4424,Z393,Z393⟩,⟨(R u54 Z1114 54),Z6046,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7434,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3351⟩,⟨⟨Z621,(R Z4759 u8 8),Z621,Z621⟩,⟨Z1254,Z6312,Z1254,Z1254⟩,(R Z2194 u44 44),Z3591⟩,⟨⟨(R Z772 u111 111),(R Z4969 u100 100),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1483,Z6733,Z1483,Z1483⟩,(R u116 Z2583 116),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z805,Z5100,Z805,Z805⟩,⟨Z1519,Z6794,Z1519,Z1519⟩,(R u54 Z2755 54)⟩,⟨⟨Z247,(R Z4216 u100 100),Z247,Z247⟩,⟨(R u91 Z980 91),(R Z5708 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1644,Z7083,Z1644,Z1644⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),Z4532,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1177 85),Z6128,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7644,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,Z3415⟩,⟨⟨(R u10 Z677 10),(R Z4807 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1357 u74 74),Z6449,(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u46 Z2348 46),Z3645⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4008 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z825,Z5209,Z825,Z825⟩,⟨Z1539,Z6886,Z1539,Z1539⟩,(R (R u119 (R Z2855 u117 117) 119) u120 120)⟩,⟨⟨Z300,(R Z4300 u120 120),Z300,Z300⟩,⟨(R u116 Z1022 116),Z5953,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7295,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u27 Z518 27),Z4600,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1205,Z6239,Z1205,Z1205⟩,(R (R Z2035 u8 8) u38 38),Z3488⟩,⟨⟨Z700,(R (R Z4861 u8 8) u100 100),Z700,Z700⟩,⟨(R u91 Z1390 91),Z6498,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u47 (R Z2408 u45 45) 47),Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z894,(R (R Z5378 u100 100) u120 120),Z894,Z894⟩,⟨(R u27 Z1566 27),Z6935,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2940 121)⟩,⟨⟨Z381,(R Z4360 u124 124),Z381,Z381⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5992,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1787,Z7353,Z1787,Z1787⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R u10 Z577 10),(R Z4728 u124 124),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1233,Z6296,Z1233,Z1233⟩,Z2117,Z3550⟩,⟨⟨(R u47 Z737 47),(R (R Z4890 u8 8) u120 120),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u91 Z1425 91),Z6571,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2523 121),Z3774⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4140,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z927,(R (R Z5503 u120 120) u124 124),Z927,Z927⟩,⟨Z1609,Z6992,Z1609,Z1609⟩,(R u121 Z2979 121)⟩,⟨⟨Z397,Z4444,Z397,Z397⟩,⟨(R u85 Z1124 85),Z6062,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1881 37),Z7445,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z3357⟩,⟨⟨(R Z644 u45 45),(R (R Z4765 u8 8) u124 124),(R Z644 u45 45),(R Z644 u45 45)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6316,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u108 Z2250 108),Z3602⟩,⟨⟨(R Z776 u111 111),(R Z5014 u100 100),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1496,Z6738,Z1496,Z1496⟩,(R (R Z2616 u52 52) u55 55),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z783,(R Z5069 u120 120),Z783,Z783⟩,⟨Z1504,Z6767,Z1504,Z1504⟩,(R u116 Z2630 116)⟩,⟨⟨Z179,Z4160,Z179,Z179⟩,⟨Z933,(R (R Z5548 u100 100) u124 124),Z933,Z933⟩,⟨(R Z1628 u64 64),Z7056,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z402,Z4472,Z402,Z402⟩,⟨Z1133,Z6068,Z1133,Z1133⟩,⟨(R u101 Z1891 101),Z7504,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z3376⟩,⟨⟨(R Z665 u69 69),(R Z4776 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,Z6353,Z1307,Z1307⟩,(R u108 (R Z2271 u100 100) 108),Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3976 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z5120,Z811,Z811⟩,⟨Z1526,Z6818,Z1526,Z1526⟩,(R u54 Z2764 54)⟩,⟨⟨Z285,(R Z4244 u124 124),Z285,Z285⟩,⟨Z995,(R (R Z5714 u100 100) u124 124),Z995,Z995⟩,⟨Z1649,Z7107,Z1649,Z1649⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z471 10),(R Z4556 u100 100),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u119 Z1184 119),Z6134,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u101 Z1985 101),Z7733,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3443⟩,⟨⟨(R u10 Z682 10),(R (R Z4828 u8 8) u100 100),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1377 27),Z6456,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u46 (R Z2355 u38 38) 46),Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4027 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z830,(R Z5258 u100 100),Z830,Z830⟩,⟨Z1544,Z6892,Z1544,Z1544⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z324 u8 8),Z4320,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u116 Z1030 116),Z5966,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1734 u38 38),Z7308,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u91 Z546 91),Z4644,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1214,Z6253,Z1214,Z1214⟩,(R Z2061 u120 120),Z3496⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z4872 u8 8) u120 120),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u27 Z1396 27),Z6504,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u46 Z2450 46),Z3743⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z905,Z5431,Z905,Z905⟩,⟨(R u91 Z1584 91),Z6948,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2945 121)⟩,⟨⟨Z386,(R Z4384 u100 100),Z386,Z386⟩,⟨Z1107,Z5998,Z1107,Z1107⟩,⟨(R Z1814 u100 100),Z7401,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3322⟩,⟨⟨(R u108 Z600 108),(R Z4752 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1244,Z6305,Z1244,Z1244⟩,(R u46 (R u10 Z2136 10) 46),Z3572⟩,⟨⟨Z751,Z4905,Z751,Z751⟩,⟨(R Z1468 u21 21),Z6717,(R Z1468 u21 21),(R Z1468 u21 21)⟩,(R u54 Z2560 54),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z793,(R Z5084 u120 120),Z793,Z793⟩,⟨Z1510,Z6771,Z1510,Z1510⟩,(R (R (R u116 Z2695 116) u120 120) u124 124)⟩,⟨⟨(R Z190 u100 100),(R Z4180 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u27 Z941 27),(R (R Z5613 u100 100) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1632 u64 64),Z7060,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z406,(R Z4504 u124 124),Z406,Z406⟩,⟨Z1148,Z6072,Z1148,Z1148⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z7522,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,Z3384⟩,⟨⟨(R Z670 u69 69),(R Z4786 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u10 Z1327 10),Z6358,(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R (R u108 (R Z2275 u100 100) 108) u124 124),Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3988 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z817,(R Z5144 u120 120),Z817,Z817⟩,⟨Z1531,Z6829,Z1531,Z1531⟩,(R u54 (R Z2776 u38 38) 54)⟩,⟨⟨Z290,Z4264,Z290,Z290⟩,⟨Z1006,(R (R Z5770 u100 100) u120 120),Z1006,Z1006⟩,⟨Z1653,Z7118,Z1653,Z1653⟩,(R u121 Z3150 121)⟩,⟨⟨(R u10 Z480 10),(R Z4572 u100 100),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z6139,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,(R u101 Z1997 101),Z3449⟩,⟨⟨(R u46 Z686 46),(R (R Z4834 u8 8) u120 120),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1382 91),Z6460,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u47 Z2391 47),Z3690⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4035 u8 8) u120 120),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u65 Z859 65),(R Z5317 u100 100),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1550,Z6920,Z1550,Z1550⟩,(R u121 Z2930 121)⟩,⟨⟨Z334,(R Z4332 u100 100),Z334,Z334⟩,⟨(R u116 Z1034 116),Z5974,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1760 u100 100),Z7332,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u91 Z555 91),(R Z4680 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1224 u8 8),Z6257,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u57 Z2067 57),Z3536⟩,⟨⟨Z726,(R Z4882 u8 8),Z726,Z726⟩,⟨(R u27 Z1401 27),Z6536,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u128 Z2481 128),Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4112 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z913,Z5441,Z913,Z913⟩,⟨(R u91 Z1591 91),Z6971,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2949 57)⟩,⟨⟨Z390,(R Z4408 u120 120),Z390,Z390⟩,⟨(R u54 Z1111 54),Z6041,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1822,Z7424,Z1822,Z1822⟩,Z3337⟩,⟨⟨(R u108 Z611 108),(R Z4756 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1251 u120 120),Z6309,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R (R Z2168 u74 74) u110 110),Z3578⟩,⟨⟨Z761,(R Z4927 u100 100),Z761,Z761⟩,⟨(R u85 Z1475 85),Z6722,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2577,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z801 u8 8),Z5093,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1515,Z6783,Z1515,Z1515⟩,(R u54 (R u37 Z2706 37) 54)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4196,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z967 91),(R Z5653 u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1641 128),Z7072,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4520,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z6122,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z1957 u110 110) u118 118),Z7634,(R (R Z1957 u110 110) u118 118),(R (R Z1957 u110 110) u118 118)⟩,Z3390⟩,⟨⟨Z674,(R (R Z4803 u8 8) u100 100),Z674,Z674⟩,⟨(R Z1354 u74 74),Z6368,(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u46 Z2341 46),Z3641⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4000 u8 8),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z821,(R Z5179 u120 120),Z821,Z821⟩,⟨Z1536,Z6840,Z1536,Z1536⟩,(R u119 Z2850 119)⟩,⟨⟨(R Z296 u69 69),(R Z4276 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1018,(R Z5839 u120 120),Z1018,Z1018⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7129,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u54 (R u46 Z3175 46) 54)⟩,⟨⟨(R u10 Z484 10),(R Z4584 u100 100),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1201,Z6235,Z1201,Z1201⟩,Z2028,Z3475⟩,⟨⟨(R u46 (R u10 Z690 10) 46),(R Z4852 u8 8),(R u46 (R u10 Z690 10) 46),(R u46 (R u10 Z690 10) 46)⟩,⟨(R u91 Z1387 91),Z6464,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u47 (R Z2404 u45 45) 47),Z3696⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4048 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5353 u100 100),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1560 27),Z6924,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z350 u69 69),Z4347,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1073 85),Z5986,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1765,Z7343,Z1765,Z1765⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z565,(R (R Z4712 u120 120) u124 124),Z565,Z565⟩,⟨Z1229,Z6263,Z1229,Z1229⟩,(R u121 Z2102 121),Z3545⟩,⟨⟨(R u47 Z733 47),(R (R Z4886 u8 8) u124 124),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u91 Z1421 91),Z6540,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2503 57),Z3756⟩⟩,⟨⟨⟨Z161,Z4128,Z161,Z161⟩,⟨Z922,Z5462,Z922,Z922⟩,⟨(R u91 Z1598 91),Z6982,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u57 Z2955 57)⟩,⟨⟨Z394,Z4428,Z394,Z394⟩,⟨(R u54 Z1115 54),Z6048,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R (R Z1842 u44 44) u52 52),Z7435,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3352⟩,⟨⟨(R Z640 u45 45),(R Z4761 u8 8),(R Z640 u45 45),(R Z640 u45 45)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6313,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2198 108),Z3593⟩,⟨⟨(R Z773 u111 111),(R Z4981 u100 100),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u85 Z1487 85),Z6734,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2587,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z806,Z5104,Z806,Z806⟩,⟨Z1521,Z6795,Z1521,Z1521⟩,(R u54 Z2757 54)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4220,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z985,(R Z5710 u100 100),Z985,Z985⟩,⟨(R u128 Z1645 128),Z7084,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u57 Z3116 57)⟩,⟨⟨(R Z455 u74 74),(R Z4540 u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z6129,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u37 Z1962 37),Z7652,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3417⟩,⟨⟨(R u46 (R u10 Z678 10) 46),(R (R Z4809 u8 8) u120 120),(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨(R Z1358 u74 74),Z6450,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3656⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z4012 u8 8) u100 100),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z826,(R Z5218 u120 120),Z826,Z826⟩,⟨Z1540,Z6887,Z1540,Z1540⟩,(R (R u119 (R Z2856 u117 117) 119) u120 120)⟩,⟨⟨Z317,(R Z4304 u124 124),Z317,Z317⟩,⟨(R u116 Z1025 116),Z5954,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7296,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R u27 Z522 27),(R Z4608 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1206,Z6246,Z1206,Z1206⟩,Z2052,Z3489⟩,⟨⟨Z705,(R (R Z4862 u8 8) u100 100),Z705,Z705⟩,⟨(R u91 Z1392 91),Z6500,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2435,Z3718⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4068,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z896,(R Z5380 u100 100),Z896,Z896⟩,⟨(R u27 Z1570 27),Z6936,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2941 121)⟩,⟨⟨Z382,Z4364,Z382,Z382⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5993,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z1788,Z7354,Z1788,Z1788⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R u10 Z579 10),(R Z4733 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1235,Z6301,Z1235,Z1235⟩,(R u46 (R u10 Z2124 10) 46),Z3563⟩,⟨⟨Z738,(R Z4892 u8 8),Z738,Z738⟩,⟨(R u91 Z1426 91),Z6572,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2537 u117 117),Z3780⟩⟩,⟨⟨⟨Z165,Z4144,Z165,Z165⟩,⟨Z929,(R Z5504 u120 120),Z929,Z929⟩,⟨Z1614,Z6993,Z1614,Z1614⟩,(R u121 Z2980 121)⟩,⟨⟨Z398,Z4448,Z398,Z398⟩,⟨(R u85 Z1126 85),Z6064,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1883 37),Z7453,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3359⟩,⟨⟨Z647,(R Z4766 u8 8),Z647,Z647⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6317,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2253 108),Z3603⟩,⟨⟨Z777,(R (R Z5017 u100 100) u120 120),Z777,Z777⟩,⟨Z1500,Z6739,Z1500,Z1500⟩,(R u119 (R u116 Z2621 116) 119),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z784,Z5074,Z784,Z784⟩,⟨Z1505,Z6768,Z1505,Z1505⟩,(R u119 Z2639 119)⟩,⟨⟨Z184,Z4164,Z184,Z184⟩,⟨Z934,(R Z5594 u120 120),Z934,Z934⟩,⟨(R Z1629 u64 64),Z7057,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z403,(R Z4476 u100 100),Z403,Z403⟩,⟨Z1135,Z6069,Z1135,Z1135⟩,⟨(R u101 Z1894 101),Z7512,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z3378⟩,⟨⟨(R Z666 u69 69),(R Z4777 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1318,Z6354,Z1318,Z1318⟩,(R (R u108 Z2272 108) u124 124),Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3979 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z812,Z5125,Z812,Z812⟩,⟨Z1527,Z6819,Z1527,Z1527⟩,(R u54 Z2766 54)⟩,⟨⟨Z287,Z4248,Z287,Z287⟩,⟨Z1000,(R Z5715 u100 100),Z1000,Z1000⟩,⟨(R u128 Z1650 128),Z7108,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z472 10),(R Z4560 u100 100),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1186 85),Z6136,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u119 (R u101 Z1987 101) 119),Z3445⟩,⟨⟨(R u10 Z683 10),(R Z4829 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1378 91),Z6457,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u47 Z2388 47),Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4028 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z833 1),(R Z5270 u100 100),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1545,Z6893,Z1545,Z1545⟩,(R u57 Z2917 57)⟩,⟨⟨Z326,Z4324,Z326,Z326⟩,⟨(R u116 Z1031 116),Z5968,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1735 u38 38),Z7310,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u128 (R u119 Z3246 119) 128)⟩,⟨⟨(R u91 Z548 91),Z4652,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1216,Z6254,Z1216,Z1216⟩,(R (R Z2062 u100 100) u120 120),Z3508⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z4874 u8 8),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u27 Z1398 27),Z6533,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u128 (R u108 Z2478 108) 128),Z3745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4096,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z906,Z5432,Z906,Z906⟩,⟨(R u91 Z1585 91),Z6949,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2946⟩,⟨⟨Z387,Z4388,Z387,Z387⟩,⟨(R u54 Z1108 54),Z6000,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R Z1815 u100 100),Z7402,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3323⟩,⟨⟨Z608,(R Z4753 u8 8),Z608,Z608⟩,⟨Z1248,Z6306,Z1248,Z1248⟩,(R u10 Z2137 10),Z3574⟩,⟨⟨Z752,(R Z4911 u100 100),Z752,Z752⟩,⟨(R Z1469 u21 21),Z6719,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R Z2565 u52 52),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z796,Z5088,Z796,Z796⟩,⟨Z1511,Z6779,Z1511,Z1511⟩,(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,⟨⟨(R Z191 u100 100),Z4184,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u27 Z945 27),Z5618,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1634,Z7068,Z1634,Z1634⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4508,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1154,Z6110,Z1154,Z1154⟩,⟨(R u101 Z1932 101),Z7523,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z3385⟩,⟨⟨Z671,(R Z4787 u8 8),Z671,Z671⟩,⟨Z1329,Z6362,Z1329,Z1329⟩,(R u101 Z2320 101),Z3635⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z3991 u8 8),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z818,(R Z5150 u100 100),Z818,Z818⟩,⟨Z1532,Z6830,Z1532,Z1532⟩,(R u54 (R Z2777 u38 38) 54)⟩,⟨⟨Z293,Z4268,Z293,Z293⟩,⟨(R Z1011 u52 52),(R (R (R Z5783 u100 100) u120 120) u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7119,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z3155 u117 117)⟩,⟨⟨(R u10 Z481 10),(R (R Z4573 u100 100) u120 120),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z6140,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,(R u119 (R u101 Z2000 101) 119),Z3469⟩,⟨⟨(R u46 Z687 46),(R Z4836 u8 8),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1383 91),Z6461,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u47 Z2392 47),Z3691⟩⟩,⟨⟨⟨Z88,(R (R Z4036 u8 8) u120 120),Z88,Z88⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z5330 u100 100),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1554 27),Z6921,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z347 u69 69),Z4336,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u116 Z1035 116),Z5976,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1761 u100 100),Z7333,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u91 Z557 91),(R Z4684 u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1225 u8 8),Z6260,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R Z2086 u45 45),Z3538⟩,⟨⟨(R u47 Z728 47),(R Z4883 u8 8),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u27 Z1402 27),Z6537,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2488,Z3750⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z918,Z5443,Z918,Z918⟩,⟨(R u91 Z1592 91),Z6972,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2950 57)⟩,⟨⟨Z391,(R Z4412 u124 124),Z391,Z391⟩,⟨Z1112,Z6042,Z1112,Z1112⟩,⟨Z1825,Z7425,Z1825,Z1825⟩,Z3339⟩,⟨⟨(R Z612 u74 74),(R Z4757 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1252 u120 120),Z6310,(R Z1252 u120 120),(R Z1252 u120 120)⟩,Z2170,Z3579⟩,⟨⟨Z764,Z4937,Z764,Z764⟩,⟨(R u85 Z1481 85),Z6723,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u116 Z2581 116),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z803 u8 8),Z5096,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1516,Z6784,Z1516,Z1516⟩,(R u54 (R u37 Z2708 37) 54)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4204,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z971 91),Z5657,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1642 128),Z7073,(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z3105⟩,⟨⟨(R u65 Z443 65),Z4524,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1175 85),Z6124,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1958,Z7635,Z1958,Z1958⟩,Z3412⟩,⟨⟨(R u46 Z675 46),(R Z4804 u8 8),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1355,Z6370,Z1355,Z1355⟩,(R u46 Z2342 46),Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4004 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z822,Z5197,Z822,Z822⟩,⟨Z1537,Z6848,Z1537,Z1537⟩,(R (R u119 (R Z2853 u117 117) 119) u120 120)⟩,⟨⟨(R Z297 u69 69),Z4280,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u116 Z1019 116),(R (R Z5847 u120 120) u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7137,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u54 (R u46 Z3178 46) 54)⟩,⟨⟨(R u10 Z485 10),(R Z4588 u100 100),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1202,Z6236,Z1202,Z1202⟩,(R (R Z2033 u8 8) u38 38),Z3479⟩,⟨⟨(R u46 Z691 46),(R Z4853 u8 8),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1388 91),Z6494,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u47 (R Z2406 u45 45) 47),Z3699⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,(R Z5363 u100 100),Z883,Z883⟩,⟨(R u27 Z1564 27),Z6932,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z352 u69 69),Z4348,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5988,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1773,Z7344,Z1773,Z1773⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u10 Z567 10),(R Z4716 u120 120),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1230,Z6264,Z1230,Z1230⟩,(R u121 Z2106 121),Z3546⟩,⟨⟨(R u47 Z734 47),(R Z4887 u8 8),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u91 Z1422 91),Z6569,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2511,Z3757⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4132,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z924,(R (R Z5469 u100 100) u120 120),Z924,Z924⟩,⟨Z1606,Z6983,Z1606,Z1606⟩,(R u121 Z2977 121)⟩,⟨⟨Z395,(R Z4432 u100 100),Z395,Z395⟩,⟨(R u85 Z1122 85),Z6054,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7436,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3353⟩,⟨⟨(R Z642 u45 45),(R Z4762 u8 8),(R Z642 u45 45),(R Z642 u45 45)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6314,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2205 108),Z3596⟩,⟨⟨(R Z774 u111 111),(R Z4988 u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u85 Z1488 85),Z6736,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R Z2592 u118 118),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z5105 u100 100),Z808,Z808⟩,⟨Z1522,Z6796,Z1522,Z1522⟩,(R u54 Z2758 54)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4228,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z989,(R Z5711 u100 100),Z989,Z989⟩,⟨Z1646,Z7085,Z1646,Z1646⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z460 10),(R Z4544 u124 124),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u119 Z1181 119),Z6130,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7688,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,Z3420⟩,⟨⟨Z679,(R Z4811 u8 8),Z679,Z679⟩,⟨(R u27 Z1363 27),Z6451,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3658⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4016 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z827,Z5220,Z827,Z827⟩,⟨Z1541,Z6889,Z1541,Z1541⟩,(R u119 (R Z2858 u117 117) 119)⟩,⟨⟨Z320,Z4308,Z320,Z320⟩,⟨Z1027,Z5955,Z1027,Z1027⟩,⟨Z1712,Z7297,Z1712,Z1712⟩,Z3211⟩,⟨⟨(R u27 Z531 27),(R Z4612 u124 124),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1208,Z6248,Z1208,Z1208⟩,(R (R Z2058 u100 100) u120 120),Z3491⟩,⟨⟨Z711,(R (R (R Z4864 u8 8) u100 100) u120 120),Z711,Z711⟩,⟨(R u91 Z1393 91),Z6501,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u47 (R u46 Z2437 46) 47),Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4072,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z898,Z5383,Z898,Z898⟩,⟨(R u27 Z1571 27),Z6937,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2942 121)⟩,⟨⟨Z383,Z4368,Z383,Z383⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5994,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1791,Z7362,Z1791,Z1791⟩,Z3317⟩,⟨⟨(R Z590 u44 44),(R Z4738 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1238,Z6302,Z1238,Z1238⟩,(R u10 Z2126 10),Z3564⟩,⟨⟨(R u47 Z739 47),(R (R Z4894 u8 8) u120 120),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u91 Z1428 91),Z6713,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2541,Z3784⟩⟩,⟨⟨⟨Z172,Z4148,Z172,Z172⟩,⟨Z930,(R Z5511 u100 100),Z930,Z930⟩,⟨Z1618,Z7001,Z1618,Z1618⟩,(R u121 Z2981 121)⟩,⟨⟨Z399,(R Z4456 u120 120),Z399,Z399⟩,⟨(R u85 Z1127 85),Z6065,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u45 45),Z7501,(R (R (R u37 Z1888 37) u38 38) u45 45),(R (R (R u37 Z1888 37) u38 38) u45 45)⟩,Z3372⟩,⟨⟨Z650,(R Z4767 u8 8),Z650,Z650⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6318,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2256 108),Z3604⟩,⟨⟨Z778,Z5058,Z778,Z778⟩,⟨Z1501,Z6740,Z1501,Z1501⟩,(R u116 Z2623 116),Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33417 ok33417)
