import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s26544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 7084333445201925619756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197630113) (lf 7231844330904412749838) (lf 141300197630113) (lf 141300197630113)) (lf 140203773485287)) (node (node (lf 1155085) (lf 1080971123154092056) (lf 1155085) (lf 1155085)) (node (lf 1062952877965025420) (lf 936847137911209992) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712335) (lf 103364830920736) (lf 1712335) (lf 1712335)) (lf 16443416757)) (node (node (lf 18143619768341) (lf 1035944475614822484) (lf 18143619768341) (lf 18143619768341)) (node (lf 516135) (lf 16577511494) (lf 516135) (lf 516135)) (node (lf 6510305365) (lf 8781541999571487998020) (lf 6510305365) (lf 6510305365)) (lf 70927023841377)) (node (node (lf 1302679) (lf 136350985551916) (lf 1302679) (lf 1302679)) (node (lf 95507501207548606221221916) (lf 7674737322161552801800) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1099004218327990436) (lf 3408159))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 8486529189186280128556) (lf 15503581351) (lf 15503581351)) (node (lf 6778691653) (lf 8781532962685419290638) (lf 6778691653) (lf 6778691653)) (lf 141303419363537)) (node (node (lf 1216014783430770703) (lf 1008913530189774888) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071953480082833550) (lf 806225706689396750) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131956429430990) (lf 11812503588) (lf 131956429430990) (lf 131956429430990)) (lf 1153058410315284664)) (node (node (lf 12416393365) (lf 1144039662764933220) (lf 12416393365) (lf 12416393365)) (node (lf 4362543157) (lf 15973376110) (lf 4362543157) (lf 4362543157)) (node (lf 139653010866382) (lf 9445804931310846591046) (lf 139653010866382) (lf 139653010866382)) (lf 70926620958785)) (node (node (lf 10625756967207516225564) (lf 136353804124246) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472885) (lf 6936615359831718608908) (lf 139101174472885) (lf 139101174472885)) (lf 909419) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 792726454291169416) (lf 9150611976940543574062) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436399685) (lf 7231862348601457147924) (lf 5436399685) (lf 5436399685)) (lf 2056437)) (node (node (lf 29139004497941) (lf 1144021519279570988) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475564880044) (lf 12013699092) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295802005) (lf 9445669804630327558180) (lf 14295802005) (lf 14295802005)) (lf 8658067517)) (node (node (lf 33537319477269) (lf 94568469331996) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711688377) (lf 7305550239107557474312) (lf 16711688377) (lf 16711688377)) (lf 17248821409) (lf 141303956250817)) (node (node (lf 1008911880453062808) (lf 9297969744653746339864) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341883) (lf 7674566187574735667212) (lf 8523341883) (lf 8523341883)) (lf 13429788191944845590572) (lf 3309885))) (node (node (node (lf 10134610055) (lf 13087703092) (lf 10134610055) (lf 10134610055)) (node (lf 33538124849165) (lf 8412724220483030745172) (lf 33538124849165) (lf 33538124849165)) (node (lf 128656686547138) (lf 8781541973183208931348) (lf 128656686547138) (lf 128656686547138)) (lf 8121131061)) (node (node (lf 6641530511650192507012) (lf 954870335869190202) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 891816092325429308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150809) (lf 15839133804) (lf 14430150809) (lf 14430150809)) (lf 1153060609204256956)) (node (node (lf 103914654638221) (lf 94569274638376) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026781) (lf 87970057289736) (lf 35738222026781) (lf 35738222026781)) (lf 59930162274341) (lf 3244301)) (node (node (lf 88255274414894044227608580) (lf 8412724189696705167388) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11806492703664705601592) (lf 8707745985290935238668) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 9298240007368015970476) (lf 3342667)))) (node (node (node (node (lf 286727) (lf 3424613) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 6862999537914772619308) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595480224) (lf 882802293517877262) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9372026984762365821102)) (node (node (lf 1206988891270258692) (lf 878297595318222876) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3154436111) (lf 1062947927477813256) (lf 3154436111) (lf 3154436111)) (node (lf 16040714439) (lf 7674737335355692335136) (lf 16040714439) (lf 16040714439)) (lf 974935)) (node (node (lf 10330428896601853558792) (lf 1026938375871692886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515687) (lf 13960110160) (lf 1515687) (lf 1515687)) (node (lf 6510256157) (lf 8781587035567761784900) (lf 6510256157) (lf 6510256157)) (lf 70927023808577)) (node (node (lf 10671546511) (lf 123157382692916) (lf 10671546511) (lf 10671546511)) (node (lf 106115557187765) (lf 9445624753240890982408) (lf 106115557187765) (lf 106115557187765)) (lf 13208400242012121219110) (lf 3244321))) (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (node (lf 1333096278779019300) (lf 9298276000423524368428) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1026932878448541828) (lf 114358739402766) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132507057660081)) (node (node (lf 113261375774854) (lf 1144021519011135528) (lf 113261375774854) (lf 113261375774854)) (node (lf 106114751783085) (lf 936847138313863182) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 103365099356196) (lf 14295916691) (lf 14295916691)) (lf 17114833147)) (node (node (lf 12416393353) (lf 1144040762276560998) (lf 12416393353) (lf 12416393353)) (node (lf 4362543145) (lf 5460866824533992112136) (lf 4362543145) (lf 4362543145)) (node (lf 139652339712158) (lf 8781713142954398154832) (lf 139652339712158) (lf 139652339712158)) (lf 141304359002353)) (node (node (lf 123705863954589) (lf 131956428636256) (lf 123705863954589) (lf 123705863954589)) (node (lf 103915996946589) (lf 5903624713299868942348) (lf 103915996946589) (lf 103915996946589)) (lf 16846266603) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 3959808045) (lf 9298276001523035996206) (lf 3959808045) (lf 3959808045)) (node (lf 180325276237832) (lf 1062946279015677972) (lf 180325276237832) (lf 180325276237832)) (lf 2023603)) (node (node (lf 83417800140907063963435012) (lf 1080971124630487086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483379) (lf 1112518861070893088) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 12617908284) (lf 1761367) (lf 1761367)) (lf 141304224768237)) (node (node (lf 4093911069) (lf 105563585773596) (lf 4093911069) (lf 4093911069)) (node (lf 9150449853405299277976) (lf 8781289765007005958152) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 141302345375905) (lf 9482770506746634698944)) (node (node (lf 811043) (lf 8486258964412544385052) (lf 811043) (lf 811043)) (node (lf 12953575599) (lf 6936714439023520940044) (lf 12953575599) (lf 12953575599)) (lf 132507057823949) (lf 3440961))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 9298276037806919712880) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906480325) (lf 9445669795834234535956) (lf 15906480325) (lf 15906480325)) (lf 7852564565)) (node (node (lf 7822230220957683957892) (lf 1144021520219095098) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 1112497972765573188) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950549) (lf 107764756545596) (lf 16711950549) (lf 16711950549)) (lf 14093889002893308969022)) (node (node (lf 18144022421519) (lf 125355600674856) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064438813) (lf 90169080578056) (lf 33539064438813) (lf 33539064438813)) (lf 13134604253569890156580) (lf 3162383)) (node (node (lf 99517413499043) (lf 8855464061865049227292) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691421873) (lf 9445624755439914237964) (lf 106115691421873) (lf 106115691421873)) (lf 69826572574823) (lf 3293521)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 7084387488397454164012) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 1062946278613024782) (lf 581699) (lf 581699)) (lf 70926084202605)) (node (node (lf 112160656171140) (lf 1144021518205829148) (lf 112160656171140) (lf 112160656171140)) (node (lf 131403519221927) (lf 846775145632071692) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 114359947362336) (lf 16040714383) (lf 16040714383)) (lf 2023639)) (node (node (lf 88520954929289) (lf 1026943873429831776) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466535) (lf 1062963873282097232) (lf 1466535) (lf 1466535)) (node (lf 1567320846489042972) (lf 114362497499206) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70926889590897)) (node (node (lf 35736342749209) (lf 138550948364346) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399665325) (lf 9445669789237164769288) (lf 103916399665325) (lf 103916399665325)) (lf 1108016365720846534) (lf 3227941))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824421) (lf 7084360467899201519662) (lf 97318121824421) (lf 97318121824421)) (node (lf 6912925767) (lf 140747018862606) (lf 6912925767) (lf 6912925767)) (lf 1085498367919390896)) (node (node (lf 1543675923) (lf 878307491996762156) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 1153019920428040206) (lf 132504104607919) (lf 132504104607919)) (node (lf 46734814781461) (lf 107763145932836) (lf 46734814781461) (lf 46734814781461)) (lf 17114816699)) (node (node (lf 12550660243) (lf 1135043458626453624) (lf 12550660243) (lf 12550660243)) (node (lf 8120639529) (lf 6936606350433440595976) (lf 8120639529) (lf 8120639529)) (node (lf 8657838113) (lf 140753327095916) (lf 8657838113) (lf 8657838113)) (lf 141304358904001)) (node (node (lf 123705863938201) (lf 131956697071716) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697964) (lf 7674512144379207122956) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 68726792478821) (lf 3506487))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370914) (lf 9298023803242437673012) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876635) (lf 7305793440084505690132) (lf 876635) (lf 876635)) (lf 1859795)) (node (node (lf 83418980840616371656237060) (lf 878307492533633076) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1532083) (lf 11006271524) (lf 1532083) (lf 1532083)) (node (lf 1761491) (lf 13154779204) (lf 1761491) (lf 1761491)) (lf 141304224719037)) (node (node (lf 4093878285) (lf 125354795368476) (lf 4093878285) (lf 4093878285)) (node (lf 11585104751533025091634) (lf 6936642379230459625480) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 15772459235) (lf 3195139)) (node (node (lf 29139809902627) (lf 7084387479601361141788) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819325087) (lf 9445471633052583362572) (lf 12819325087) (lf 12819325087)) (lf 132507057627309) (lf 3227973))) (node (node (node (lf 9740061028098481635332) (lf 16107724912) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812916909) (lf 806221308240166920) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 9445795896623801139220) (lf 1695823) (lf 1695823)) (lf 16712114405)) (node (node (lf 5838725143) (lf 1035935129564659776) (lf 5838725143) (lf 5838725143)) (node (lf 134702859460757) (lf 13154312260) (lf 134702859460757) (lf 134702859460757)) (node (lf 136354475983060) (lf 8781541995173441486908) (lf 136354475983060) (lf 136354475983060)) (lf 141304358887615)) (node (node (lf 12819112095) (lf 95669054717996) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311925) (lf 7305757404690416893960) (lf 68723839311925) (lf 68723839311925)) (lf 125909316706469) (lf 3326223)) (node (node (lf 125905692598437) (lf 9298275991627431346204) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744801) (lf 130851279847436) (lf 141300197744801) (lf 141300197744801)) (lf 110621361578709332567834702) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 9298023798844391161900) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 103363622961166) (lf 1630403) (lf 1630403)) (lf 1657395039200723052)) (node (node (lf 1171471) (lf 1080971123556745246) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 16577036300) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080987069898670284) (lf 130852622024736) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1693419988264583224)) (node (node (lf 101715631349909) (lf 1144037463741677664) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023615) (lf 1112519963803762768) (lf 2023615) (lf 2023615)) (node (lf 15101255839) (lf 129755660517446) (lf 15101255839) (lf 15101255839)) (lf 70926889525313)) (node (node (lf 53330676293657) (lf 139650862661696) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021037) (lf 9445795890026731372552) (lf 139100906021037) (lf 139100906021037)) (lf 9076870067985174806694) (lf 3424553))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 97318121808009) (lf 9150422825756193669166) (lf 97318121808009) (lf 97318121808009)) (node (lf 963883583311200390) (lf 7674566191972782178324) (lf 963883583311200390) (lf 963883583311200390)) (lf 1007715)) (node (node (lf 1237139) (lf 1035935128222482476) (lf 1237139) (lf 1237139)) (node (lf 132504104607913) (lf 882803943187972116) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916741) (lf 8707755005684329529380) (lf 14295916741) (lf 14295916741)) (lf 8389615725)) (node (node (lf 12483526802) (lf 94568200896536) (lf 12483526802) (lf 12483526802)) (node (lf 12416622745) (lf 9445363544462503018504) (lf 12416622745) (lf 12416622745)) (lf 2105569) (lf 141304224751809)) (node (node (lf 1008894837821505688) (lf 139654083887216) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592303) (lf 6051252709085342334988) (lf 4362592303) (lf 4362592303)) (lf 68726792429613) (lf 3440955))) (node (node (node (lf 9597689991) (lf 13087522846) (lf 9597689991) (lf 9597689991)) (node (lf 7315234853) (lf 9372026958916594040896) (lf 7315234853) (lf 7315234853)) (node (lf 1925325) (lf 8781532965983954173972) (lf 1925325) (lf 1925325)) (lf 2007157)) (node (node (lf 117108525703317) (lf 1080971125033140276) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538930286613) (lf 1062947929356861476) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430036119) (lf 1062958375522631750) (lf 14430036119) (lf 14430036119)) (lf 9445872513900345131196)) (node (node (lf 10537312397) (lf 138548935098396) (lf 10537312397) (lf 10537312397)) (node (lf 1126004373065261234) (lf 8707529810309797806088) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1876069) (lf 3383707)) (node (node (lf 55528894341157) (lf 8265096193911231774748) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 7231970430594467725324) (lf 17114325151) (lf 17114325151)) (lf 139104127393965) (lf 3162439))) (node (node (node (lf 92368171745412) (lf 878297595049787416) (lf 92368171745412) (lf 92368171745412)) (node (lf 130303739076749) (lf 846775145363636232) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 8781388857392947822624) (lf 7449731143) (lf 7449731143)) (lf 16980549845)) (node (node (lf 10671546503) (lf 1144021520621748288) (lf 10671546503) (lf 10671546503)) (node (lf 9002857885867424759956) (lf 1112503470458011718) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354475983000) (lf 140750105870396) (lf 136354475983000) (lf 136354475983000)) (lf 9445881521099734106302)) (node (node (lf 105014166282383) (lf 116559775957036) (lf 105014166282383) (lf 105014166282383)) (node (lf 33538661785629) (lf 107761266884616) (lf 33538661785629) (lf 33538661785629)) (lf 134705543946405) (lf 3375385)) (node (node (lf 99517413499013) (lf 9297942731852075089960) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728417) (lf 7231790287708884205582) (lf 141300197728417) (lf 141300197728417)) (lf 132507192090855) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 8412499018511429255212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7121298999747529801888) (lf 87970459942926) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203773452463)) (node (node (lf 147336437276676) (lf 1135014318682636312) (lf 147336437276676) (lf 147336437276676)) (node (lf 1062952877763625100) (lf 1112503466297262088) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040730831) (lf 107762877497376) (lf 16040730831) (lf 16040730831)) (lf 991351)) (node (node (lf 18143619751945) (lf 1080980471888609364) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730989123072213014) (lf 1062958375723958342) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8389402715) (lf 9445624786226239815748) (lf 8389402715) (lf 8389402715)) (lf 70927023841345)) (node (node (lf 12819095695) (lf 138550008840236) (lf 12819095695) (lf 12819095695)) (node (lf 95509714830349899919687708) (lf 108860778528776) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 9003074083391570215076) (lf 3440927))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 8855464070661142249516) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 9445615749340171108366) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 141303419363505)) (node (node (lf 9961593105864873598982) (lf 1026927928699289640) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071961176731410574) (lf 882803942785318926) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131956429430988) (lf 1062946280089419812) (lf 131956429430988) (lf 131956429430988)) (lf 2056315)) (node (node (lf 101715631349897) (lf 1080990367493259366) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639465) (lf 16577839214) (lf 3825639465) (lf 3825639465)) (node (lf 123159665295518) (lf 129756331606096) (lf 123159665295518) (lf 123159665295518)) (lf 70926084087873)) (node (node (lf 10625756967207516209176) (lf 138552827412566) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557073053) (lf 7305550241306580729868) (lf 106115557073053) (lf 106115557073053)) (lf 876643) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 9371972905825460846638) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4765294601) (lf 90169885884436) (lf 4765294601) (lf 4765294601)) (lf 2007267)) (node (node (lf 46731190542357) (lf 878300895061114926) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080969475564880040) (lf 135801498501152) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16443416725) (lf 129753378816036) (lf 16443416725) (lf 16443416725)) (lf 8389566573)) (node (node (lf 2214830101) (lf 95667980976156) (lf 2214830101) (lf 2214830101)) (node (lf 12416524441) (lf 7674485120582419595272) (lf 12416524441) (lf 12416524441)) (lf 17248821457) (lf 141303419248833)) (node (node (lf 1335331) (lf 9298023787849274884120) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 87970325725196) (lf 4228243487) (lf 4228243487)) (lf 13429788193594314358828) (lf 3350935))) (node (node (node (lf 11208351879) (lf 13087752250) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 8855464092651374805076) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432133) (lf 114359142055956) (lf 14027432133) (lf 14027432133)) (lf 8389566565)) (node (node (lf 7822122132367603810436) (lf 1026927929907249210) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568007182266614972436) (lf 1112497972228702268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711950551) (lf 15973351534) (lf 16711950551) (lf 16711950551)) (lf 2089087)) (node (node (lf 103914386137229) (lf 95668786282536) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311931) (lf 8707583853505326350344) (lf 68723839311931) (lf 68723839311931)) (lf 64328208785445) (lf 3260685)) (node (node (lf 95119098552483) (lf 8855446047466539712540) (lf 95119098552483) (lf 95119098552483)) (node (lf 11806492703664705601568) (lf 108861046964236) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 9298226494919463764140) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 891809492772634638) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9372026984762097385646)) (node (node (lf 95118293049477) (lf 954870333855924252) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 1112518859460280328) (lf 7449468967) (lf 7449468967)) (node (lf 13893165199) (lf 108862389141536) (lf 13893165199) (lf 13893165199)) (lf 2040055)) (node (node (lf 88520954929301) (lf 1080981571400237142) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515671) (lf 13959618640) (lf 1515671) (lf 1515671)) (node (lf 8389402653) (lf 129755526299716) (lf 8389402653) (lf 8389402653)) (lf 70927023743073)) (node (node (lf 12819095695) (lf 138550545711156) (lf 12819095695) (lf 12819095695)) (node (lf 106115557187757) (lf 114358336749576) (lf 106115557187757) (lf 106115557187757)) (lf 13208400238163494748198) (lf 3277089))) (node (node (node (lf 1409359877) (lf 3473779) (lf 1409359877) (lf 1409359877)) (node (lf 10920724715757726105608) (lf 9372062976718496792620) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1026937276495052932) (lf 9445669792535699652622) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 141303419117745)) (node (node (lf 113261375897743) (lf 878297596391964716) (lf 113261375897743) (lf 113261375897743)) (node (lf 132503030849709) (lf 12013649934) (lf 132503030849709) (lf 132503030849709)) (node (lf 963886882651390098) (lf 8707709969688055742500) (lf 963886882651390098) (lf 963886882651390098)) (lf 16980599019)) (node (node (lf 6789122479188201341064) (lf 1117024662070427760) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543129) (lf 5903588682303826657288) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 9445795929609149972560) (lf 1843297) (lf 1843297)) (lf 141304359002337)) (node (node (lf 106113677910169) (lf 136354475212896) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971885) (lf 792714907673067532) (lf 139100905971885) (lf 139100905971885)) (lf 16040943843) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 1342130966160048162) (lf 7084387492795500675124) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 745551) (lf 1071953478270435348) (lf 745551) (lf 745551)) (lf 2056419)) (node (node (lf 83418980732527781374738436) (lf 1116999921649516590) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 417827) (lf 882803944261713956) (lf 417827) (lf 417827)) (node (lf 1540295949585891350) (lf 1062952877964492860) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 141304224768189)) (node (node (lf 33537050976269) (lf 116558702215196) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 5903624711100845686792) (lf 1531963) (lf 1531963)) (lf 6913040483) (lf 9482770504547611443392)) (node (node (lf 11208532131) (lf 6420241642551826022428) (lf 11208532131) (lf 11208532131)) (node (lf 12953575583) (lf 7305649320498383061004) (lf 12953575583) (lf 12953575583)) (lf 132507057823917) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 15033983072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 9372063014101892137072) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758931085) (lf 129752305074196) (lf 13758931085) (lf 13758931085)) (lf 7852564533)) (node (node (lf 7822230220957885309060) (lf 954870336271843392) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 936856482619195460) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101239449) (lf 8707746011679214305340) (lf 15101239449) (lf 15101239449)) (lf 141304358985967)) (node (node (lf 1288063580436160534) (lf 131952670539816) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 68723570860077) (lf 882802293115224072) (lf 68723570860077) (lf 68723570860077)) (lf 13134604257418382180388) (lf 3211535)) (node (node (lf 125906229436579) (lf 9298185919634883772444) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744829) (lf 114358605185036) (lf 141300197744829) (lf 141300197744829)) (lf 62129856897071) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 9297996777246626889772) (lf 11342766243) (lf 11342766243)) (node (lf 680003) (lf 1071953477867782158) (lf 680003) (lf 680003)) (lf 62129856946257)) (node (node (lf 112161729912964) (lf 878296495940796446) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015240155279) (lf 882803942651101196) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 8707800039481580060704) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 10805780631) (lf 1080987068958376032) (lf 10805780631) (lf 10805780631)) (node (lf 1466519) (lf 1062963869255565392) (lf 1466519) (lf 1466519)) (node (lf 1567320846086340636) (lf 8707800060372300988486) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70926889590881)) (node (node (lf 53330676293663) (lf 131954281152576) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399665309) (lf 129751499767816) (lf 103916399665309) (lf 103916399665309)) (lf 1108016365720846502) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 9150395804158429397038) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768159698950) (lf 792721505279803412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1153054011731607728)) (node (node (lf 10134659219) (lf 954870334929666092) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 806232304161914900) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704818709) (lf 8707745998485074772004) (lf 5704818709) (lf 5704818709)) (lf 16846250171)) (node (node (lf 102265185861778) (lf 1144050657881211000) (lf 102265185861778) (lf 102265185861778)) (node (lf 8120639513) (lf 7305541231908302716936) (lf 8120639513) (lf 8120639513)) (node (lf 70925010214945) (lf 140753461313646) (lf 70925010214945) (lf 70925010214945)) (lf 141304358772929)) (node (node (lf 123708011454621) (lf 138553766936676) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401697948) (lf 81373255860236) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 68727060930661) (lf 3522871))) (node (node (node (lf 1006706695) (lf 3309953) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 9298023806540972556346) (lf 1417261) (lf 1417261)) (node (lf 1486246157188972610) (lf 7674728321559367811092) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1859763)) (node (node (lf 99516071190675) (lf 954870335466537012) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466531) (lf 12013830180) (lf 1466531) (lf 1466531)) (node (lf 14430134471) (lf 1071964475265761348) (lf 14430134471) (lf 14430134471)) (lf 141304224653501)) (node (node (lf 10805813397) (lf 126454307012636) (lf 10805813397) (lf 10805813397)) (node (lf 12819341499) (lf 7231790284410349322248) (lf 12819341499) (lf 12819341499)) (lf 15772475619) (lf 3318163)) (node (node (lf 29140078370853) (lf 7822257242551085383708) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 882802293383659532) (lf 17114325179) (lf 17114325179)) (lf 139104127590605) (lf 3260741))) (node (node (node (lf 92919001325701) (lf 16644595832) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577741) (lf 806222407751811080) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 7231862355198526914592) (lf 5436465223) (lf 5436465223)) (lf 16712114389)) (node (node (lf 10268893331) (lf 1080971125838446656) (lf 10268893331) (lf 10268893331)) (node (lf 134702322458773) (lf 16577495108) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159665344664) (lf 114361826410556) (lf 123159665344664) (lf 123159665344664)) (lf 17114816751)) (node (node (lf 1319071) (lf 98967589650476) (lf 1319071) (lf 1319071)) (node (lf 35738221912093) (lf 103363220307976) (lf 35738221912093) (lf 35738221912093)) (lf 134706081079493) (lf 3195157)) (node (node (lf 99517145063557) (lf 8264916056523206393896) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115557171377) (lf 140746884644876) (lf 106115557171377) (lf 106115557171377)) (lf 110620845065368920025317422) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 9371810775139363586092) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 7305793436785970806798) (lf 1728707) (lf 1728707)) (lf 141303419363565)) (node (node (lf 1215997190170861574) (lf 1144021518340046878) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131404458745999) (lf 1062947927746248716) (lf 131404458745999) (lf 131404458745999)) (node (lf 123159329751244) (lf 140748226822176) (lf 123159329751244) (lf 123159329751244)) (lf 1693423836756623416)) (node (node (lf 10805780629) (lf 1035953271707844708) (lf 10805780629) (lf 10805780629)) (node (lf 1368215) (lf 1153057308252569680) (lf 1368215) (lf 1368215)) (node (lf 17114603679) (lf 130855172161606) (lf 17114603679) (lf 17114603679)) (lf 70926889394241)) (node (node (lf 10625612834976808796184) (lf 123159530176596) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021021) (lf 5460875833932270125068) (lf 139100906021021) (lf 139100906021021)) (lf 1925227) (lf 3457321))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 9297996778346138517550) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035941177349128326) (lf 87970862596116) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1007699)) (node (node (lf 14161207443) (lf 1080971124496269356) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544936) (lf 891811142442729492) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916693) (lf 8781541981979301953572) (lf 14295916693) (lf 14295916693)) (lf 8389615677)) (node (node (lf 12483543186) (lf 125354526933016) (lf 12483543186) (lf 12483543186)) (node (lf 16711622837) (lf 6051171642093026263048) (lf 16711622837) (lf 16711622837)) (lf 1843361) (lf 141304224686305)) (node (node (lf 8265006124671624773784) (lf 138555109113976) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592287) (lf 792721504742932492) (lf 4362592287) (lf 4362592287)) (lf 13429788193594314408036) (lf 3178813))) (node (node (node (lf 10134560903) (lf 13087604776) (lf 10134560903) (lf 10134560903)) (node (lf 4094009357) (lf 9298276011418640646208) (lf 4094009357) (lf 4094009357)) (node (lf 1695939) (lf 9445615752638705991700) (lf 1695939) (lf 1695939)) (lf 8389599349)) (node (node (lf 99516071190661) (lf 1116999922052169780) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538661720085) (lf 1466544) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134471) (lf 1071965574777389126) (lf 14430134471) (lf 14430134471)) (lf 1153060609606975676)) (node (node (lf 12684861589) (lf 139648446742556) (lf 12684861589) (lf 12684861589)) (node (lf 1548349) (lf 6936696422425988169736) (lf 1548349) (lf 1548349)) (lf 59930162520133) (lf 3227913)) (node (node (lf 88253503491431971867082756) (lf 8412670146501176623132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 7305757406889440149516) (lf 1581121) (lf 1581121)) (lf 9298240007368016167116) (lf 3457353))) (node (node (node (lf 756688309476966532) (lf 878300893584719896) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884109) (lf 882803942382665736) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 11812470816) (lf 5302181903) (lf 5302181903)) (lf 16980549813)) (node (node (lf 14429708439) (lf 963886881576763476) (lf 14429708439) (lf 14429708439)) (node (lf 9002839869819446395028) (lf 13288128563) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354475966616) (lf 7674737355146901635140) (lf 136354475966616) (lf 136354475966616)) (lf 2105473)) (node (node (lf 10805829775) (lf 123156845821996) (lf 10805829775) (lf 10805829775)) (node (lf 68723570810925) (lf 8707745983091911983112) (lf 68723570810925) (lf 68723570810925)) (lf 1099008066820260036) (lf 3408153)) (node (node (lf 125906229502117) (lf 9298023796645367906344) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288670369) (lf 81373390077966) (lf 106115288670369) (lf 106115288670369)) (lf 140203907735783) (lf 3293533))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 9150368781461153497132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595545776) (lf 7674584203072756809742) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9372026984762366017742)) (node (node (lf 147337511018500) (lf 1144021517937393688) (lf 147337511018500) (lf 147337511018500)) (node (lf 8707709976289488437388) (lf 12013600776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448463) (lf 8707745996286051516448) (lf 14027448463) (lf 14027448463)) (lf 1040503)) (node (node (lf 31338296188949) (lf 1135023667417153620) (lf 31338296188949) (lf 31338296188949)) (node (lf 1515699) (lf 1071965574978715718) (lf 1515699) (lf 1515699)) (node (lf 8389353557) (lf 114362363281476) (lf 8389353557) (lf 8389353557)) (lf 70927023808625)) (node (node (lf 1302671) (lf 102266661453876) (lf 1302671) (lf 1302671)) (node (lf 95509714830349899919622172) (lf 8707754990291166740488) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1099008066820014244) (lf 3178785))) (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 9150611975841031946284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276964839618) (lf 108861181181966) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132507191877809)) (node (node (lf 95668115988614) (lf 1080971124227833896) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071961176664227982) (lf 891811142040076302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 7231970443788607258660) (lf 5839167571) (lf 5839167571)) (lf 8389615675)) (node (node (lf 10805780617) (lf 1117019164512288870) (lf 10805780617) (lf 10805780617)) (node (lf 3825639449) (lf 17181335680) (lf 3825639449) (lf 3825639449)) (node (lf 139653010866334) (lf 130855843250256) (lf 139653010866334) (lf 139653010866334)) (lf 116061638510497148659564608)) (node (node (lf 88521357631641) (lf 125359358771296) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472877) (lf 78074720927756) (lf 139101174472877) (lf 139101174472877)) (lf 16040960235) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 828759099802173576) (lf 9150620984139798331438) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436399625) (lf 936845489449074708) (lf 5436399625) (lf 5436399625)) (lf 2007219)) (node (node (lf 46732801155093) (lf 1026927929101942830) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564863656) (lf 936847139521822752) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134704470204565) (lf 130852890460196) (lf 134704470204565) (lf 134704470204565)) (lf 8389500989)) (node (node (lf 33537319477261) (lf 98966515908636) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 78074452492296) (lf 16711622825) (lf 16711622825)) (lf 15101206689) (lf 9482770506747171700960)) (node (node (lf 303139) (lf 7822176177757792567324) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 8707583855704349605900) (lf 8523341871) (lf 8523341871)) (lf 139104127639781) (lf 3375425))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 9298185950421209350228) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513101) (lf 8707800032884510294036) (lf 15906513101) (lf 15906513101)) (lf 8389566549)) (node (node (lf 7822230220957885309074) (lf 1080971125435793466) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 12617932860) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255833) (lf 17181311104) (lf 15101255833) (lf 15101255833)) (lf 115457138711704186634747966)) (node (node (lf 846764701413179532) (lf 117659019165736) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 33539064504365) (lf 792723703497785352) (lf 33539064504365) (lf 33539064504365)) (lf 13134604257418382426148) (lf 3293453)) (node (node (lf 99517145063587) (lf 9150593952646429409308) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806492703664705568800) (lf 8707754992490189996044) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9298240007367613317292) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 8412526040109193527340) (lf 3154452519) (lf 3154452519)) (node (lf 9445602263833815416992) (lf 936845489046421518) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9372022478413690945710)) (node (node (lf 112711552966797) (lf 1008892084880957468) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468943) (lf 1153019920025387016) (lf 7449468943) (lf 7449468943)) (node (lf 1958095) (lf 8707755003485306273824) (lf 1958095) (lf 1958095)) (lf 2089207)) (node (node (lf 84122774184073) (lf 1135024766928781398) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023609) (lf 16577593424) (lf 2023609) (lf 2023609)) (node (lf 8389304349) (lf 130855037943876) (lf 8389304349) (lf 8389304349)) (lf 70927023743041)) (node (node (lf 1318945) (lf 105565599039546) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 8707800026287440527368) (lf 106115557187741) (lf 106115557187741)) (lf 131407143526599) (lf 3326241))) (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (node (lf 1333096278779019272) (lf 9372080991117006307372) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8412670172895966150788) (lf 129751902421006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1153054011731837136)) (node (node (lf 927837191354310790) (lf 878300894926897196) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 106114751783081) (lf 16577052686) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 7305793448880598712356) (lf 1744981) (lf 1744981)) (lf 16980598971)) (node (node (lf 12550660253) (lf 1135039060579942512) (lf 12550660253) (lf 12550660253)) (node (lf 8120705081) (lf 6051162634893771505672) (lf 8120705081) (lf 8120705081)) (node (lf 8657838161) (lf 9445804936808404729936) (lf 8657838161) (lf 8657838161)) (lf 141304359002305)) (node (node (lf 123708011454623) (lf 138553498501216) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971869) (lf 6936642381429482881036) (lf 139100905971869) (lf 139100905971869)) (lf 16846282987) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966965370924) (lf 8264979113515059462196) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876623) (lf 7231970434992514236436) (lf 876623) (lf 876623)) (lf 2056403)) (node (node (lf 83418980840616371656237074) (lf 1135014320159031342) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 417811) (lf 891811143516471332) (lf 417811) (lf 417811)) (node (lf 12618104419007622332438) (lf 891820490170613828) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139105067180221)) (node (node (lf 1946329101) (lf 117658213859356) (lf 1946329101) (lf 1946329101)) (node (lf 4228358203) (lf 6051198663690790535176) (lf 4228358203) (lf 4228358203)) (lf 106993846205060452603936802) (lf 9482761497348356702400)) (node (node (lf 15235063971) (lf 7822194192156302082076) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 90169349013516) (lf 17114341567) (lf 17114341567)) (lf 139104396091597) (lf 3547567))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 9372081028500401651824) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480269) (lf 130851816718356) (lf 15906480269) (lf 15906480269)) (lf 7852433461)) (node (node (lf 2080579607) (lf 1008913531800387648) (lf 2080579607) (lf 2080579607)) (node (lf 103915996881045) (lf 13153894451) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711852185) (lf 9445615774628938547260) (lf 16711852185) (lf 16711852185)) (lf 17249067259)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (node (lf 35738221977645) (lf 11812274184) (lf 35738221977645) (lf 35738221977645)) (lf 130307497681093) (lf 3260687)) (node (node (lf 99517413531813) (lf 9150666010240467468316) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691323553) (lf 8707800028486463782924) (lf 106115691323553) (lf 106115691323553)) (lf 69826572574767) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 8412580083304722071596) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 7231970431693979353102) (lf 811075) (lf 811075)) (lf 70926084202577)) (node (node (lf 112161730035853) (lf 954870333990141982) (lf 112161730035853) (lf 112161730035853)) (node (lf 131404458762415) (lf 936847138179645452) (lf 131404458762415) (lf 131404458762415)) (node (lf 7584096337) (lf 8781587015776552484896) (lf 7584096337) (lf 7584096337)) (lf 1693423836756623476)) (node (node (lf 10268893321) (lf 1117015865977405536) (lf 10268893321) (lf 10268893321)) (node (lf 1564839) (lf 1112518864292118608) (lf 1564839) (lf 1564839)) (node (lf 1567320846488993820) (lf 8781587036667273412678) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70926889590849)) (node (node (lf 35736342732825) (lf 136352327729216) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021045) (lf 130851011411976) (lf 139100906021045) (lf 139100906021045)) (lf 1108012517094375590) (lf 3326245))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 9297969756748374245422) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023044231) (lf 6936696429023057936404) (lf 127008023044231) (lf 127008023044231)) (lf 1153054011597390000)) (node (node (lf 1220755) (lf 1008913530458210348) (lf 1220755) (lf 1220755)) (node (lf 132503030833321) (lf 135801498402836) (lf 132503030833321) (lf 132503030833321)) (node (lf 7852433429) (lf 7674737337554715590692) (lf 7852433429) (lf 7852433429)) (lf 1144052860663447738)) (node (node (lf 10604478610) (lf 1144052856904466556) (lf 10604478610) (lf 10604478610)) (node (lf 12953526453) (lf 76974940848136) (lf 12953526453) (lf 12953526453)) (lf 1585337444088807456) (lf 141304224751857)) (node (node (lf 123708011454617) (lf 136355548954736) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808193998979228) (lf 8707529812508821061644) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 62129722662957) (lf 3359035))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 4764803079) (lf 4764803079)) (node (lf 4094009381) (lf 9150666030031676768320) (lf 4094009381) (lf 4094009381)) (node (lf 1695949) (lf 107762072190996) (lf 1695949) (lf 1695949)) (lf 1728691)) (node (node (lf 99516339626131) (lf 1008913530995081268) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 11006828580) (lf 1466515) (lf 1466515)) (node (lf 1761479) (lf 936857585956028486) (lf 1761479) (lf 1761479)) (lf 139104664527037)) (node (node (lf 10805813389) (lf 131951865233436) (lf 10805813389) (lf 10805813389)) (node (lf 16845873339) (lf 7305577260705321746440) (lf 16845873339) (lf 16845873339)) (lf 15504007331) (lf 3514795)) (node (node (lf 55528357437477) (lf 9297996768450533867548) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 11812306956) (lf 12819226783) (lf 12819226783)) (lf 139104127590573) (lf 3293509))) (node (node (node (lf 756688309476966532) (lf 16913031292) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915460010125) (lf 806225706286743560) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 90170691190816) (lf 7449747535) (lf 7449747535)) (lf 16712114357)) (node (node (lf 10671562903) (lf 1116999922857476160) (lf 10671562903) (lf 10671562903)) (node (lf 6936804533563976614036) (lf 1062957276212330564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1117015867253227672) (lf 129754989428796) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140204578824383)) (node (node (lf 88521357582479) (lf 102266124582956) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311917) (lf 7305793433487435923464) (lf 68723839311917) (lf 68723839311917)) (lf 134706081079461) (lf 3227925)) (node (node (lf 125906229469349) (lf 6641611585233067819048) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557105825) (lf 8781713105571002810380) (lf 106115557105825) (lf 106115557105825)) (lf 110621361578709332567638062) (lf 3195229)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 9150593961442522431532) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 107761669537806) (lf 1859779) (lf 1859779)) (lf 132507192107217)) (node (node (lf 1216014782356905990) (lf 878296496611885096) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 855780697969049742) (lf 1112518859728715788) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131955422773452) (lf 891809494249029668) (lf 131955422773452) (lf 131955422773452)) (lf 16712114361)) (node (node (lf 101715094446217) (lf 1080989267981631588) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023591) (lf 15839158380) (lf 2023591) (lf 2023591)) (node (lf 17114521759) (lf 140750776959046) (lf 17114521759) (lf 17114521759)) (lf 70926621089889)) (node (node (lf 10625756950164884652056) (lf 138552693194836) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138605) (lf 5903597691702104670220) (lf 106115557138605) (lf 106115557138605)) (lf 7449976939) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222793) (lf 8412580084404233699374) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035945575395639430) (lf 8707583860102396117012) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 111830139851395718072385586)) (node (node (lf 1728659) (lf 1116999921515298860) (lf 1728659) (lf 1728659)) (node (lf 8855301943827497320616) (lf 936847138716516372) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 117112149942421) (lf 114360215797796) (lf 117112149942421) (lf 117112149942421)) (lf 8658067565)) (node (node (lf 1286173) (lf 86871887822876) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 6936615357632695353352) (lf 12953526441) (lf 12953526441)) (lf 17248821457) (lf 141304224686273)) (node (node (lf 1008911880453079196) (lf 139654620758136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523358271) (lf 6936696424625011425292) (lf 8523358271) (lf 8523358271)) (lf 13429734148749317144620) (lf 3195197))) (node (node (node (lf 11208302727) (lf 13087637548) (lf 11208302727) (lf 11208302727)) (node (lf 7315365933) (lf 9372062987713613070400) (lf 7315365933) (lf 7315365933)) (node (lf 1925327) (lf 7674737328758622568468) (lf 1925327) (lf 1925327)) (lf 8121131109)) (node (node (lf 117110136316053) (lf 1135014320561684532) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325524299797) (lf 2023600) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101255893) (lf 13960085584) (lf 15101255893) (lf 15101255893)) (lf 1153060609606910140)) (node (node (lf 12684861581) (lf 123155906297886) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026805) (lf 7231844327605877866504) (lf 35738222026805) (lf 35738222026805)) (lf 55531981545509) (lf 3178765)) (node (node (lf 88255274378863047984037892) (lf 9150539909450900865052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567457) (lf 103363488743436) (lf 70922862567457) (lf 70922862567457)) (lf 9298240007368016167084) (lf 3162443))) (node (node (node (lf 92369178402950) (lf 954870333587488792) (lf 92369178402950) (lf 92369178402950)) (node (lf 1062952877965025444) (lf 891811141637423112) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449731087) (lf 1062946279820984352) (lf 7449731087) (lf 7449731087)) (lf 16443547861)) (node (node (lf 7895918115861830975622) (lf 1008922877850550356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 13289021510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 745555) (lf 108864805060676) (lf 745555) (lf 745555)) (lf 70927023841401)) (node (node (lf 12819112095) (lf 125355869110316) (lf 12819112095) (lf 12819112095)) (node (lf 68723570810909) (lf 8781532959386884407304) (lf 68723570810909) (lf 68723570810909)) (lf 1099008066820260004) (lf 3490073)) (node (node (lf 125906229436549) (lf 8486457129393218813992) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695665) (lf 792721504877150222) (lf 141300197695665) (lf 141300197695665)) (lf 132507192058031) (lf 3342685))))) (node (node (node (node (node (lf 155655) (lf 3375461) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 9371729710346070769708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545760) (lf 90169483231246) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8855513644349823500462)) (node (node (lf 147337511141389) (lf 878296495806578716) (lf 147337511141389) (lf 147337511141389)) (node (lf 1433647) (lf 16577003528) (lf 1433647) (lf 1433647)) (node (lf 1695943) (lf 8781532972581023940640) (lf 1695943) (lf 1695943)) (lf 974951)) (node (node (lf 10330428900450345598996) (lf 1144030866671910996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564857) (lf 1153030368271532102) (lf 1564857) (lf 1564857)) (node (lf 8389402709) (lf 8707800059272789360708) (lf 8389402709) (lf 8389402709)) (lf 70927023808609)) (node (node (lf 1564831) (lf 105565196386356) (lf 1564831) (lf 1564831)) (node (lf 95509714830349899516968988) (lf 8781541966586139164680) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1892455) (lf 3211553))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 9371972904725949218860) (lf 1384489) (lf 1384489)) (node (lf 954875284410613892) (lf 8707754993589701623822) (lf 954875284410613892) (lf 954875284410613892)) (lf 141303419347121)) (node (node (lf 113260302033030) (lf 1135014319756378152) (lf 113260302033030) (lf 113260302033030)) (node (lf 97318524526761) (lf 1112497969141694478) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 7305757420083579682852) (lf 14430150867) (lf 14430150867)) (lf 8523833403)) (node (node (lf 12416458905) (lf 1135033563021803622) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 1153051258992459884) (lf 8120639541) (lf 8120639541)) (node (lf 139653010800798) (lf 140751448047696) (lf 139653010800798) (lf 139653010800798)) (lf 141304359002361)) (node (node (lf 106113677910173) (lf 126458870415456) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472861) (lf 8707502790911056789516) (lf 139101174472861) (lf 139101174472861)) (lf 15906726115) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 828759099802157192) (lf 9298194936729743179822) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436383241) (lf 11812372500) (lf 5436383241) (lf 5436383241)) (lf 2056439)) (node (node (lf 46732801187861) (lf 1035935128356700206) (lf 46732801187861) (lf 46732801187861)) (node (lf 434227) (lf 12013797408) (lf 434227) (lf 434227)) (node (lf 1098995421161226388) (lf 140748495257636) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 114852675792889672658419772)) (node (node (lf 2214830093) (lf 102265050841116) (lf 2214830093) (lf 2214830093)) (node (lf 16711622809) (lf 8707502788712033533960) (lf 16711622809) (lf 16711622809)) (lf 17248821409) (lf 9482770506747171700928)) (node (node (lf 319523) (lf 8264898035527627112476) (lf 319523) (lf 319523)) (node (lf 12953575611) (lf 792723703766220812) (lf 12953575611) (lf 12953575611)) (lf 139104396091621) (lf 3408193))) (node (node (node (lf 13355901063) (lf 14228676692) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 9298185957018279116896) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027432077) (lf 8781587009179482718228) (lf 14027432077) (lf 14027432077)) (lf 8389566517)) (node (node (lf 7822230218758660702340) (lf 1116999922454822970) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 891820490371940420) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868569) (lf 7305793462074738245692) (lf 16711868569) (lf 16711868569)) (lf 14093889002893577470014)) (node (node (lf 1302559) (lf 123156577386536) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 7674584199774221926408) (lf 68723570860085) (lf 68723570860085)) (lf 13134568224772871192612) (lf 3326221)) (node (node (lf 125905424130211) (lf 9298167905236374257692) (lf 125905424130211) (lf 125905424130211)) (node (lf 11806492703664571351072) (lf 8781541968785162420236) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 1957999) (lf 3244369)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912548903) (lf 9297969755648862617644) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 11812323342) (lf 565315) (lf 565315)) (lf 1974385)) (node (node (lf 94568470126724) (lf 1080971123422527516) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318524477583) (lf 806234502648332300) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695887) (lf 8781541979780278698016) (lf 1695887) (lf 1695887)) (lf 2023655)) (node (node (lf 10268893333) (lf 1144031966183538774) (lf 10268893333) (lf 10268893333)) (node (lf 1564851) (lf 1062963868517138483) (lf 1564851) (lf 1564851)) (node (lf 1567305452923551772) (lf 140750642741316) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70927023611969)) (node (node (lf 53328528793629) (lf 123157785346106) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472891) (lf 8781587002582412951560) (lf 139101174472891) (lf 139101174472891)) (lf 131407143297191) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 1333096278779002888) (lf 6862999539014284247086) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1630279) (lf 130851414065166) (lf 1630279) (lf 1630279)) (lf 1153054011731837104)) (node (node (lf 1204243) (lf 878304193461829676) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 1071955127135223822) (lf 132503030849705) (lf 132503030849705)) (node (lf 5704933397) (lf 7674728330355460833316) (lf 5704933397) (lf 5704933397)) (lf 17114816747)) (node (node (lf 12550643859) (lf 1144046259834699888) (lf 12550643859) (lf 12550643859)) (node (lf 3825541145) (lf 792710509358055432) (lf 3825541145) (lf 3825541145)) (node (lf 6510223393) (lf 130857722298476) (lf 6510223393) (lf 6510223393)) (lf 141304358969537)) (node (node (lf 106113677893785) (lf 139653010145376) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905906333) (lf 7231790286609372577804) (lf 139100905906333) (lf 139100905906333)) (lf 1941613) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 1342130966965354530) (lf 9297996781644673400884) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745539) (lf 103364025614356) (lf 745539) (lf 745539)) (lf 2056371)) (node (node (lf 83418980840616371454885892) (lf 1144021519413788718) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482931) (lf 936847139790258212) (lf 1482931) (lf 1482931)) (node (lf 1540295949585793046) (lf 936856486444400708) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 141304224719085)) (node (node (lf 4093878293) (lf 123155772080156) (lf 4093878293) (lf 4093878293)) (node (lf 8254890043) (lf 792714907404632072) (lf 8254890043) (lf 8254890043)) (lf 15504023779) (lf 3162371)) (node (node (lf 1351717) (lf 8264952078723155656732) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 8781388846397831544844) (lf 12819325103) (lf 12819325103)) (lf 139104396091565) (lf 3195205))) (node (node (node (lf 2751668233) (lf 15436636262) (lf 2751668233) (lf 2751668233)) (node (lf 103915728511117) (lf 9372081032898448162936) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027648652) (lf 140747421515796) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16980582645)) (node (node (lf 5838675991) (lf 1026927930309902400) (lf 5838675991) (lf 5838675991)) (node (lf 134702859460773) (lf 13154803780) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711950489) (lf 108864268189756) (lf 16711950489) (lf 16711950489)) (lf 17249067247)) (node (node (lf 10805829775) (lf 139649252048936) (lf 10805829775) (lf 10805829775)) (node (lf 35738221977629) (lf 7231970428395444469768) (lf 35738221977629) (lf 35738221977629)) (lf 130307497681061) (lf 3293455)) (node (node (lf 95119098552453) (lf 9298239962830412316700) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744817) (lf 129751768203276) (lf 141300197744817) (lf 141300197744817)) (lf 69826438291503) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 11342766215) (lf 9150449846254446313516) (lf 11342766215) (lf 11342766215)) (node (lf 1614019) (lf 7305757407988951777294) (lf 1614019) (lf 1614019)) (lf 70926084186193)) (node (node (lf 918828892453707908) (lf 1026927928028200990) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131403519221903) (lf 12013633548) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513271053890756686) (lf 129753110380576) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 13872528070710259515448)) (node (node (lf 88520954912905) (lf 1135030264486920288) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564823) (lf 1071971072536854608) (lf 1564823) (lf 1564823)) (node (lf 17114603735) (lf 9445669823322025230406) (lf 17114603735) (lf 17114603735)) (lf 70926889525345)) (node (node (lf 53330676293661) (lf 138551351017536) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399599773) (lf 140746616209416) (lf 103916399599773) (lf 103916399599773)) (lf 1108016365720617126) (lf 3375401))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222821) (lf 7084387489496965791790) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035945575865442498) (lf 7231844334202947633172) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 958563)) (node (node (lf 14161191059) (lf 1026927928967725100) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 846775146168942612) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135043605) (lf 108862657576996) (lf 64327135043605) (lf 64327135043605)) (lf 2072701)) (node (node (lf 12483543196) (lf 85772107743256) (lf 12483543196) (lf 12483543196)) (node (lf 12416622761) (lf 8707493781512778776584) (lf 12416622761) (lf 12416622761)) (lf 1843409) (lf 141304224751841)) (node (node (lf 864779649745649816) (lf 138554572243056) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592315) (lf 9445399575458545303564) (lf 4362592315) (lf 4362592315)) (lf 68727060930605) (lf 3391803))) (node (node (node (lf 4764852231) (lf 13087506460) (lf 4764852231) (lf 4764852231)) (node (lf 3020201997) (lf 9298239982621621616704) (lf 3020201997) (lf 3020201997)) (node (lf 1679555) (lf 8707745989688981749780) (lf 1679555) (lf 1679555)) (lf 9224480056518695862450)) (node (node (lf 99516339658901) (lf 1026927929504596020) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 16577232932) (lf 1482805) (lf 1482805)) (node (lf 1761431) (lf 13288996934) (lf 1761431) (lf 1761431)) (lf 1153060609606975724)) (node (node (lf 12684894365) (lf 136349911810076) (lf 12684894365) (lf 12684894365)) (node (lf 16845889723) (lf 81372987424776) (lf 16845889723) (lf 16845889723)) (lf 8634112179769926238370) (lf 3547567)) (node (node (lf 55528894308389) (lf 9298023790048298139676) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 1062946278478807052) (lf 17114325167) (lf 17114325167)) (lf 130307497500845) (lf 3342661))) (node (node (node (lf 83572078723204) (lf 17047249022) (lf 83572078723204) (lf 83572078723204)) (node (lf 130304812884133) (lf 806234502379896840) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465167) (lf 8707601881097975398432) (lf 5436465167) (lf 5436465167)) (lf 16980549861)) (node (node (lf 10671546515) (lf 1135014321366990912) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 936857586157355078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136353804877976) (lf 130854501072956) (lf 136353804877976) (lf 136353804877976)) (lf 17114718399)) (node (node (lf 10805829783) (lf 105564659515436) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311901) (lf 7674728314962298044424) (lf 68723839311901) (lf 68723839311901)) (lf 130307497435301) (lf 3277077)) (node (node (lf 125905424130181) (lf 9150368779262130241576) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197728433) (lf 9445795892225754628108) (lf 141300197728433) (lf 141300197728433)) (lf 110621361574202983892762670) (lf 3244381)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 9298167914032467279916) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 8707745986390446866446) (lf 1613893) (lf 1613893)) (lf 132507192107185)) (node (node (lf 1216014783430647814) (lf 954870334661230632) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1071961176731410598) (lf 1153057303689166860) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1080987069898670284) (lf 936845490522816548) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17249018041)) (node (node (lf 10268876937) (lf 1135032463510175844) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361316282518) (lf 16577822828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 17114456223) (lf 8781713137456840015942) (lf 17114456223) (lf 17114456223)) (lf 70926621089857)) (node (node (lf 87046201075363972919820312) (lf 123159664394326) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557138589) (lf 6051171644292049518604) (lf 106115557138589) (lf 106115557138589)) (lf 893035) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 828759099802173604) (lf 9298023799943902789678) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486466157489704943750) (lf 792723704303091732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023669)) (node (node (lf 1220629) (lf 1135014320024813612) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328744) (lf 1112503467102568468) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16443416773) (lf 8781587017975575740452) (lf 16443416773) (lf 16443416773)) (lf 70926889492541)) (node (node (lf 18143888187405) (lf 92369446043676) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 7231763262812585050120) (lf 12953526425) (lf 12953526425)) (lf 15101206689) (lf 141304224555201)) (node (node (lf 1008911880453079192) (lf 139654889193596) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 7231844329804901122060) (lf 4228341791) (lf 4228341791)) (lf 13429788193594314407980) (lf 3277117))) (node (node (node (lf 13355786375) (lf 13087653934) (lf 13355786375) (lf 13355786375)) (node (lf 7315234829) (lf 9372081002112122585152) (lf 7315234829) (lf 7315234829)) (node (lf 1925315) (lf 108861583835156) (lf 1925315) (lf 1925315)) (lf 8121131093)) (node (node (lf 117110136348821) (lf 1144021519816441908) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 882808893070671932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868629) (lf 1071971072335528016) (lf 16711868629) (lf 16711868629)) (lf 1139548161054703804)) (node (node (lf 103914654638229) (lf 138549069316126) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026797) (lf 7674566185375712411656) (lf 35738222026797) (lf 35738222026797)) (lf 64328745918533) (lf 3195149)) (node (node (lf 88255274414894044026257412) (lf 9298113862040845713436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568160) (lf 107761535320076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8855504637150434525356) (lf 3195211))) (node (node (node (lf 92369178402948) (lf 1026927927625547800) (lf 92369178402948) (lf 92369178402948)) (node (lf 1062946280693858444) (lf 891787500996575240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 1071953479075741728) (lf 14027448519) (lf 14027448519)) (lf 16443547829)) (node (node (lf 1253401) (lf 1026937276360065108) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 13288529990) (lf 516153) (lf 516153)) (node (lf 1007707) (lf 8707755023276515573828) (lf 1007707) (lf 1007707)) (lf 70927023841393)) (node (node (lf 10671546511) (lf 131952938975276) (lf 10671546511) (lf 10671546511)) (node (lf 68723570745373) (lf 9445615746041636225032) (lf 68723570745373) (lf 68723570745373)) (lf 1062975421309026468) (lf 3522841)) (node (node (lf 6641602578041397330052) (lf 8486511172588747358248) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695649) (lf 6936696425724523053070) (lf 141300197695649) (lf 141300197695649)) (lf 140203907735727) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p26544 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c750c117007e01da74fc48908c13a7611e823502e205b418f4e9b890e374274cc28f063d207e3ff881e83a307440644e97852e181a74ac3fb1d1d3a4e02582029d1f016c7474e9187da0a541614e8f80ba0c7a746c01900e901fe3f2875f010501f603e801100fd209e36285108f5b14e43a54209860618f441387ac8403082400a82008533018c14c80a89b4f19dc36f417f82fe0c7a3fdc7fb0b811ece18187cd0f651fd66d387f49d17105c23184269c930614724475f90821d7a744c53709313a1e20b804f085133b635e8cec903b23b447c870711e91fe63fc881d0fa53a160b780a69d071b142df4317862e04aa740c64b0b5a16543064e7f88ce127a73ec5310a2139ee16b80e69cf306f40dc833f080939de0228159016a03a273ac01b040539ce09d8019014d39c635681389cdf39043f24813902621043f2477390821dca18bc317080539b63b1878b034520be0678775905e1dd2400c83510011fbe41b87ee86b30b441ac4e6b868e0c7a71fc6ef1c7d1e363e1878c9cd316b42d586569ccf0a1c1264e65882e010c2144e63830a02aa730c02108c1397e37b85269cbb188472dc6ef0c11396605a81389caf1ab41ac4e55883a195a729c03d012139460aa81348f7b21043de4e4f867e100a726c2e901cd392e3ce88109c93029c00c81349c8f05540484e4580260242721c185014d1efe40e87be8ecf1f0c3b3478b903a1e2a720c8410fe9386e2a08e1a9c7f14e42934e3d8292144271bc0291c6d38ee02c80a69c7300a40424e37889a385271ac6910d1a14a2719c4551c631a4434685209c5f0c4432985929c5b1a3434f8d969c571354714c1730a45389e16b82049c4b11540534e2384be021a710c1850a4d387e31186089c3b13542904e1b8dde149a365c6cb0da2195a70cc29d0c19385e34f84f89c2b381c0424e138236384626080e29c1f1b1413381510b7e38366a380868ff7205c3fd4e0b87e20ffc18f4e0985aa0b4c0124e079a8e16fa702c0131c0711b404b4e01806204fc0414dff82ea05e418f4dfd841e34d240bc7ff102d37ee23580969bf3013c2154df7808610aa6fac345048937ce16780d706720be26a2c1c51a891f863f084529b7b1d9c3e187ea8eb720bc3ad484b9b7a212a6f8c76b1bdf21044094ded851a338a6f5c3cd0e62102a1a8c2c906a12136426884a8f9f21043e74de98ece1f0c3eb4de7823e01da6f2c0c518dd378e06282e08f6b21343da469b8d061a6a6f0c3d50539377e66e8cd71bbb110466847c7843216521efc7c707bd37561e48dd49bb7031462a4dd981e212942664dd79b560b826eac215055a0a726e9c12500ed364e3458d929b5b0b1c3308dac9ba313542914dcf8cee171c36b4dad8d060c9c6d64dcd823603826e5c68b068a364a6e4c3d70c0d371e18a83070489371619e83cd057210126e1c315047d1a8634583450d41350e34586a08fdb1a0c32f8d430d3236f43f64dbf9b7e080a3d4c151189d1d5e3ab87a885c30b1c17047558eaa04226e0c2cf07420cd433d82f88f571a3c3d54dbf8b8e1b726dec84d106136de19886831b6d1e6e412879a9b77173c36e4db98f9220d641b8834907719dc36d47558eaa20ea17ec2cf05f936de11686991b6b1e6c41288389b670b3c19a82f89b63173c1404daf86621a0c163866103a636b634c82df1b571e944194da9833a1d7c6d3c8410f0d369633b85c70af6192c36b4da38cf61b6a6d0c6a90db51f2e3ab87ca987b097c61e4d9f8a9e15ea407c825101d367634586710f560c243504d9b8d1619d419d86a09b3336043bc477b8f4a1dea6cbc309060e1be432585928f57153c2ca47a5908e1e923acc7590f560c0a3ccc8370f312036426880c9b2b01bc5ab4d938cde1a82411c82510453646327831e9b1f19fc17d4d8d8f8a0f7a6c5c44114f91df635486d704e21b6a3aac7550ef93626168868d0d62195a17bc2cf05ed0bee16782fa9b0f047c03d4d8584ae09645eb4bc79946097c5e34d8384be167c2df4d81909a1fb2151c6a90df10a86150831505451dde40e877694d705c40b681390dc30b441ac8647063d0bd616782f48dbb1b8432086dc94d319dc36f864b0af9161633c86de8aff1a3c10e85550b2510362bf86430b09102620683070811295652a8a690e0629aa6bfc1731afb02d409a4d7b809202426bcc67d0af535de1a182449aeb011404843ef87fa0fbc18f4d7389aa10e213cc27908da011c0494d71902a1f4641787d09adf0cf41228d6d862a1012267c689099d34fe0248d3e8877106421d4d6b809211ac0494d69867a0d0c0df424784d6024a120c2410612091a6b3c2210a9e164a3cec83f0f3935963b187a1903a1fe23a9c7530f41358e2d284609ac318a424f47938ffe1e4a3cfc8410f3d357e04f8d499a921e7a6a2c0331a8a0212413c847104d1f6641f87d89abb167c2de4d5b86061e8c42687aa9ab308e403c4d57820606726aac79d107e1d726a9c057013d3546241849c9a9f11341254d4d8eba1da641f87689a97044418f4d4990821daa6a3c8170ffe1d926a2c1dd0f231d84251c82f0f21128625084550945350e25284ca8c1712343054d418d1e086418f41f7892202b20f3c1e703ee009269fc46b085134f61dd819307c934ee11085989a73152c2b24d3786420d741f04d358a96162234ac6830d29) (q (ReplayFast.packedGroup 6 0x3f16008801b040d0a6e14d817901553f0e33086989f831a9c1a84fbf83660e7c2034fbd80ca122c0544fbb8cca0cac1b88de29f73017c21c84e500ed3ede64b86bd19353ed639483d70bfe0a8a7d9c4631cc93ec61d68df29f5f16942f04fad80663eae13280849f531bbc3054fa784d6025a7d2c05701393e760aa8f9c848f011c123479b8f361e9a7b4cf691af913160bd81be897b131425e4fa382b235f27d0c0291f3f051c0414113824e044c18f4f9d82e606e276bc48d1dad3de63cf875f0b3e097c04280051ef204e27cdc1531afd3c5e2f285df0d563c5a77cc257038a3be2742c48f1d093d4e2478f529f3305cc0de4d4d9a9a3bd27cbc40105893e560ac8d7a8ee31dc43f54f9382aa35ea3cac79510313e4637785249a8b095c6a24f8f900604ea0eec1c503b93e360148f8b8b7a351e6a380849f1305ec70d4ee982f63ba27c3c7691efd389e2ac8e269f0b16943044f83830a35f27c0c4c101cd06260c480a6807700ec2b084229eff015c23d809c9efb136421c44538b3e114a7bdc59f04953de61a5824e9e5304e479481349eef017c7bac41910493dce005824a9ee31af429885149edf0c9c34b4f6d851a354a7b5c4d50b2610fa1e9c6b107a61be27b4c3d102713d9e1468d5f1d753d964cf8431134d38ee24781851c753d8e13980929ec301a42c984369ebf16ac7484f5d88d6105c7a9c185014e02ac230801905263d4c09d456d8ada15cc32b4f5b9d7635246a94f59903e1dba094c043082e11a42138ee708c104560948115063d3a660538e9901513d5e19c82f89d330f5474c4f5588c204e47a9c6b306b13d460f5802483a307443a74e4d82423932793c491014d060e2348f2682ff060c0bf4f4f9e3211827a6cd3702753d2e69b85289e9301342348ede9e8f04747474f45803608127a1c7590f2e08b27a0ce691d91043e090810f063d3c9620c8f249e7f059c04e4f3d833a3cee3c5876c9b0f00fc6c34f39808201da79bc10d063d3cd6034831e9e670f441ac4f3189a212aa797c09d1a9a020a796c0af02753cae2d28ec89e530f444014f278aee3baa792c5a51d3d3c8e236827301293c866f48ea88eef1ddc3b14f1f82f6123c71d4f1d89220a646ff8e3a9e37124472e4f198b523c5e2d386569e2b0384071868105ed3c4e0b981349e23095c75dc5a1038a3aea787c41708d21182708c04d1c213a1e2348e869e1b134c05b84aa9d27007c1014e878aee3a1a075ce9305f10396075801301c93c2e1e788029dd716941368eea9c2701347094f099a9a354a783c6cf0cad211e3b2875d0ea61da44234f058012027a781c4690aee3992780c0431dff049476c4e4984da392277ec76b0ebe021a77cc74f1df13bee1398d6a9df31d740444ef78a9e164a6a7cd4f1bf93bd623e828d1bf93bce22a845d0bbd3bc66aa824a9ddf37fc05380ab00c20a4c18f4eed814e018418f4eeb8c3e177a774c48f0a4d3b9e2d485a71d2312e425f86569c93010430f8239057e3a4416282911c92352e0918d4a8faf1f5c772c76701053b8e26c80fc9dc3010c76fc4c1084d3b7633c86da9db7011c135808e9ae300e46b84ed980be01da76bc6ef0a4103e607b80f900493b563b4809c9da7183c11382c29da335241254ecf8cfa131a766c01900ed3b2e0e2824a9d9312342304ec78cfa15f2762c05f00493b0e27084389d83135421b4ebf824a01f26b8c5bd1ae23aa2725ce4b0b7935ee2358d7a9d7b10040df4ebb851a092a75cc4c908653ade14380ac9d6b072c01244bd897a195a759c4010c460b0a758c14d00620222757c5bf1d5b11442884dd982a63762755c5710af2195a754c4b308453a9e338854f0af93a5637787488223044469a4e8187da3a5272fc0290105397614b80a89caf014c04e4e499d2a01d208cc10b02320c7a717c4890871386e14b8491015537f6029809e9bf3122c03280ac9bb302d40714d978002027a6b9c5271a6f1ac41e983589a6b08d411e831e90a7122c03280a6908f027c004824a908b191c7404841891a397241fc48d1c3520de2468e5e905b1a246ec482b8d0e37f2414c68d1b2d20962438d7290171a1c69a458b8d0e162a2c4c6870b11108e207842289971a2426546978d061a5a34cc6830d31133634484cc8dcf1a1437346e98d0a1ba2372c6850dc910ce208843285bf0b1c16f42e3858e0b8a404c3b71a6d200e1688e568f9b123c724477f8f9a1dfa3eec8370fb91d4641b87508f8720dc40447958f861e523b8c7c30ee1114e4208452801f2104007478f90821e3a3f8c8030fe12016412880a8fb720943ed47ff908e21123dbc8470f6d15363ff854c8fbf1ffc42947c18ffe1f023d7c83f0f5d1d3e41f874e8c7b20b431e47dd905218f23d8c82b0c791536402854c88a71f7c22947af8fba114a181c7b106051d463d78302801f1d44007474f8e9e003a6a9c47b1aa537de20b8df68f8f1a3c3e342a38d1a0a8a6e2c4171bf11cc63988dc49acf1a3c6b3443f883210fa21bc419086d1be634686f88957106c2554427882e109a17cc2cf05f1165634785949a771a3c69d45998d1e16622c8c68f0b21164e34785928b2f1a3c2cb443d883210f221cc4190871155e20e8556884b105c212442d882e10b2215c417085510a620b84288533124414c46498c9238ba752c7351b9534fe20b8d3e9d47) (ReplayFast.packedGroup 6 0x1b92850c84d0dcd1ffe3ff88328beb11f42fa4fab806a3eac6f4803a8f231e440ef46a78d4e1b9a84fc3370cfe07d417d509d8796101a6a7c75d0ed21d943a98d4ea1370cec17c5099867619d417b47bf8f7e1d8a84bc287058542566a68e5ea1271a0406f8db2a123189c36985e0a11f204c2df508d84be0222845c86b00490c5e19f81af062d38960b781551ca2024400c8e249bcf00fc6f3508987461022843c147010d421602082e5047607fa841c2531d7542062969054a0ff14c46ab507d80ca009283dc4d90b1e0c7a6bac1591ae941e62978496a0ef011c13a8092a0eb117c3064d578286355a839c53f09350bd619c82f49d83121c76045f58bea027a838c2971f7941be08f807c99d72f8412d8cea89f7131c27d4e75802239d22fac76f103e17d2836c01b0afe10ea835c05f087541a62a78590a0cf095c7888d551d61419632586f8a0c705c40db416182c209bc0475061817205b409a505f85da07fa82ec15b1f05416e6b28086a0b315d42b78656a0af123c05350559fb23f42319c3f907ea18ca829c6c50b3a381a828c2c9077e1eca827c4750c26125a730c3551cc14136236827b0129412e2338246a04b14dc8125049807a40e2823c14501113b963ea88170b7519462a184a08a23144477287fc8c871944321904708c6131a823c6510c86153c21484c68957136c255504582f6214a821c0651ee941061f982bca07f1b4c2ee503d87e608dc1625003a006021a81dc4671ca53cd60338f34a07311ac21350378636091281ac185027540ce41e8698a063348c2208d18a05f0124216502d803e0054073502b845236d434c44f189aa13c274fc4191d3d40a6032848b0871409e19f84069cc3398409c4f4580223d12812c4810935408e6d582e29e6704e47998134a043007c102501f926e2514062894aa03b0984044501b929610844a850198cbe1a5a651c6790dad2f5e6038c1d0ac230b2509c25f04b633d2508cca317ad28265048a19141e0d745094a09941228441b38a0a94130d8c1b88a08a02f2c342208b00999703746655015806a0212809c477013d4046542844715dd332e34082fa9947332c1308ca2a01f2f342b08beea01b014c04d4fe788ee0282424c6611edd1d5e3ab88489f4b1a3c34686049cbb012c0704d7f9d1e01ea446c013002203f224cc4830c421262412cfa51962118c65e888d18ea14bc4128d7f0fca397424b4d7f9f4a32c46bf8fe6904b3e946588463197a35fc4128469198611ac5e6845908aa183c30b8613198e331465086ef0a4e18240b38287052e301c12f84771dfa0282446cfa51962118c65e888d0a5a331c412845502e6148c26a8cb7194211145b481251d79401e0b9883e911b3e94658846b179a3e6c6218fd1200e22342348cc30ec61e846bf85110d8a402e0ab8ca8a00f3e94658846b179a3e6c6218fd10ebe1f942348cc308c632f422584970c2e184c0b9900b198d22364128d7f111a3e94658846b179a3e6c6218fd10ec61e842348cc30a221af466381731f4a32c42318cbd08d2330c2358bcd1f36310c7e8875d200e402e41f8cc4a00f167423a87ae9ff316743098e0e9aff3e94658846b1afe2f3276ac0531daa1d72412cfa5196211ac5e688251aff04f40a68ff91afe310a802c5bd1fb715642154e1f8dde387a412cfa5196211a4661846b179a20947e5cfdb0fc920964128539198d20962958fa5196211a46618463197a115c30b849708ee11cc6038cb71f9620927f3c469198611ac5e68fdb8ebe388a7d2cff3197a14dc7ed8c75201614c466384551f4a3f9c60381850a4e148c37784d5198a11e465b4fa59fe632f47ed8c75201614c466390070a0240143ae876908ca330c20787af1f4a16743778cc49fcf11ec23e8fe6a0173fcc65e9007083e119420684211349401e7f98cbd08ca330c2338bcd006a40143b087d10846401c29b900b0d7a16cc2818cc7194218ac4d4500b9fe632f42338bcd1fb631d40a390050ec61e8429b85150a62331c650862b094140260b385229f4b1154293852102ce061426a8c071f4a32da803cff3197a119c5e68fdb18ea051c80287630f42103c01a87610fa2108c3ae84651986115c28785130a5614c435b86c50b62331c65487af200e331437786210e920fdc650500788fa11e46038cb700ca20927e7c14d1f9d40167f98cbd08ce2f3401a84651fd6330a7edcff3197a14fc22a8fdb16d2110c7158cb69fb72b5c5698fdb1941400e6b2850e9fcf33147f38cb6a003110465b4fff823e00fc76c4ffd84a6023a7fdc5391fcd39762398cb708ee301c0328475198a115472e8ca09ff3051c5e6846b08ce32c47fbccbd1fe7111c2208ff29feb014c7f9ccb71fe33ddc5b44d7f9afe31d27f6cfed0fc93fbe26f8438895702f42554fed8ebe3fae12f80849fd30f5414f4fe789aa3b5a7f2c0351f3d3d4e0c28f53003a029a7f1c03d1ec53f86242849a9fbf0d0c1214e079c0e02227eec3f505813f6e29f812500fa128415c8e9d037d1fe63fc85129fb336f424b4fd7823a0b9e17380e09fab1d943b78085000202727e9c59f049d3f46018814d01053f3e7cd8c429f9b00d40414fcb80b201945b48445196d3d8e2368f628ef70b8c3bd81089f93366c0ff45e58cba1a522eec5dd08b217927e3c06f1b6d086e0128e0904360c7a355c6ab08c1))) (q (q (ReplayFast.packedGroup 6 0x402a6aed1c522be183c20080350a8e04940e08ebd00fa04f40448765102e3a742b08d5c9d3b08e456b8e9ca2bf049420091d7006a01f42a391d503823af409e80890eca1e4c8af51d98ac240048d1515f844e00d48af8e9d95a63a728ebc2391d7d4756345868d0e95473e30990529047208c3d851c99a4a353471c51c5a39247148e74d47806a351a8e9c4890e9a1d2434f86f120f73cd421c907b0875472e8e581c0a39f097c8e751d19e6a3dd28e7c54922922e2c71c80530a8e1d743b490071a4a11f48e6d1b70139472e07a81bca393471461485498c5615228e2c25f238a401c01a84471e0a2e528e3c37112e53c161468f04a38b111c5a251c38b3a184c2df51c18b3a184c2de45f78dc617da8dfc47d237b0a34423c847010946ee2ac85c08a9315242504f0588ee02143b2875d0ea61da47828f7aa37309a4162505382a2414a8dbc1671d35141628287ae8bef161c2fb5097844e425a04dc28702ce026a8dac45b08ae127a8a5c1471cfb1af473e46858d0a1a1c2f84f8b85da452a2a6c1c90a993c76309859d1f15048e02c81231e3946ce16b8200a3630a1c8b451a1a34233728d7c3c7235b0e3c40151ab829a46a635e8e069c9b012c72651a784fe25f28d2c41d039a00928d1c56119793e4629c8f90911b135c44651a1888e2db47bb844119ad394623a8e50a33f11042238b82a33b0cd418f4fe980ca122c21d8fbd04423fa28cdc4c305e6039a728c59d0be53896712801302de39428ccc6910d1a14928cbc15f05da03928cace0b0375180e301852485471cb415141238082048c8935193879210128c8c4b311fd463e34584f8a31b167423c87aea31312ec8c4518b8b1e10fa8c4c0b71e613b5e29c8ed6a30f134476b4eaf82923aba8c2c6f30d69460e00f8206a303056472c4839901e20e2421d0ad1085201e69c880b101a201a8bfc15d011d397608e8e5ca2fb0dc46d5517b8f3e3dea8bcc0b9004945de6da8696a2eb0b3c16982048f5b1bbc3d65173859e0b4c32286530af608128b8c23b04660c7a8b7c34b04a145b60ad8138a2d703d418f4e5d85d239728b4c59f04b23b2a8b3c61319c5459630b8ce4a2c70f3c14f5151808208ec8a85161803e07fa8a0c48b228139ce24781851ce5457e2b081dca2bb11045f1515b8ac221b28acc7950b811fd60d187f50a29455e00580cea2ab0b940ff5153817204ea8a8c2e903fd453e40b85c0a29b02d40ac80e2a29702d40ad8e5c9fd3214c7f48fbca29334442218b8aa28f14c41ee81a09ea307f47a84e9380263a4a8a2c2cf05a6081a777c23705d208020c4c06103113a661fa83b48637012c18d82011f8a081c118823702f20b4c6ff431b859e0ba4777831b00c63a628a1c293015505d6032885302ea3a628a0c68f0d22019421f513f82de04da61ac151029a30d289ec257196d05e61498179014944ee2598c42a273053461d51378d1e10fa880c455220144d612d8b72a267095c63a513184ae32f2897d0431a2144b611b911aa257108428a512985aa0b4409c40f781ee03d472e4e43891e390a893c23b00e9449605a815b00960bb407451239fb2020a890c48f223f05ec055511d802e008c0ff511b85ca080288cc0b5027502b60c2848f0159445e22a845d0bc544561e38802a22719fc17b4eed81f610fa6ffcdff1dd94446032848b087503ee34880fb063d443e1d8812d0769443615f82c1067a090a885c6770b0144262ac91078d6e1772882c2ed0401414e13390528ef70c943bd4ef980663be27b5c4871ed53d762478f5c9b570c9c6d544f18a6e13c2823c029208d3f5e01f8fd69f7f0cd47df454d882a1532754c0391d5143a623690e8a1b3118c86c50b3864e42ca353c3c10d4d3f0e1938fc29f830f047e0429b89220a6a76fc04d1dbd424e1cf9092a1630e848585039809240e2817c46b205d332e19c8cca9f6319ec7d851038ce21a82880c45d0bc10b2e16482cb21ff168412749bf937a266438a89be81d703ac10050fd80be356287dc4811ac143e6240853f1ac143de146809e85cf04841735063807e3a8408b815302223a048314dc99b921812854c041215141b620c80b520da0092166c2cd058e00c40a680ce82330464173505f8096417a790c0351e423f4287ac52d092d43ce16582c70066077a417c82f0ec143c62358246a1df14bc2874dfb809237ea876c1030191352e0ab835302e204ca088cd4b00ee044403c4d4b80ba016c6a58d3500f943ae0b98157026943a613d8092a1cf1194314849c9ab301046ac50e58c4a432275cc5871d72148a871c11500f5438683c8dbd210d374e02c8dd2a1bf121c2304d6188ca358286ec0d30049395620d8e54a1b705647c150d988fe12726a8c6251aa1435e2ac8424a1ab109c0088f74a1a7010c21350d1826e433e09d80b502c9433626a84f2a197120424f50c98a8a1282863c48120e543161cc8f0a9b5742cc6d588489d6b10640348eb4a187135c29150c18cd60b8285ec663217942fe34080dd1ead42f62dc86a506d61b1a85dc333203142e62a2849e9c1b38342e04d559aaa3dea7b7c3e10cc23dba85bc20d045142d633382e0a167198416f50b1866a42be33d82f6a15b1ed41a850ab84b22f12854c23904052f465fb825917a1429e1e786088efb19bc3be4f6f9b723dba852c4771dab3b5472f50a3909a) (ReplayFast.packedGroup 6 0x17842b98ee71e32109c0098f30a46705940198e3b028e020c3b2875316e60984902834b2465273e16d89cea47348e491dce3b166948e671d8b9304ca2d84309847921c148de1a5813aa46b485c2229228a467061409b45338a66185424b5231888a3412917c46d04e648b6049922b8022390a914cd05085e38ec8a452279c762e2a81ac34b2069489616d894505ea24da911c0b522d948860e2859d102e1e4c3a985c103be0d9c902521f88ce35d290ec6bf23d9486e71d8b60a433119c81251df8d7a477a90bce3b16f148561988228a4271b1428a52118cf60bf26e9c0431ba5483e20b80431c114076019901ca41b010c088520b8a66125a904cbdf04ca32c2903c8ad03ae22da0a0c03702820b6c0645205838a43fa901c2db03bd1e460a582db0f2202228e0c813238140068008cbca403110468d51ff891e0622885c41d08ae117c2f0910b0bbd47f60208eb097b709545ed51fb8fa2108a8aed15d17d547e612b825b19510fee0b783faa3ef095c56c4ebd84e23af28fac0b501cd2e461388627172147ce09d813502ae0d6275ec6271d7947c64129024a20f097c883438f871e04e26c8c6471b213f667ec80849957097c655513da262110489e51ef80a235628f6c3dd070947ae1188e92a3d30ea40734cab84b632aa118c23704620c7a1c6c38d0275086e10d821f063d47961848307054929ae5358134a3b3119481251cd8fba208430c51c9828e05445ff51bf8a5a1b0489550cd8a7643328d5c181063d2a9e5528aa70cad468e138903e9e0b16847824dd18a6e11fc6e8519d850e3b2a8afc6c10a2944b60a980e09957095c65551219006177288fc11f1f15441e12b8cb8a15b047c070509784ae31da83dd1072255414e11c906ea057059c88c500d80be361a7a3c03f00f23d1c03e4ff1830e20da78fc3cd0c11392e1488e4a9e3b056c6be4f05806a46fa75ec3f705893ac616782d303fd3a8e0b38f7e9cc718ac3284e4b852a0c7a6f4c1bb16c1379609c80bd0cad1e5e35290ad0f2d35e629b84a09abb112c8a54d47859e4672660c491052e398a615c04b05da3af482f801f039a35e40744c058ab239d25ebc3f705792e461fb82c0971314e474d4a239446345c2218b90944711042238b88898b2c242208afc87f7055c0db41bb8376131424283fb223d180e8228d1a87f706ec30184c50a8a128415582af07f5180e12f81bb098a121488f85af083e10342a284a11fc20aac301897c898b06ec78f84c5037641148a444c583763c7c2238441208a2e0a0f0c269225905ee89082930a7605ec8cc8e8500c6123c0f044a3866240aa1fdce8502f614ec24791210022006c0319199052607fc16781e1822637fc1fd84c4837706ec87284a323ae06ec2a284a10c1e078412f8d5d006a103c5cb8d33186238e42ce905308fa1d943ae8cf90f5e205c13485bf0a0625ea251c1e11aba34cc0dd85450942183c12f8d5d03c2128a4d8cb9708863472251c4a3102b158466345c39d6237a4754451382e63a6a0f0c1e123ae06ec2a284a10c4a183c12f80350b862e542ce91ab0a25170e12f8e390eca205c35e81bb0a8a12843078d8283c306ec2a284a10c4a183c12f81e087bf1e941ef45139f362d5a0f0c6bd0a2616740f08d470b85180e2b088248a271af48af44a38b3a351c2de41e18ac233120ddcd5d1446349c51181e123ae2e2c25181e11446475c2cf914904be00d46148b0d1612014c71c87650eba1d843b188170eb61e845eb8603044e01c407f86bd0b82108429d88150896144c09e8173037520563b491cd2291180e2518a2303c2475c12f8c291c721d8c3d08765102e1d74029859f1362183c30186bd0b82108440a4bd789120fb41fd907a902b2f5c289844b10292f5e0a88cf29687366c10248158ed2452404e8167102a1452301ce390eba1da48eb914907ea09a415e8287201a14ec76084d502ce180a511c1e11aba111c51191d7172d288e12f80350c2e02143b2881713631af46c1493b84d20af20f0c1e12346097c6ae8d271a8e1af42cf85c083c3097c6ae85af083e1104223840d03c247645c18d1d024a185c4be807d056a26c20f0c25f006a02143b087d10eca1e4c40b85af083e10342238d5d1fe2158401d8a23024a3a8c4be807d12760ad411389b103c2185c6f24a23972e185c35e85c2902b14ac74d44a38946475c40a8b8b102a097c8e48c28902b128c2208447102a2e5487e8d1a902b128c12f80351e0a111c8eb8b4489472f5c6928bd704be35742d78035083e16746158f1d180a2d0c092862d081a479403e8a230b7a0acc40888150f3a128c84b4b438b3a2e445a186111c963c42602c59d180a330423e8611051a16f440888190ed21e743b38f7b049a0224004834b027a028c8f3c167026d3c765eb91a29857167401a8f1d0ac2351c2de8611185607141468d4f1c713c768df8c0497af35742d7841f17ae33142b091e697af097c01a8f1d0b5e00d420f8f0517ad479e316840d1a66185c4d851e58c22349a7abc67f1ead478e02f843ca3c32a1c542831ea3bf167430885baa3bb1af42dd51db8d1a182a85cc625090642e28e2c6110b3a1af42df51b9803e00540745097a2d2425c0ee515f806a3852882c2e91e69402e14382ba9d7b09a48824e9d87ea46e26aed1c51aba099413384010a8e049403e81c10472)) (q (ReplayFast.packedGroup 6 0x2ae61e683c70d692ade3af825f010e04f47bc4a75804e013453a4a77807e0b3c16a8a76956311dc6fe4aaf941a009a553c26d0b01283616882d514192a962468e5a9513091416982cf009608123b8c7711ed929f616982d5083241f253dc7650ea62b4c7888b2094ef045c8964a4d88d6293253ac117245929360aa8e528f2b0c4418282d30f2928360b9813a930f0b4416a816f02ae04ca3f9c80f0f4d1e56167824503fd13d66a49168898b261c4c68367132d0686329864505a60b3c135804721e215ec103419d8f2a1702013cadb24522b1c27a80271555022e20b80491c11009e0ce802700ae022c23b82d105aa44a409e808724721d720cec0270116094c222825f151247f48fb4027804e022c894813d225e0b4416a89d72149009e045819d0eba44a409e8083010e009c01982531d8a47f4566419d8ed211dc16882d5246a3ddc0288493241e1314573408b8ca6191454b819d011600f476287850342014402b920f1c122c0c566858322b62b9a0d0c47703411e1613591fc81172a5c894819d08ee0b4c16a815902ba0684028805700a629f453a8a8914f210640128049008e022c53d8a0d14ed06863b4923c833b2a5c3c287e30fe62a94894847720f214bc09e82d105aa05640ae8aa7207212b428a813b02ce06740d08719155e1b145268539164d2abe53c8103156d2a9e5538aaf1572111c53a4aaf8a5e2abc9198d5714f52abe29784470966484c53c4aa795ea111c5444aa5952e193c322803d1d8a44a409e815902ba1b7c5528aaf154e2c0c2208af4955f2aec2208ab8954f14bc3f98785059e2a9c9198adf033a1b1490980c513152a9e29784410966484c5704aa5a1e2194c322857d1a7d2a8e0e28a71806e480a32ac7e3209d13d67018adb158e48a49198a9714e244a405f82d105aa059409d8271027e38043b1878b0ebe1f943ae8769154e169430f848d1e1e13d45518447088229cc7bb8aa489eb195432280bf098e1234700875d0ed20c14189847701423dfc14386090a3a1bbc28d8aaf1eee350c09584f4955f38043b187a10f1604fc5738b070a5e3c8489590350e320682553caaf08ee02847bf8aa7051a2c12557c2d1059e2abc29784750a66068455883db0da60ec2553c653062211dc04e80511ed52a8612d8f04952709b48fe4a7195422b045388aa71e9229ec5499233028e4292553ca71154e3d245494aa79e9248cc7f68aa715ce2b2e7c3875c954f051c843808304a600cc8fe8f49159529c6538844706220c3c1828313007e4782538c44708ee0b445538a711b163f9420c875d20223822553c4931fda1312550caa11e922a8c2238aa6a47b48cc04e501180a21da4815809c954f194c32786450caa29cc550803f08823b145534e03a4522b1c56d8e03083e4042701cfe308da0c441898e03247a29ea701cfe304e62aac2978477247e48cc72b876d0f16355c55c804502b2380a91fc46d06220c4c91ec417009238240358ec11e561922808cfe3202148e63b4923593ae0272919c16705a20b5409d4a0d8b5e194c32282cf039e0b6c13185610b0628328fec23923f9362e2238d8aa45b0b3c16a8f80a4530b44739512f86220c3c182831323c13b1616982d508323b127f6c41905a60b5401f8ec493af059c09d49d193ae0d9c4e84a4d85a20b3c1b1837114992dc6071833901d12d567a98b55225e410c5f186130b3a38ec7f68e0f20ba2dc2913c16710a545b605a835522d9484e0a4921296ab3d4c71d912f08ea184c821922716aa40d45995227a0863d4c8978be31fdb00a42978fed209d44be7a9912ea443154c2c947db8fb61ec28efd04319f9066e1ae819aa08f156469f4f53805a38ec5b08445192200b67a9802c80ab0564047402d80aa00b471d9047244e2cd47a48a8517261674707905d16e5411e02a8e3b16de489c02acf53088a00b402a8f4924510156016905d005a33cc02a922917d6348c12d90470eca00a40268cbd2442436e2ac90da80ab33cc0168beb04b6411c3b288171a46168412d804b1c761b142e0855900aa436e260842a9ea7436c016481182ba1f32046c26f091e1f340468f528f2b1e540ef402da3be00b440884451c7648cc5c9846d245948ce1398b92a43709bc6b548119c7600b48ef8441088a2de46b5826f10213d760ae904c902338ec7ae848f10221f321fec3fd0e99399e2228b6f88822de2408c5a102ba2dbc362825d23860614739881101560d2c3ce8e66a3bf00b491481d19ad609bc7ae4055885e4524682402d83a22fac0e88e3b171607442178e3b22920744631802900aa074401692331922040c0a38e011a0a2c3458487650ec2205c3ad877500e2089c0c2921b091e15648ef8d270a72148c29384d10dda3aaa90dc04f1b8a12b406882d7243548ce0e8802d1a0a3a1c69151fba3f61d8290dc2050036390a0e8c4411c760744902c445166944c67558f31817a3cc20e8c02d08f238ec0e8844516f23a1c5428b57206b14bc82a4a858c262e4a0e8ce3b088a2d82016c02d083e48a4220802d805a32f471d844516d100b6542844519222fac6318a85028e00b402a841102063e843b2875d0ec21d4c3ad877500e207440579131206a4812543c75f1f412a1691a9227243648e471d8b3508f238ec019814701061d7c3f28533246609c42348a85150e2e5c31386d32346) (ReplayFast.packedGroup 6 0x1d04273852108aa120455d8427057e094c136880719ea0e045f748078d8a3e9a370c5390d671434285899a8cc7485432d8db48b6714e485f85b3139227fc28489fc8b6742fc29c81cf0d660afc0fd896d12d2258c4b7896b0cc616cc2f788068d670adc315896d0d6633cc5b9844519dd1ace35989c50a0e271a359c37f12c1085e10f8339078e0d646c88ff50806400c05281310c820be406d8eb5059e191c11886b30c9634dc81386e1042e089480282b70c4641a4075500588b618242c84db59b6a1a5210fc339078e0d646c8864105f20b3c7fa84030c8e08c4359864b10061b84154821f056203ac10b841708ae17842bd50038f7e37ca7fbc2670d8a380a7fac1ab035e02966be8ff480c7018c14780a49feb0ce41e382f90f7f19041ac438187021efc0434ff39fda253c283894a9fdb25644ce850913591fb619887ec8dc3072c370421781b64372109c217042517fe2ff829e9fc313ac4a7454f886e10e42a782230cae3bdc2d68e9e9f9f1da4804809c9cdb3e840a38e6c9f4f33cc6748f87888233ba7bcc1ed1029084e10980248d2f1a6c4ab45ed8cba1a5a1e2c5ed0e0a0f1434b884b0dd13da68ce86089d0301a49108ec09ac71a04103488d8922358a11ac1251d7e08f411a888d02fa05dc07d918f1a69223675f8125233206fc74083ed00ee223469a4f4f874e1b72787c84b10913b360eb808c9d87105c7a74e95a2323c746b94dd78b4a36162468f0e9957182430282210b29144e29d8512978f118c8124a4ba382413a507c467218d282e03e807900ba04521bbc37714160dfc1bc8a5094170ddc50c837d14150dde1b9837706de283a421c6a510861b1a40ac337215d0f9e69888151a1d0f8e1678337063d0bfe1f382ff07c50dae1bd836b1495117622e86b494b3375c4244a559b0a2f1a527c35f06ea0db452747b38fae29543d98a58979333d4655825917913946021805f00f538fe2b0808c8faf1b8c3eb402d831a00b270fc41722153766025919a9b53467c8a44d9784d240f20bad14102e9155e2b78556998f02d47b441a184f20682583c66d160d168e31391a28a9b168c2a64ac5804e2b12588caaf1621331625085fb0a41330e08d84c1219932de0c28ac69963013408d84c11bb10a6e14c829b1bfd32a63098e50994310448c64c75891a387a621d0030eca12b440b9004980f39946fb84551d85155e0e6858d0aad2f363f28503209d2da66e4829c895f01342574af588c641ca56bc25f23792b56021807695a71af43628cf895a3004c7664a6f8bfe0f5c37c4a6d8026006403c40158036005403c4a5b87920f540df4a578f662954412c7b310491f5e52b8a550f661f5a52bc7050e1a1bfc52d48258e3229ba3d9c71f0e121eca3ebc7050dfa295a3d9c71514d918f6156833d2325154601a91fb0111108e01a87d7084512be2608e8a894f04fc6d48e00893f1564817447980863994213867d0aa215f2238c48d0c1a181c377863485bb16a422e805f21a62bd425384388337106486f40958ed21f8c83c408d812a32c474a91f1197a0b745b4808d179a066c12f8cc3012a32c474a8cc51c76301c2388487196e3db43b5875f1e923f44621447195ae2b4c094419b811a2f340cd8087210e3de20cdc08d179a47c465e809519623a5466285a108e21d743b482dd16d238ec603828d1b2e211a04ac08d179a3a546628825012a066c7f98cbd08f2301c5738cc321ce328216ec825088a32dc16ccf751d8200440348ef70851066e412849e812b12042439000811b0234412815d012a09bc650408d904a35d4654819b180e48ac654819b180e123c74a88250126023472181851ce6018c8b180aa833720946638e3f0126094c048879f0ee6066c621814f1d2a33142388ad115aa0a342d0824b049a0014004800b0392071c1a5834f069a027c3b6815502761e2c63a80191f4e2da47c390ed020605a416e82d901961ecc257863c9f4f310c7d380cb01fe01da7d3c4ad227641246584cc79d2a3314238876b051a3db47fa809e8337059c621814f1d2a3314238882515a22b5414685a101421dac3b687730f3e1e2c0b98c75228e331c71f809304a60934125834f069a0014004800b038e066c08281010f6614e442886e70bea183c5668cbd0c2632841398cc28337066c0644f878206066c8764e3f809200f46588e3f16d13de67e78c748aab18942aa4ead8d4e212c7e14e959d5a32c44128ad715a63a542d685ab1ef232dc7c38cbd088a2da474890d29f0f32844128d509ef33a547568cb10b5616b44128ad715a63a4486a4ead994220946a88ff69d2b12344128ec91d3e105c65b8cb1088232f429b849a9c7f20942239025197938262a08e948a33046c866449fa04a4002238c82508e2301c23b8cbd08fa33146a88ca0893314f424c4471a08611c223cc8531fc214648144471996e11e46628473197a11c43128ca088e332dc2398cbd0a6e11cc65e8471104a127a2aac5371599087610e85550b29380e04387650ec6205c3d08ead0b81362e076905120652c9e38a917c84570b7c3cd822a960f0c9406282e28b4f1bf44cb45578b4e155a582d17b0ed52c0e30b8cf895eb15b47324ae784be3c12570cae122722f0a570c143028e2eca56fc04104060cdc8b88e8f22f105d62458174959b119c8654ac7891a38fa55dc0471f4d)))) (q (q (ReplayFast.packedGroup 6 0x427a2b2c2b91b86102a099c1b5014a0e7c1c483390266266c0954507828e053461e44cb84ae02321f4c83107d10fe61e482b108150fa6198869881bb1ed47e040d3814a0e249118073014a0ce46c780d301ba04aa1e0c3cd0e5e102a1a8c9e10c6503760fe909f0d160b3c50583eb1b35034e56b80a480e7034c27680d301ba332c052839d073e0e2419c807307ea04ac11c8e93027101ce0698ccb039e03742568073014a0e741cf838907420d6c19c80ff057e0f0409584eb09c206340d583f905ae0fa41a8899112be268c1df816b81e205ac3c187810fde1edc265863b10010d4628589a512ba25ec4cf898f135619742dc83bf0d1203c416486a510860d443df87b904161f0c3a885650662152c4b38219134d0fa64a8894112b2255c4a785b90e2631c40f98bf6878302941cf839d01a6332c15f80dd07120e841ad833907021efc09281370796102c37d8ae112a225044ac89570cba16e41e043818082256a15fc047011d067e22a83cb079a14a2069c0d30267036c05240d3814a0e7c1ce83a1175e0ce41c0812b033e02941cf83a102660f2c4e980d30b7216dc1f4850681a70ce41c0812b014a0e7c1ce89dd057e034c1d0899d0c6625621f4c74314c614344f4413386720294069819f070204ac15f86b3026616e42db86bd0bca0fac1f48ce48bcb02941cf839d06720e0409589dd057e034c03985e517a62eac3a184b314c517961cf839d13ba0fdc4e48bd082670e7c1ce89dd074204cc5e98bbb175612cc0a189de82670e7c1c487ff002604ca1c0c3810149067e052819f070306d4359419f81a601cc052839d073e0e241d083db067203fc16b812b057e29b44ee8bc517c22ed42f280390966050c4ed80d107021dd4295878923ce067a4eec03d011d17965e28be1176a12cc0a189cc83e700c40f9422384be425a069c0a5073e0e2419c85e5036a088c069812a844702941d0839f073a2ebc2f281b500e637dc4ee811f177225644a8901b04452ee60a3814d18652ebe4c189410a1a25e24eec11f13a702941cf838906721ffc00981388fff0e7416783e913920bec31f8d351415179635980a48703277c4e989dd070242f43ff85e4939308e44e44ad787f2366a536c3390cea047c17d868b014a0e7416789c91b360fac8b84a6188ce025a359c39f07421aca283ca610a0d26764ce84211365299e8558bb893ff45745ef49e1990626be09f8c5492b708cc4ff407392b60b3c19c80a507420e241cf839d00e61efc88b8137079603ec2904843908625741df898e908726b44d5898f135e196c37e884292b702941c4839f14ca256c08f8073014a0e841ce85dd0672351c3a1863f05720bec4e4c0411cea01e24adc0a5073e1dde1c489c9014a0ce409580db8712488a039c0a5073a0ce44ad83f500e60bb40e590a9025501ce052839d12b60e7c82683f500e6278406d877693c3029419c895b07ea0e244f09223025527860398315063a0ce41678e8f00f1258e0a38c3892b702941d0839d073e0ce44ad85dd062a1d0c359c6b31fe5256e4ad80a5073a0e7c19c80730712332c06e8e93025606ac099495b814a0e741cf831506720e842ee904d00e616bc1c4835b024a102c6f586fb023e258c4ff82fb0cb22b841e0c959128e256c1e0884292c701043bbc08d15c224fc4a881d5128118ce5df8143175d178e22b845f0bc512a688b852683e705347e8877701a101ce05283a1073a177415c84a900e607cc12044a9814a0e841ce85dd062a0ce415c874313c2332c34080dd046604ac743863312c612a42634633a22e17742f1849b0b4a18ca4f0c0a5073a0e7c19c83a10bba0c5415c874313c23fca3a1c1b50e86102a4f5d13d22b9278605283a1073a177415c83150672278420587430d65278605283a1036a1aca283c9eb13b6141c4f0496388ae084a052c33912c6029418a8ad7080520061df83508a6b200429a49d988b641d2331cc4f21950e064ec871313b90bd63838cec844716e468540a587020f2c3df8963014a088c09b81af081214e4627422387020f2c0528a67035e035c33182f50082088c53681ed012529b6536813a99db1a54425c84b0d4d299e052838114cb0f2c09b4a6194c214242858a6494c329842868a668d6704f43598fec989f115429343818672258c20183811a8d0a7e14e8f27053d2f660348489231527be38989ee92d31c444b44b039d2604ea331c3390cc52b5e05281ab035e04da4ffc1cb0405034e06981388947083425149fd88fa167456b49e7989e05345ee49c5829a31324b1c96305ea029406980d7027125be69a8f4692c7258c33f82f3067202944b789c5139306ac09b49c7829a31524e2c96f025608e44cdca6d027125be0d7812b0472356473a826b02c925b667a8b0319e515fe8f18439091215fa4b5c6c119da33d24b4c9f10e3a279a10bcda9042e48c467e496386720be40698df3014a04e24b0c5c70af51efe34683cd1a8d1b861e4868f0442351a331c1af0b67035c09543818c7e046c17c42bf9bee04aa111c0d702c9087e12e8bd8814b0ce41e380a50f7e0bda10bcda916f102961e3834b217e0ce41678ff5204e100c80180a5100634dc1ac86470c823644098823105f2082c06d8eb5043e085c74782230a7216cc7f690bf0a721bec0e782d70cc61b8415f89dd0a0e279215fc53907b6) (q (ReplayFast.packedGroup 6 0x6e6092854513be01f40b98d69094208ac4f18e8f15aa04940b989e3024a151456884a102e606fc0dc807d1ad20ae44ef822b1d1e3a840ab91f3080a1934320874109f526b60218e8a934f26b44d349e38a8a06fc1e684810a4d277e348918e93b708543dc49d788ee3f624e9c6910d1e10da4e4c0c705c116ce19c85b293830d0c1a284f88b8b17142e98460935b26b450c86fd142d26b638487031451269e5168a1b0e2a28aa4d1d1e901c526864cd85e0933f167c12c85bc933b1b243678e5493371b3436a8e548b7711442dd49918cf60be24c7c46d1ae925c62ab8f0d0cad25a629b90fa846b14ec11a4967882e11e47644965851a09647ad40158472272400a807d03fe19fc6f9495f8b3a11dc12f828d108e001400086b31ef5257605a8ab692b7402c8b4472f8e5e1be2111c22314cd2536034858f087524f607f81f29087167c12e8e8290031b3432b47ff817247aa3f7c48d0c36396a3f0c3411a851ee61ea916a8f6f199c1b882de81d70cec33a80eb21311ed639683a108091e2633a909a85f719d419d82fa8f0b0e8439c84048cd30acc84444cd8cd22c1c2b488050f4d129607784a5018a13346cc81088f071b148e1478188ea185487a449f895a127a3bbc4011c111afe55385da8ca7167423e87e08c9f095c782462d851a00cc12b8846833b08ac6bc84a280d7067453a806b0c5a2b3c54991fd04721e04588825304d21564679859f02a21b14706462d80d6067471d80331552010c1688a771d8a2b1457b8f9f0eba1da48158f7e8bdf12b46fb419d80d638ec0ce8a0d05a20b540138ac515522af40188f9f0eba1da47bb8af713ae3dfa2bec19d09450c4e37781a18a723872035c57d00d62a540cec22b08c6022e240849c80d711ac812846b0092391c024806b1c7635ac0d08f6304de2b3c6798b1115022b143278645060a0c4c1678f950dbe2af409586c502060b6c4e0406b8bde022c188831300d61e147f18acf1ad62c440e2825304de167c6798f95157a34fc362803705b615640ce45ef809211ac049826b04de09cc32786450dbe11ac11582cf21b233cc5678b110d8a262c16d8d75157915f60138f93152d142e1888305048a45ca169c7d714ae297a152c1ad014d08ae56d822b094618a428582a505a6096454d42d38456128c31482a504ca2c72152c50b09461914315864f0c5208ac12982d1059e15f456c8a9b05a60ae412d82a519e915f6251862b0c52193c32286d70a16128c314822b04a60b4416785ef05a60ae41d8825f0af90b4e329864505a60b3c0ff8201009e15ea2f7c50b0bde08aa285c4a3209602342858259045517be12f8a8e8afb0974548450b8f72128a157c0291c290a9636b83b0845748a43c48adb0a16194c3278645061e0c1415284a30c5218ac32486f91a8608ac8fe857d1f662c74592862d1442289c51285ef0e12280c1588a148457128c56d8629163a08ac3c4828d155508ae56d82b5056e0aac25182a50a161924187864f0c561be4314806d055e073c13486450c9e1b641828d4315ca08ac3c142af8ca619142be8fb3055e18b63bb808c855f0c143228d43147a2904521870916490a9655787890c5a0abc5548a81152a0a9456786339e22352477a42a595b61e2455782af155218b454a8a81005218cc2858311061e0a9414689708c6711f41368b110b3a46f2157c62d0f122b6c285864f0c8a0c3c18282d1059e18a431586f91a861ed43db804f0fde2a5c3198a73151a0abc15582b704d229e436c86bf051a28fc51a835d14750abe3c48adb1d620abc15c828d1402281c3848a048c672b6c3da87b70c6615643c487ef0b3a183c7c647ef95b61ee63148b1c8f6f142c3248311061e0c141898aef23c2110c7608afc8f6b0c44182830f0a1618b41898aab23c22a5c53d8e388c5b2b6c32986450c5a06843da8d3f0c5215f23dacadb03422abc5678aaf155218b43c4847d011601447b3462d955e2bbc56d862d0c522c22316c7b70f6a142c3c4860f0c5a487c58e8ac10b3a15846b847b78f6a2b6c28587b70c5a412c04647b78c5209e456747b595b618ac5844633809e18cc15a91448f13142c59047838c9e191416882cf146228dc1b386df147d08ae16882cf0f120ca41158a3514762924523835d0cc21e0a115c32905a20b3c3da8a45147228cc10783630cce08aa3dac2d1059e1c545938cf906c628ba3c4c9f513ee2c9c4fc4783841e08aa3c0c04122e91dde2b08aee8e8721dc370c70910e51ace6a490128a17142c2514633809e45d2285c62515b5128e5578b08877f262c1ae899082d70f0c076875881b715cc76140d38c0e1be2052c0a5073e18cc3bb4073814a036c03984e10d6501ce03983390236363c0e7909f014a06ac0c680db01a60e7c1c483a106b605ac4ac8957128e24fc4a6893d0cb61a0c19882c901e20efc34c84a31062250c3ac86e1041e254a0b5c16b131e142c4c8416b82d62574285895e82d70efc0b589a30d4a20043dc88350e8626ac4d689670662196c34c4743877e05ac4b289a113460cc4389869a8c6701cc319874303fa07d403c475184be2f4a3a1c0a5073e0e2400c81388c77106c20b84c68c6b18d44f2896913c518d631a89f10e2e27b231ac71d13dd18ce0398339023e363a2f2c3f91bd618bc31a84830c1904ce35a8e5481b704cc052807301b6) (ReplayFast.packedGroup 6 0x2a5620e84170046005c206857b05de07fa547cbdf151e097c4434a8f882e051c64142a5803a116c1524a79883a10642fe8d3a83ab481c0e981d511ad28d61078db6926324c449a870f122d24c638d87031231233646689310e42245a515c9330e0624c2514ccd3051a3022124d103049126c638a8872924b1c4c47648cd8e2a1c6c48a48cb882e3342447c1ad0269047620b811d19a120ee2fd85908f6f0c246b6477d883a106448d87c711451afe22f841d08b61064515469d8d1a1aa472a460d86421eda2c0c45f08b6286419e83f90c190d260628c408493107420b8023002e3f243388580823b092408e8ad9082e33a43148417002e3d8c5ef84170832096c1a485df9c76085a1a4c4170b2a2174155885e8493117c22b8ad9023a0d2412485df04e609b41298417003a33a4686808d17be054480e87650ea63aec7218c1c8693105c577424988be115c1f3811d0692178470f869d15b2106c82c883b04911a7620b8af284930f9c08e83491c3e09242f4c023002e28d22ead10303fd092622f845707ce04741a485e10d5a106420e859115b2105c0108a9504922a342f485d5126623a438e891919d234341b483650bd6224446f813b119e0f547df45e9924a1c1449445d5882e17a4686424987ce04741a48a9508be115c2f086ad1c3e2b64495892f11ca1c2438388f31226092446483c9055a44747df89b1111d0d2620e8417145217543388a79163a2adc1a485959a1a0a3460e43499192232c38888cc823b2b641f3845f08b6106430f869d023a0d24516883b11ce29e41e68b108693047420b869d15de106467e8ad919d2116c22f861f1f4a115c20e801d0042177c77585db04a609cc857808d17be2b3c4d8901d0eca1d743e08769154e0b6c62a83490b2a0c544018e4302763a8c60e434984a60f9c22f845b1b92181c302880305522a3c3be871d11e9047620b869d15de2b64674845b08be187c7d283e708ae107420c83090b2a181c74b8605050e307435f8b1d107619ec2ef8eeb04a609cc15482a7011a2f7c1a48acf038a26c454d901d05b6353c62a811d16f12c7622f84570bc20aa453c46bf88be115c20e84171caa1aa435f85e08d3b116c22f861f1f4a115c20e84170832366c3228b1d06120d1434e85951caa2c9430286a90d7d2c9622b841d082e106c88e85811e2d2c7622f84571b26350c33885da8c8b0c143228d42962314ec203483b8d5220ea56cc41715e609c456c86291622115c00b8093082e10644ff808d04ae2172588cad90c5200746ac8a469613249c57ec90d086233f2572c417083208e410b4ad9882e2bbc4d04a8f802e00843548d371dba1df407380e911da06c45474ad78d522a3254dc3e715362342567c25307ce247456788f315ae24ac384892f0d5234dc6d1877d11b12b5e84c866f11b23954356877c959f0acc85888a503ae2362560c1671e5d2af67a686089573117c1a08ab9080d29e653c892d12561c544794ab7803a116c15480a89553290c43848e791ce245448b87111225239e473892d0e3a24c2473c7170e2624aa3bec3e706ba22bc472870d0e3e23a43be88e6954f1adc1f388ad070e236454dc70d0e3e237c3be88da952f1aa4546892f0e1224aa54ac8c111761c1445e4a8d951a1c3438f893295232a44386871912692a46497870312592a3e28d90ce951b23e438288f494f701bc4414a7994f223dc38888f494f31c7c38c893094930f9c521c8730e2221d24d8c021027a3ca21f3c3e7083226c452143e79492290c53c8ce5003a005c22b841708b63564873849b00ee379c20684eb18de0f9c8c84a79948611046934a758046005c00e8021211529ce20383090b29166610c859894db21bc2f4887694cf19ec1024a6388ae005c04980911ec6422252fc457002e024a52cc35f06ba22b218ec68f06320c743468e1894af115c00b80930746024240ac81501cd292620c8d1c9343117c22b8271134108be198822e948f105c20c8216948b00848754a43882e343a06dc46901b5015601f805483f307a40fc802493ab0a347f349d193a20d741b889d488f3116423c4a418296407251fc173026d28f637586b4947714b48af4a39942a3cca51bc0211e5128d68818fc8946711045ef4a3180be3ce237ac6f51f0928be1e58526942b0b5405e905882db05b48a949df942a05244ef4a2d93c61eac3024a2b862a16546e445978b2a165c2a986f7091a18224d1c0e713464262514c58104da15ea513c29518e928960218a0a9443173c39a86dc93b70d0c4ed4a1b8d5219bc39386d894330cf415c8dea942f08a418083e4942b30d44ef814f1751283635686de940f097c63249df940e051c4ef4a07986a2ef2117d177045d280e02d91788eab0ccc3aa8a02940b123c7104a038cbe1a62500c0ed07761d624fcc3c9055a102a3cdc66703a60b7c3cd90b693ef0e7c6d949f58e721f824f8c5d51b4d0eae1d58f7893df0cf4159840493db06bc72749e9867a0acc201439d866a0e7420149e5865a0f946dc85ec8fe319843838a58899f19cc3f043038d120c0c3f884ce90f70c9485a40c3818e030c43d472f8e5e19043f0416b841a05aa085c335073a1012052c10b0149278e30282210c11277e0a1814917591d0623484268c6f08742ca841d004915ae1dc820d06523d0a2b3c53122bd13ee2b386370ad5))) (q (q (ReplayFast.packedGroup 6 0x13bc16385b90a6e40c2163c8ff118a225c48d88d710fe0ee43438211058e0c847dd80ed1ab50f7e061809708ae005c00e841909de01ec8128da88767030c1f38719083a106c54888c9113213a427183b91206242c34483a9123a440c33888a509de3624194820d110223940c882c906c628046c643a98842025a1cac0c309d2025c42e8867084221b41a4c5cb073d0b7e44b8421112906561cb8d36823b108448840dd923a108448140c393620f9a054c0c311a6030443e409787ce105c08e82df072a342c04b86bd1269025e08e809707ce0e541d4839f01ba0d2438183bd11ba247c190836f0152220c0ca80c107be4302054c09707ce0b7c1ca80a909de0e6649888f911ee1c044764395812e19bc06e813d023a117c22b845b0dba398436b42df812e366c054839505be23dc04b80dd027a04741f3841d082e106c4b583b31b1219cc28688ea872b025c33786450d390b7e08e84170732037409e809705be13b448285090cfe245a16fc2df07290e6668586bd07cd0e5606e813d0692005c01080e1082e220c46e819501820dbc62690eb186d0d266cd8096818f031c4968723122d031e38c871b1225025e01080dd027a04e406e813d023a0f9c00b8021012e031c2f486ad072a328c0748582818f0f9c0548097151a037409e811d082e005c01088f511e623e437e88f70d5a0e5465188d101d223ac33080c70dba373c1ad8399069223bc2b488b0875b0eb440e409781520f9c20e841b1b121b6404b88cd11ea249447b409781ba04f408e8457082e005c01083950cf203a404b86dc8db3037409e867f8042146c09a45e994561c5438489348bab1a34354822b1ca9160e08e84170dba037409e8457002e008409c80978732025c8758350872b19ec35683950db115a60ec8c408a97008409c439f883a105c1cf44cd8046005c2ea8206875b0eb448c870912290eb6390870f12650ea60548864869323bc0e7841d0046005c20c88d1040a42cc3e387a711e220142a5856881bb215c054811d07ce105c011801701ba0b7c47b86dd075a0ebc1a481ff040e19dc6d291030dae2b5c479434981520b7c47b811d0dba0ebc52488b081bb037416fc11d07ce105c35e8d0a81bb215c054811d07ce105c011801701ba21d436e83ad075e0b7c10386771b4a2a5c36b42df823a1b741d7841714e6047436e83af14bd058e33f858281bb215c06e816305be0d241d4909886930b7c46e83490d42105c00b80210ce6241426688831346376a266c41d082e106427387c716110d2646e811d03a6247c33588a703ae0d241f3841708b613bc48b84e70a6231cc0d285228693105c20d88830692137c33984c7121a02fc0778a7b0ef50d264418417002e008448289a30691074e20e841703a50b7e08e841d082e0b7c1cfc6710af50b7e0e78023002e366c102841d082e106435087c70ce6249c16f84e715f90b7e48f854b120a2374266888282c7008c00b81630bd2366c10341d38ce2160a0b1c0dd117e047452440dd90ae04741f384170046005c20d86dd0cde1b5c35683ad075e239c5218207073e1c3406e891d11ae244445b8ea509de232c451887f02c6074c2638c41018a23fa06ec3ad075e008c00b866f1486081c22b841701ba24ac45640dd8e1a0eb41d78023002e19bc521820706b60c843358a49117622bc752889d03aa0b7c06e87a29493115c20b80171257024c465439f90ae047436e83ad075e008c00b866f1486081c36b86a9082e230446f892b124216d41cf4a43883a105c2bd492b8cde047436b86a910ae1b741d788c10046105c00b892f1a163a947e4815d2411239e337811d0dae008c36e83af0d520f9c22b8417002e1c8c38788c1125e342c7528fc90126482245ac023002e19dc533475188be116c35fc3c91e3d0e7e0ec8cb2871705640ad8407213a0f1c86740d3856e1022054c11d07ce105c01080a914ae2a9c68580d3073e0e2c08e80a901a60fd420b8d0b14ae239a1cfc3f5082e0e8c1d381b30ea222f445f87131169034e08e841701a6342c0548a570d7e0e8c47383a3073e105c6858a5705724474904885c8d7f047406980a914ae24ac15b86be9257047420b8d0b0152295c55b88e78ea22172069c0a901a60e9c5678a57023a105c66883f50d7f105c5478d0a81a72a9c1f38a4308be2b3c0548a49073e2a9c52b811d07ce107420b801d08b61064496892b0d7e239c37e857b152a029c49786410f8e37541e680d291cf0f9c5538aef11cd29261f38aa711ce008409a8a4915df24b449586fd0a3624ba524caa714911afe35f88ba959f2b3c0544ad9802e008407084eb01d12a9e0548aa7159f0e8c55bc02107170e2c09c4aa78fc219c46cd80a914ae047420b8023002e081c539c85d1197482468546bf925a1afc48e483b88ae116c24e46bf8046005c10384170b722f8412b8cb28153105c05488cb08ae005c15b8093023a087c42e463d883a106441d40a9823a117c22b841d082e005c00e845b0832232c35f87c70c7a0acc05486070126087c2ca88aa8d7f0f9c08e841710e22a9c4658457002e007420c8d0b19fa33a43088d0d0d7e3c6c55b8c1d14e6409c23d8287055201d40498b790b3e09745ef8029108d2ade22b90b894e7117c20e845b08321afc5398606954f342c30b8d04843f33ac12f821e9537229c48f8ecd11b9) (ReplayFast.packedGroup 6 0x105c22d841910be181c2f580dd1a190ad622b8417002e1064313862b056a291c42e8093047227ac46543b390ea01ec1d98a470c5620ea1d9c017003a01e21d4c85b083a1064311862b0b22291c437806d14690e8e69b87468733150c8da4133806e04ca1cac66d13910dae1e687b486930cec3c243038c461dda16fc27121210b7602f857e859338ec5b942b186ea0daa07ac70d01e90a8e022914c84931cfc7a742258cde27d2111c4891299083e1e682a280f71adc03d420d859e2b7a0ead1d523a5074e22c82dc826709843c840f58c1e2092075c4750a65038e0c68b5481bb480469240c38292451a060ca7720c502a65498e4880f70f9c06e807b0046005c00e802110e61c4c845407b80f60f9c06e8aa880f7037406180eb00f6025c22f841d083208ac060833d057228643e389f9081624cc49488cf07960f1c05486830cb6084444d88e901ea0ecc34088df064e362c07140f585720cf42b285750bc9030606e80c301d60b7c42d863d079a1a34115809700460074060833f09ca0fe4112831f01ea21cc32d84eb059204cc6c083e8826736dc221886910b220b443340c18c7a21cc32d80c1041a3f1c42a40c18cb603041588879118e083c7e340c18662196c6f58409066a0d6c09988c310f21a646d7883311561e941d1887b01822222099cdeb06120f342ff40e389d6221206ec09701ba13a407180ef84920472071c0dd09d2030c1a0868b01d601ec04b80e31572101c18783cd1caa19c41d940e381ba13a4061807b012e106409980e30766241c46f91031b3a138c27788a91252243c442832301dd04ce07580c301ba0d041e0868b012e06744d084e9073e0476436842110cd037606184cf07ce04cc07580c3068201ec1cc83c10d160f34203819d1342008c06e81d304d2440c82f84cd0ce2107420d80211b1227dc09c40dd812e0f9c06e8717023a23f2099c0c3068203ac12481d5026628641114133849208ac34580c301d601ec04b845f0766237c33980c70265088e06180eb07ce115c0118017003a00846f582b70bc6080c049908b10ba14c411141d581860d0407583f9049201ec04b81d5095a10841d988c5079a37ac50c8407056e228c1ad88b706461e6a0eac0c301d601ec18182d704920d0404b8023002e1064320867307660f346f58a190df20adc3128205113e075480043038fc2030a164c20d041e231a075c0c3059203aa16fc07b10ed0b260d982c881d7116c07583cd145d03ae07582df0682291420240eb87ce005c1fa80eb1ec60d22075c3e700f603ac1cc83ed05be1cbc07582df08be115c22d841906060aa43038d9d0bb60b7c20c80eb08be116c18182a90c0e367401182b307ea005c5a1828286070e541814399925e1c5c48c439585be366c26643498d821af467a430388be115c07585e107ea0b7c03d802121320d2469b8303034e04ea181c3f500f6117c22b80eb0bc20b7c84c83491a6e152a075c3f505be01ec01180170042092415b82b90bc6080c52f80eb0606069c7a683499182237c1bd8bc88607152c69b88c111220dfc5e440c38186219216fc0c310ca0f9c43987130046005c00e802121160f9c3898241027a0b26010888e858f084442f424194ea06cc42b41d7878e0cd41c4840480f701ec43a83e70dfa21ca063c335078e0e2420340a988be0c641e3813280f71b8c1f382c700f602a427480c701c6075c46e80970832138c277890d11061084192891f2206367445380ef124d038e27482cf01c5075e1f386ff00f602a427480c7012e106446c84e309de242c44080dd064a440c6ce88a5124603be03784310949031e48286ff120502a605486ff0e02244a054c92d0e16245a03dc249018e092411582c70dc60f9c38080a9122213a407184ef0492235c27480170042039c27488ff10fe031420c84e3121201ec3be843118bd01ee00b801d044e01ec6ca40a987ce1c0416383a90152133c47e40a984560b1c37184e901c613bc27488d3002e007405481cf03b2075c459889f056e01dc12040a989d2138c47d80170042039c124841d00461064077889f05721f1c4808431011a317c10380a9111606cc84440ef91a6008c00b822701dd038e345845f002e008427786751caa1ad41e383891f7e038c3c442c78dc6030c04b83e711ee0e6437f84e911e623ac124842111dd030e04b83e707b6030c3718703073217a454884e904922414210891e8187030c43a40ef840a3b32063cd9b123e025c01180170842241433986a1040a2a6a061c3e70e36030c16380ef1262031c53786410d420d22077c2c70186025c2748395076e29e41d984e314de146c32086b109de1a8416f83bb0592227c480887d11f603bc47042c98842228c48d887f1212238c077c329041e03bc21882c906050ede1ca83e70e32037404b439587ce1c6420e841b0832440c3388d9d09de09245488903114a220449184e31b1219941948687041e242c47280ef05920edc1b187590f46378c6cd88d8858f030c1f38097058e0e54274851b152209241d9c9210842241a1cac3e70e36025c1ca83e70692031a163c0c307ce1c6c16380c707660d261dc891104930d2412443b98ab2228401180171b36081476688d487670f9c38d8097072b440c35089110ce6108447e42c78186025c20e841907660e5412982490bc613a41ef8d9b0f8e)) (q (ReplayFast.packedGroup 6 0xab6156812d0a4d0ab6439887710c63ab443042a781b2041c1f3807b0e520eca120c0df0c75083e1de90a11061041e069820f10ca041c435420f80f619bc0d741d9875e36ea06cc1d901b206be120886a81b30364069807b083a106c1f381af041e47540ce86ca841f0a9c03d41af81b2076403d841d0836083c16886ad035e195a107c3e701b201ec10782a78e6a21ca107c19d041e0a94124ccc910ba0d7c431420f81a60f9c8ea807b133a0a0206cc1d900f6083c1f380d9054e092420e841b15861b2a124c1d9041e0f9c06c82a700f6092442e81d9041e0f9c06c82a701a61a4c03d869d1b621d2a124cac3177633244ce826718f9083e34980d300f60eb4124869d0e3a1c8410740d980f60374069819901b23ec443588650df601ec196819310ce218480c88590cbe20cc09687a510c60d7417090b3017e073c0b283af0da60e620ecc07b0cde0764439886b07ce034c390886483b303740ec82a980f619ec43041d980f61b440b2866f10e602fc03d86cf0da21bec33b865901a621241db83271066073c3d2828505c2076445b836d11dd07660ec885c854f08ac8da8ac4854b034c432424981a623b403d83ad122a1a7438f822b1225083e11588f281bb037489480230042005c00e908b041e09041f3807b083a106c22d8e310d950906069886500f61c8c38788710423175443b420f81a6219403d86d10cde0f9c083c72110e5037651b807a81a7041c06e807b0046005c00e802110ce083c0c68211048242fc19a885501a60d2420288730df61cf439f833310e2422c24a85350d35034e03d82411b82034c6634241841e01ec06e88670cf2034c20b8017083600846e684c6841f01ec06e88670cf2034c083820f0423034c010838f00f5083e20e841b041e084432b830507f1084618683190805041e06980dd00f6107420d845b020e1cfc0ce88670cf2083c7188656841f0084738410780f6067412086790d3a21dc107845b033a01ec12086790d3a041c1f3870710e6137c290420f90d6041e06e8867041e025c03d841708360074083420f81a601ec20b8023002e106c15b82b9048219e42638ad9074236fc85841af8d1621ca083c679098e379c15340d380f6005c00e845b074e041c108820f01a6092453181af204e101c19e807521ce291a069c0d310d5083e069820f00f50846069810700f60e9c204820f8e7e21aa0d7c3a7078e0f2c86740d3854a06bc069810700f6090484986790c76083c39c821110e602fc42a886110c6217419983650fe1084603d83a72229083e33c863b07ce0e2c383834110e506be03d80dd035d034e03d80dd01a606be43380d981b206ba069c07b020e0e9c06982a5041e0f9c3858870841f01ec1d3810701a60a9406e8739041e0aa4433885510e221cc42f909306660f143308860841f01ec1d3810701a6083c15982a5083a106c1568403073a0c34182899d050a22d432b86ad04210ace1d38669056627a4156c319061e26741e040d38e7a034a152c07b074e037443b872d0d523b74433420f88ae35d4107421190e21c2c430886310960842120c0dd10cd083e06e807b10ce06be33c863a820f083c0d381af031a01ec1d3813d01ba219c120885510b221c484986790c7603b443080bf064a041c3bf883d04221bec3858edd0d5221da108c07b07ce212439c8872841f069c0d9807b074e037422d873d10ce3b74354852681e3107420c83e90b21037606e807b083a008c00b841b003a008415283e704221a34354820f01e2422c1568871033a1c7432b866f10e50ab62f3807b0d521a3420e841b045617ec32b886f0cee19bc33d886d10e6218441588391f8503c603d82110a36216428b886901e21aa434680dd083a106c0ce86570cde1fb44394211854a0f9c03d8877042221c438282ac842301ec20e8417042219dc4b04211895a0a9410840ef81de025a156c22510e50a9606e807b0046005c00e80210e7a1cb439f873910e221dc84588730662197c1e282f510be218c1e491ac81bb12b403d841d082e216c06e820f077221dc152887114da0ab437d873910e6197c34a8831101a2134180886d0cee2c84591899d0af50c061dc886f00f6083c43b880b06021ba2156c07b07ce1c146e58872854b01ec15c873d072a084608e809681bb216c03d841d0832037411587c70e7a3a942c083e710e60a94108869c854b21dc4ec87071baa0a9443540dd90b60fa43a882ad067a01ec22f841d003a116c20c872d08163a146ea80dc855b117c20e845b08320ae415680dc872b171c317421180f619ec33b863f0572107420c87c70456008c00b820f0e623ed42f3835b14ae0e9c1d2899b040e295445c88ad1156221c45b832704220e543f9880a8863459c67043f9861e100a1f5d077199107ee28187ae82c707ec0b143e988be005c00e845b004210644f186370c09058e20e841702c50f7e1468c0c8773107420c859881bb1f1c303407b90ea01ec06e854307710c2e185903687830fac14043b988ae037422d849a876f0c9c81188488767116c0b985268333008c00b801d0042066206ec41901ba105c6ef419990ca422c0cc88548733295442e42a788ae116c20c849d1b5103761d9887500f60ad41cc83b3083210743e3887500f60ad4438845f08ae105c06e82a710ba17842db90311a150376437887108be) (ReplayFast.packedGroup 6 0xca622083290b4a083c6c28bde865b14e44a7432b9e76030a194c441064e2f5404681d908da00f42978ce319a239948348329181e015c0d790e919910ca6824805915aa13ac2708f64864f11145b6432585da417c260811f20590c0608a8d7e85ef1adc13885dc83b30764645422980860bda10dc61f064d082e1aa845c83b308a410d81d906020c947438bc3192e0ca4195876b0fca3dfc0b38ac71936185c105432b8ebe25747e88c3a8653086c0ec83011d0e325c11483251786257c64c43259c76300a180c1d91c7608a45e183251806023464b80331f5a09943ae8057082207142cf83010e9d0c9610d822903b2375c192432784e21b347d74325978638ec0468033064a300a105c4730416125a192d133010a1d943a9808d1d76326217fc61705fd0c3e4ac921112890c0605787690f3a3dfc1278167246d0bfe296912285ef130408f8df700fa2b440fa80e683f3257c63f4017802e07e217ac01714050b8600b85c481f3005c07c4213802e084a168c01711190b1e00b8f2a841b005c10642b9802e3d4215bc0170d550ad600b8f548567005c7a042ad802e3b220f3c01703cd0aa600b8460804b005c01242a78b3a184c01982651f5a38543ae875f179a3282152d1c510261e02142c813108509261c68134817702ec82c424184aa3aea101c59f04aa080a114c1d9007a31ec7b182291ad609bc878846b04823e5412486c5011a30ec16d8e65207229a433e82fd131509261148c7b1ad609bc6404241807a3d8c64b42299916086e2208c82843309bc0ae89dc842312cc287420f802e11b4795420b8a5a326a0ecc1d916c1080e8ac8aa283b3111464541d38ab2453a0e6c68f23b506be12a81628333005c234888c832f054441341918c2e1af42968e37092d058e14686b31d7504763648f06820f3d4c64540f1840608040e686810cad03be10c87aa81d71dd48ab40d18bde3dc2066c7030e1226ea001c0d10006033206ec1d3033501fe03f80ea81b30df41bc898281a70cdc0fa9112818b005c1eb821a812f2cd40a68b5681270514133808680f703143aa4023842a181a010c6670c1a1d5c363401d9f0e33ca00bc01700460074049802110ce005c115807b0cf21a7415280230e860f9a049c4e901dd00862568023012e007401084ef01260472010c01d0042138c0498023012e10844364093854a008c1f386e1002e01ec33b8210804312b400b802301de13da00bc02307ce0074069807b002e008406c886510e22184049871f0a3621cc42c84e90cde13bc433869d10aa039c06281910a762aca06cc07b059e19ec34e809380460f9c069886510e21c3443b4023803a01ec22f841d0836116c37d873b0e560a9401185870c0a036419680dd059e19ec438887714da0ef404983e11646267432b86a30d5a1b94431884f06be20d442e85ed02c5024e3e48835054a024c06c40dd803a01ec395887701b21bec06e88611e1e0a941de80d9065a008c2c3801d00f61cac39d86fb10e229b443186e510923dbc31c883106da203442e8589218a0b1a06ec2a5077a036437d8861065a0d747b740d9803a01ec39b887281270cb437d869a8047007403d872b0e7603c4437401d80f6005c22b80d9012602441d7845b01ba007451081d90df61ca415680d901ba007403d8457002e024404981d90e5221dc0698865075e288443986fb0b9e19ec7d882410dbe215443386a3041e42ea00ec0230042005c00e908b01a6219422b8093012201ec8da88710e460f9c8ea810710c23ec41d58075148d041e03d801708ae024c04883af020e19bc069886500f6107420d819d1992195c1ae86ad10c50376069886500f6005c22b80d9012602441d782471ec6065c84c86dd143619bc51088610df621dc50686df236a21c41de88630d46037206cc0d300f6107420d80d910ca065c345866f035e0f9c39a8727236a21c443b819d077a195c4ce86cb0d461ab443180dd10c20cec17b8ae50331058e0b1886c8333106c03d81970cde06bc1f3868b083a1cd48da819d0d962674393887701a6219443886570d460ef4356886301ba218419d82f7039e008c0108017003a422c37388510f96213c3cc885b05860ca469e83e5045221640cc820b0f71065e0118021002e007484580d310ca01ec20e841710e61c841f3810710c20b3c33d869d0e96189c2bd886d056a19741d4410781a62194439832d0e42212441e87cb1a7a202442c8863025a215c0cb836f05fd03761ae880919e633d43e2861321450366069886501ba01ec12483af199201ec06e824901a6041c1f382a723aa03640c682850552267403d83af10c61ab40968a0d13e22164337886d0776279443942a985a2218a142c0d3020e0f9c15391d500f60d741548285133a0b3c430428580f6037412483af0dbe1aa4083807b01ba09241d78285039e0d7406c818d10ee21843538fb10756213c428885510b61e643e5832b142d0926069810707ce0a9c8ea807b083a106c0ce86cb133a0acc33d8a0d04910ace153841b01a6041c1f391d500f610740ce86cb1992267406c818d01ba008c00b8a59056619bc1cf8a0d040e0ae445742b38836034c1f391d500f610740ce86cb199229644ce8023002e1d2c34e8677040e0acc15c88b7056e0eec4f242b986da284446c85b511ad0ade457812d11250ace46d836d1179))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc0a382470926115c17e802d968a2e4c016846905a22e5217ec35b031a38ec21483c1097e13041f282fd17f6059429c89ce88af00cc042875f0fca11cc222852f0ec61e8415383c907d210ce5ca8b97196e2d12214ce3b00861d04616441784ae105a20eccb10f51105e193842f03b210742228417006602143ae87691aa60a1c3af87e50eca1d4c2148b9308d210cc5cb8781058e2e52219c3b91e222e52214c033010a1d743b48f7f02ce0a9c1c38b95158e2e5a20ec327085e07642be8417088a106e0bd8b44882f15f411a40ef8afa483203dc03308e6105c0a3852f1f3e1114891875d16f2183c3b48e3b183a015c7978d5302ce106c68580ef19d2098403d40ef850e307402b8411085e09c42ca8ef90b4a12340578607026a04ec124839b057a03bc2ee407b8836342c01984171f3e1d743b4844516f238ec60e8d53050e11cc02b81471e5e059c3b187a10f161d943ef87c10a5e448c3078595158e1234687807b1f09106e01984171f3e11145bc8e3b183a11cc02b81471e5e059c3af87e5054e0f246868419958e343a20bc42f03b2124c10b8407833a08d21fcc2711fb901ee371807a87d3051c362921307cf0e7c70143878a5a185c4eb40ed9d72181a03dc52f14761b041ee80c30e4a068c1c380ed00f50f966188615185d0ef616d814b00050c9e220824717aa0ef46718327011a00cc668804315b611cc21783e503b22b741538f9f028e14bc670876300fe448c23487410f4233943078e65095a12e428a856d0d6e1bb429c80db08ba1d143a4835506ae1a7c20143e599a2374c60782a719c23d248338c4687c314bc0a39122877b0ef466843d7996e343a1e4c61724150ef61d683bd15b62b74607849107923384094832687930234239842f0b5e3eb413287650ea611145b68dd308f20764870860f22ca0f168d88aa48783375c61641fb8b3e07ec6c143bd875a0c9c668808d091a2b7456d83bd025233821dec05708e6124c2d78fad08f21d743af87690fb21f9404f8f7f050e059c2388587086613247c88ce522ca43d21ddc34b1e590ee62d287ee876f091c59a43ad97aa091e1238081085e0eb476d8155004d0ece0aa8eda848f02042178027088211141d68f93048e2de47f18d0a848f091c0b0803d1ccd091e2208247011a315467482db029e1b140aa830e875b3774040842f004e293419343aba00e2dfa164c2c916790e9629781d887330554789432982c62e52123c081085e3e6c0134183891a0e62013c00f08e60764013824706520eac1d68a9917aa38ec11c8183174a2fbc2cf848d074a15642bc83b320f2183c30b8bf31dae1bbc2688e6914590ece3f287e31bde1da47bf8167158e2fcc30b91dc875f188c7d443a59c762e9454c8473004e37dc26084b9097e12b45708e69074a41e430b8bf3144e28921d2c7e50fc639043b48f71074a354a1d6c00f0652124c4ff43ab801e0ca4902438f9e3a34da194c047075609ac1948edb04320052194c1d9071e14bc194838d006e11145b943ab83b20e3c6ee846b20ee0e54664439d89720aca1ccc5ad05510ca62498216848f003c0ec8247073a0ca45d28bf10a5e0e621d4c3570cad0ca60ec83a9075614bc1cc8328875711ac2398c2f0c2614bc83c87e520ee39046f78c1904ff09fc24f921287530e9c297839906dd0e9e2208c1c873b003c1c7839d1d0e2fba1cec00f14660e3e1c78e8721e233821c7c44506f22dbc7f18ddc86df11046864329a1e2338a15fc15d057d091e007824709262fc47a98bd4848f124c123846b088a0ca48d092168653124c7a98e3b08822df2123c445048e38ec5b6427f8d8a16ec194427388da11ac68540b199ca0f74664400f83b20dbc139800f01620e74046844508e609fc5198b3504b2167c1c7847907420e961438c7517e509fe297847304fe29544bd859f074214e4672439d84e6003c1b780b1073a25945f843a18c2e1af48479078873f15642f7439d86de0764058852f04e6003c5e783998ee2413a1c7c4f51aa50df608f80b502b638421b7c273001e2e94222923a816309cc5f7800f83b202c41b7800f08d60df40468965071e486c4b38ce2871f11ac4b3838e872b14bc1c6438f92ca14bc67b838d8b3e0974024437d801e0dbc0ec852f0162023412c859f1c76303c90d80491831003e1b780b100da11cc20881d9011a11045788aed1c76307402b8cd1043233a413186c502920e3430b86131a1e34341be8c55001e1dac7518ac6871b1b1429790790fca39046f78eae850b0a1483c437d82b202d4794895886df02c4013836f00ae0de4235808d163e338490d8cf5035e34bc82484b91cca19f415943798882342a1b7c0b11c7630b20edc295022902c60ec808d088a2e4c2208b79006e2dcc29782630b3e0126362804908d640e421484ad0ab21fec909403782ba35ea007c2db006e09640e2878f0f3e1ef400781db22d20e1c058856a86bb098c3c143298d8a38f215ac159016a331c15a427383b20ca41398fe3011a11045ef835d1bae2fc21aec04308d238ec7f18ba5153214bc0138ee10e822b842568ee706ba3db43b58e410f3e145435b90830bc10d76239860f0ee241e21a4c0131d190cce09a824902c909ce1949205041e09cc249808d08820ccc2228b9516f22d1402b921b035e2dca199cf531ad63432198c7691ed9) (q (ReplayFast.packedGroup 6 0x9e02591f4801f11140078291022e00b4013895f1729003e04b800f052200b402e8117009e009c21784c104be167c6e2842705fa016c2ac84590eca0a1c40b85bd0c1e185c5528b96812f0a4402b8117005a009c123847316ae025c01882ff1e5e2e5c0b38ac685230174148857d005a0cc42498b45172a106c7a94331801e00b402e8331022e009c2178b450982097c2cf8dc50ab20bf43b288170b7a185c22b42fd817e421c04381d905fa1072198c027005a045c2398b570062053417f84570661045e007805d1d0e045a17ec11b05f90cc60168b44864b3e240ec42ed82f60762168c0b50afa013c13482ed076e46942b88fc4852300b45b64117805a2e4a02ec44508820172054c11b1f1501760168b7880b7009c23988471aa60014768402d801e017411c842f082e00b40a38026805b01740078239085e02a408b805b01520c941488027005a11cc19880870eba1d8c3b487a11efe059c16886130b3a021c3b288170b7a15642608df686630a4401685af1426009a192c0a900b60174013802d1c76003c21782911832024c21281d88127024c3b187a104ce14bc1f442918152016c007832500b902a6198842f03b202a4148802d0b5e009c50980870eba1d8c3b487a11efe059c4af8473004e00b402d82d18b5e124c29790e107d20b42148c42f03b202a4013802d04be021c3ae87691efe059c6a9828708e6003c02e80870ec61e2c29790e10c1e0cca08acf091c0102a602d8027005a017471d800f08e62fec5568e010eca1d8c3af87530f421f941e48c31015230bc12f81150a5e0fa460c41158c46067411c804104d20fdc49d828705220a547bd81c3022a42146bf40a9805a11cc309907880b70174013802d001e08e42d78493085e016c054813d06923e9c0a28117822e07621a4c2691855016e19880a9004e110402d40a980ba003c21780a923ae0762198c36f00b902a61d38027005a110471d847304be021c3ae875f0ed21f946a98f7f079216540b3841880bb37740078229086601746238473004e015c0188f2f02ce00b417f8ce5158e257c671405d885e01740ec8ddd1ba6303a02ec02d004e11cc02e805701520f246238ce500623cbc0b39079158e459a054cfcb004d017601684730a5e01743af87e5092e303c8b38cb722c90176711802680b710bc4d781d8805b0ea41d68b1f06f202a40078239155e130408f8d870692017402d8e4d063e061c0168366815338ec1d480a9004e0f040138c6b185a00c404183310eb90de61d48378875b33841d4c00f1d0e11041d6826d04720f0c5578af3023e361c1a4801b00ba016c73a8dd922a20c7c2b78187027646241d4442982a233a21e1c00f1d0e10a4013814d078510ce013814d188d10a605485e7001e3a1c71d8027074e0f0c220803101061d743b485951aa50f0e2208c54875b003c7438ddc815310bc01383ad0152051c0ec836fa3ae003a054c36f155e0eb40548d2e86df003c1b782290785109611c8117822e01f2192c23904d20c921e1c00f075a08e421783c3082f3afc0ec43c3831a0eb455780a91c76009c1238473185a015c1e18cf502ca31ac5098fd100621d9479787c102ce2b1c09b8d3106961b048f643c3875a38ec55780a9185a015c013800f08e631ac2978fd1206a00c43ae87630c1e3cbc3b4878b02ce354c143833286df0eb455780a906f10cce11c893b07b609240d180ff069102a60078e8706660dbc0078027085e02a40a381d886670dbc2208333001e187c1368239008210bc5798d870036017402d8e7522a207fc3d58e4b057a1efc3054333874e003c0548239004e110402b861f001e09b4123847318aa2bcc0188fd11e5e1d740b38769091a354c14382bd1f0a0ccc3798a151d250e9e71d83a68783053463543ad9bba0eb467043b7a2da12f489243ad9d0e003a127c14d0f51009e217824f031a009a1b3d1311bed0ca62d2861b0c090c9e379884480f709dc03d43239d221bcc29040a984da187c2d280a9047218fc3238fa51f2e3a7436d910085fb13048cb42a78a7638a2144c15706aa04da127c42f03b2003c1d6844523ae0eda11ec013204108b62b6842483bb11a4732407b8c3640fa007c445001d00b61ab813a801f0c9c217802d001e06741238235166900b6220808d04ae0c9c03d8417005a015c22282a703ba2e4c23482c70651077602182a70066021423990e10c1e14bc0a3875d0ed23dfc0b38d5307860a1c193844500ae1d8c3d087650ea61e4c208842f05fa058c0e282891df202bc11e84690e823994256855921de14540ee81df08a20c8c1278797045908f6021857d19ea11e46978249026a04ec246839706a6181c15e821d047a0bd46a042fd808600cc042852f028e1d8c3d087650ea61e4c17e84690e823994256855921de145422881c5049e0d9c0ef42fd86b600cc042875d0ed23dfc6a9828708e60a9c870860f028e059c02b841108f2058c77c8d2f015e123455e42a7806602140a3875d0ed23dfc02b87650ea6104415342d192da2b1c67b42a782ce07142cf8ef90776093a016c033010a105c193847309261114870860f05a20a9c016857d1c7610a46168c19155a0f04773846905be0f92153c75f0fca11cc22287650ea60a9c1e482fd0865115e65b8b9685fb16bc71d8479185e0f1461842d1864e105c239844521c2) (ReplayFast.packedGroup 6 0x2d40258eb5053a091a013c08502da02d40258eb503d212242d28fa5021e1224042816d016a012c75a802701fa02ca0f4c305151103f66fa8f451fdd02ce244808502da02d40258eb501660a747c2851b0a3a13e2059c025025a39ca012c0250b4a12240868d7c80470c2c0118244804b021405984890b4a3e9417482cf1e6a012c01281e9074d02ce07e80b28467108468240b3810a12242d28fa50642012c1e68233047602cc18f82d5215902ce02f80b2879b012c8ba8205003e072c0708e5d1e6d0c8624485a51f4a0214190804b22ea105a0efc3f123260f347c240fd860e0c54042816d1ffe03f2010c945128e25644a489d10d4a0082086c3d907aa182207ec04b048a3d14102801f2372077c07040f79f4a27bc1ff8e0b0047350401140b38166136408680f701f90c86042804b02da02d40708eb51aed0b8e4aa894512a22524335832105c61e9c3d28805106634e44a9858f1bea255c38f8696882f081400f81cb08350fb60a8814f17610f0624481b286cf28c404242f789764162160c6ef0a821d2a14ac36716e506ce042826d058105b624485a50c3e0674042826d058e0a547cd816d03660bae00c8f74857b05440a78bb6836705cc2448fa5026a04ec69b82a7189e0d5c0d98237846e0b120b6c5a50c3e3e9417582bd02d90a5616384890b4a187c7d2819d010a0bdc0b283c10ba628e437986b5052a04c41e1c4d50a510a560428489033a0bdc0b283c10c3e0fb404282950912169430f8fa505ee05940ce83c114721bcc4f1813503020c7c11b82c70ba6277c13682c507de0d0430f83c312aa25644ab871119f10f06136861f07d2105c05c42f7810a0a5424485a50c3e3e940ce804b016a3ad417b83ad010a067424485a50c3e3e9414a80b500963ad417b823704da07fc00d8f7485630f0450482b114a20d94529441d816a012c75a83a70837043c07042f7816a09b477782f6852b187c14a8187048d0bde8d582f685a72e5c2238d0e81eb1f5c16987b301ea1c4452e42bd84da187c18382bd132207d42ee416d84da17746e0816d058908de11b8f3503cd1066771831e85d702e42d2861f1f4a09b42ee820102da0a540b882ea82db08c4401816c8173169430f8fa504da004c00f80b9017a07fc1039059046e08c472586f4882f09b42ee83e9132208dc74943ed84da15d40fa8db305890fa679485dc878702141368941058225141bd836512b2200c4a342bd8c3e0a5415e43c187b6293c50443b9846207fa15ecf85079a0af21d6d10505710b0630f82951f0a0f3416040fb81f63cd471743a7816a0ba46638f291e6a0ae42ee4367888e33a2042c20f01090a9e69b90a706b107560be86f70a490216046808500ba0754688411982be04620eac08517d602140ea8b8b054e021466e42a7a0e2095c04281d518523fec6938f750032135411184890c3e38e43b287630f821e2c1538cf304e207146a7828722190a9e0a88195054e32420cac6c101860f740b3923707090216046808503aa2db41d383b9010a0eb4019836703aa2d1411184770c3e12245b08f751f3e051c00c80510eba3cbc3b48167013e0a1c09a8f85221a065409d4085810a111c6eb8cd0810b0e9c0428367891214ec7154085875a0ee4223803306ce0a1c1e084771bfa1dac3af8fa1226602121b3c3a7075a00cc1dc844707862abc6eb84890c3e3e142d28fa5183a320c02986f723a2051c1b38f2f02ce091a1e1c4770783375c60e43b9a0860e9a1dbc51d087d047626984d902390eb61d68dd7088e2f7a1d6c1d516690ea61389040874f07548cf805d1bae33f21c7c22700e1075671d81d486f332dc68e421b9eee07620eacf7703a9084608b8c4e83bf138471741d580ba335c02e8d1103aa017461281d904220234138819d1fc6187c02e8b0117c6086c0e28257006614bc0a38f9f19fa1d943b187930f420a4462f803f023e0de405a81de86f3156483d429189660a44790421b88d207741a4821b0ad90846046805d1fc60de423b81d919de2f8c0a280870ebe1f9483c8145010e1d8c3d087650f26071457f8afb0b5e179c2978dd719fa084462f803f023e02d40ef855d0ac610848df912b0a1e186435d84fd1045077e019855103be12b473d4211954608442ae8563237e13fc27e91cc84ab327412a8cc886f30de45e5825b194d0de612b8bda83ab3ddc1bc411d8912274c111861b0a8e382c08e81d486f3101c02e8cd686df401c68e436784e20fcc1604349808612e43a04329852a0fb416042218a8212342d2861b154a1bbc194822114b60a72099c1571d3103e607c831e81d70b6c520813301d61d8211fc213047d0cce13b911a8663176417ec2b71b450bde7c785dc85d7066409d4291a2121452123c48d1f0a045e69b90d08183130c17580e6812f05f441b405d9bae10bc10b8247022e025c02e800f161a341414880c119210a4601a861f00ae11ec0a38fe51e5e1d740b387691aa6123488c8287071e3e12123c117001e263c5f54117885e085c08b8097033a01740078d0518c63f4479084b30eba1d8c2ac87690f42354c1438247046a3242123c14d0c3e0ee469385670a6233cc17b8514833334dc7c24117812e10bc10b800f1fc62faa04bc00f19b90176007805d001e10bc2ef8c2880bb0664614405b8d521cac36d4025816a0092016cb690c0d))) (q (q (ReplayFast.packedGroup 6 0x43409b40f3810a0084037c04100be01e2010c06f00421734792402180421694244816d004a128c6e3802301e605940b9853b1ad1049e16781270e3e1c344de41a587da33ca093c9b50e1226e2079c0210b4a12240b680850946371c011833700de0b1c2ec83cf1e5101be0b68017004205fc6b7806f1a6e035e0668ce4816725dc8e3898280df0094079816500de05b40108dc7061602142d280d7024e05cc059813a81e701bc0b68017004205fc6b78025010a042c0668d3701e5042e67c82bd021625244ac81ed06e225120bfc2231be9042e67c82bd01f725244ac8375128103ce6e3830b010a169406b8123027202ce009801f040e088c1f1406f810a16942ed8469004212240b680250946371c011833706860d1418480171ade073c2d78cc9016634dc1ac860901ea1934320829d057a131c03280a7025a01ba058c9b7136a1c544c94021802e1224042802101f60214012801701e612240b680210162042c0d881a503563a4c09d8d370951042e042848902da009400b8021016206ac7498f1281e703cc042848902da009400b80210162042c0d381ab04023a4c0eb813a821703cc042816d002e06fc042816d002e00841e58405066a05fa079c085091205b40128017004202c408580f283570084093c5a50ba20ab2085c16d010a12240128017004205cc058c40913be05944a480b1190203ec4ac8371128a1e244ab8715193503ee2e785cd05fa0802010c017004a05b42448021021603ec18b81ab036a0cfc0ef8e7881f705b40858025002e008407d81a503623a6a08ec2a70d620d5c4f18d9081f7042c0b68025002e008407d81bd09de093c4a4895512ae1c7c67240fb821605b401280170042128c2d2812701f5042e0b68025002e00842448085023a06b40d3810b235e0cc2085c7b70b4a17740e0810b066a077a0e0c23d1e8a04ec15386b1078e0c120d6c11d004a005c2448085039e06b46e08225040217641278937128a255c7e182b710663b743d28b07129506b608e816d004a005c24480850b4a176c23481ad037f04d409b81d7047906b6010810d035a10141a083a7049e18d207dc4891f4a043407d411d82da009400b802102e603ca07bc9e31bc21822079c53b037d01ce21a84f8804310244ef8165129202c463d4017802e008424480250c360214781804100be38bc09289df02ca13847dc895112aa253c4a584950465005e010861b02da12242d280171aee0d0c6e383110045005e2f385af010a073c0b680250df6186c01080f7091216947d2811d03560fc41ff885309463cd400b872d01f9005e2f385af010a073c37d861b01ee0fc40d583170382005c0798072838302142ee85a509460eda08ec5e70b5e02140e7816d004a1bec30d802101ee169408e81b1034a07047d882010bb23a7a0e0c61b0e9a1d243c486f10dd608f48f9411d810a186c2ab8489023a128c1e6411d8bce16bc04281cf02da009437d861b004203dc24485a51f4a128c2a3874d23960f542738bd881ef277c0b2895112aa2db466e8619088e20843e184fa80df407c1714021a00e0084012808502ca128c30d855709120f32010c0851462021430d85dd0b4a12247d2802502da0084037811d03da07bc1858dc701ee070418881ca838337d412340f78b4a070425180f6823b0094110806f091205b401080850c3616947d28223048e1e247a28e2f004a1224042816d0042155c251811c848f1d343a281a71a6e04ec8a982d51c150886037848902da0094010861b0b4a3e940e083f107fe128c123822081f7088c07d406f891205b401285470043021430d85dd0b4a16bc4ef8165126e25542518021127e14e44a7806f092a2e2a010c6fb039e07b40f78dc713d2072c0108df507450f563a4874d0de239aa1e7c01323050cc60428489079e0cc458143cf810a08f409d424f93ce093c0a78bb2879b16947d286cf0d920a9c6f243bf89123ad409d8d37054e18241ab829c8333122409a81391d6a37840cc43b7a0c204d407b823c874f343c5cb84471a4d03364df80cd0b4e26521b1c489064317ec835431d8bf614a2179c4890bf60eda072c4c301c90a663489136804b3ffc01240d78912450418e4025804a02140b6832105d2035c0348245024639d206bc02506420214179822b01ae0c6414c8d7d01aa037c09d835712e10a6606b8319004a0c8404282f3045616941ec83d11cb2037c74f85cd0d6a25c206bc02506420214174816d0456012c24485a50532214c18e8d7d01aa035c75a8418853305b404282e9053212242d2831d04560ba402580b51d6a46aa14cc22b09123ef414c85fd1dd90c8601280851eea048c7e2417f8402048e2e88f24804b3ffc012402794fa048a012c02509121694013817f01aa07a2167c993132a1c144cc41e9821a04ec1ab82a682ff05b401385a5091204346e380850096081400f86f70c120f3c09d4027810a05b40f48025091216947d2817f004e0ba406a8f35059d016e02d89e3060b0a7c304405b86d6016c0df4017802e1772167c13b002e44820e5c3090396008c102417f82da00940bf8026848f0a646ff417f810a07a424485a51f4a0ba479a80df01aa0bcc0258eb5002e05fc2ee829d12e21aa47c241e9862207a207ec9e3053a1822013c02502a6009a059c4c5077e0d8c1b88984804f02140b6802710a6) (ReplayFast.packedGroup 6 0x1ce5578af680b7017400b807300ba005c042805b005b00b42e482c6805b021400b805d091a16947d28a2d0de641648c4820f0aee1564016407783b2322203ac53b1dd101ce30f8cd680b717741368cd6805b2f8c67e8f2118bd009e7438216802f3ddc00b40238912017c14c822321c5007e0c28248802f169474f8085002e007c03d805b004601dc039840b09aa067a011c085002e016c2518277003e155c24485a50046009c01685cd09aa2f6412282011cea0bbc14c865706aa4612016c5a51f4a177436a8800804f09dc24484db17b209140164023810a005c00f827709120b947e280230b9a135421d85fb221e14a2011c01f010a005c13b82e51f8a0c3425185570912177436a86cd0cae136c21c401f8b4a3a7c00f805b091216942e480750d7e008c29d840b0e660682011c5a50912021400b805b0946008c35f801f04ee0b9401382490a36061407e40758912172404285d30aea01e4189805b1a8601d46724097821a1bdc294407989120c4c00b85d3010a09dc17283b1091216942e48fa5094615dc00f807906aa416203cc4ab09d20e9c03ac0b100ea1c6438f89ba80eb2654388899680e714ec00fc2c700b6005c042807300f601d400f807708160f2c41b4077867a0cca00fc073010a005c2518e3304ee007c2e680771fe2029203bc48905ca3f1421d85fb221e313a00fc085002e09dc03984a31c66155c24485a50bba1b54366865709b62f64291810d2356021400b805b00e609dc03d807706b6073c172801f19c901d600b8073094638cc03a809700f202962448f3509aa148c179852080f3021413b848906660b946b48fc505e6387203bcd9b02fe080203ac085002e01cc2518e3304ee155c24485dd0daa1b3432b84db17b2148c0ea8177063e0b947e28438803f007c4d489b50e42264a00fc01f0e461c744ca4073810a005c2518e3304ee12242d285c900ea1afc26a807280eb174c2e48085002e128c71982770912169426a8bd90a46043488782e503d607f407c40739eea47444e080110036455202dc085033a12242d2861f1f4a005c02d81e10782474202dc19d0912169430f8fa5002e0f0402d83f323a1016e244861f033a021413b82c500b607d405c4039805e00e401a8b2880df122411189d30041016e24485a50c3e3e940ce808504ee0f0411b402d9cea10e2012cd9b0d420802010cf351efa0c7a00fc9ab1b5a262200bc08504f20214244816d002e007c0208073004a021402d85c70c36102401040258912007c0b685a5005a1afc042805f00b60092016c489010a007c020807300de00b2039c05f1db2139c21c406f810a016e0208efe805b00b4042801f002e277c0b283671eae017c02081cf00f207c44a48941128a255c1b68dac805b3ffc00f40258082100c72791268043186c1b180d6803f005c00f85c91e49007e04280170aea05b424485a5003e008401686bf004a128c0b28db30046069c013885300ea04ea012c16d003e00b42d284890d7e27b40108017010a012c3ca806f235e016c012406f810a007c01085a5091205b4016804b0f2a008c03786bf1f4a005c1d68085003e00842d2848902da00b40258795004601bc75a86bf13da3e9400b81ff01ce006c17b86bf02a6102437586090d6a04b414f406f81aa009a016c01f091216947d28085002e0b84016812f230a2852016c16d010a005c03b806f057201942ba82f9060e0c247ab87890912169400f816500ea019424485a5027600b40d4807280ef01dc00b816d0912169400f82e100420ac4096812f10a607a403acd3701f901be010801f010a05b4025879500de035404282e9091216947d28017057207a479a406f802e01d40108077056205b4042804b00de007a03bc16d199101be2d280b5025a214c1df4025810a012c24485a51f4a174c15b80b505ee039a00fc01700ea02140108025002e15d400f8db302da332403780d913160dfc4b9406f928a25041bd8958804f004c8b0401f802e01d40128017004e3d5c04281fd02da00840378cc901f6277c0db801f02620662037c16d004201bc664402782da008400b8075004e332203ac5d31e490096010816d010a012c3ca802480b70ba42d284890d7e100c0528fa505363cd42ba807506d603dc02d40758b4a122435f8fa505d2169479a8405057202dc51e905880df01bc03a837306d2263203ac97506c225da037c94712820d7c4a440239b8e0cf4011402786ee02cc4a4836d1289009624485a51f4a331c20e401f891216942ba816f227e0b8483081351a6e0474009801f004e1e246d98024804f07fc1a2833d004b03d43a38ce48043005c2eb8f24802f00840428041002e00940b6802700ee03cc0d6806f03ca017c03a89910f12122414c820d06c603340eb8a6481e703cc0424077804a009c01080850082005c0b6810b040e01dc0d681230b9a0b1a091c0850082081c00f83810246080203bc05f00ee139c16e4123810a08ec0918a6b0811048e042848906420332085c123004d0336066810a804f008402f8085004a009c03a899101e6177203ac04104760ce403a40f380be01040f68078804f1224010805f05320214020802502da16940798207003e0fa40b2802702e60efa079c0850042010401280f3035606b677f8164835702140f1823b0082122402f82990b4a0bd47629171023a)) (q (ReplayFast.packedGroup 6 0x274c1ce4091892630bc00b8c2c8093067404880a5009211ac1ca8edf1875012604a846b0336121c12e86c50b3e135421b8d3f2072274c2a98559097e12e4748820305661abc2908c790a560122052c08f012b07641d2838c8123024490d800f19de16bc235819b1d8234fc81c85531d8d024690d800f08d606740478cf115c640e40c18f5f0559023e235848709aa34fc81c89d30af212e42a7406196f203ec03080951c4a0ecc0aa8f2302c2023c60f8cf5014a32ca047c6130766023c048805302c6067c6f881aa812330540a78f9b17f1023e309815512aa05cc09a8137002634dc0478091189e094c1558541054a250c1468c2282c3058400990ea812b03ec04a8060836311d40d6c6130509025604a81ad245e342a0d6c1b1183a06b402981af19d106c664181b50c2a06c40ac852f001e30740cf876d0f1633f462a8d0f1aae059c5c441b1812a02341398aba835b179c04a81b1039e06b43078615036e16840e2819f051a1dac3cf8251069605741378d0b1c0a04e20dbc15d04de307c611898f0da6168c1fb83b51b1e427c8f283a8835b06d460085a1033e0a343b78769103e1f8c0d641b588ea41e43f18769033e30720d8c095011a09cc83b41ad88ea17cc83c85871d8207620cfc053051a404a04ac4930c2602547a98811033e06b43f2847520f2320a0d6cdef0f3e0d7467391b11f79067e40884931ea6067c82181d8833f184c23a852f20f21f943f58def0f1a06ac76d81591086339c0cf8c4c8357210c652416384b2058a04acc1d0c2611d42f3859500a6404c04a8c8281f703ec5bc410d839e0b6c0a7830e81f7018407d8155001e33f40b982eb026903ee08680fb1a19052e663802081f7320c07d8c1d08ee003c0308cfd09aa3b5c68783c90fc63dd43b480191cae059c09a815d0295043668684930219052e2cf847719d209741d08ffb1a1d043600b8d0a81f7003c67e90711a1901860308bde8167054484a40a98a5e051c086406196f2018405480b3011a18cc60e40b3815202cc0db8d0c816702a403084930166232c71c875f0fca1d746868d0b03221da460e8c831a1e11dc029809d02ce20fa054c4932086085a030c06102962f7c5bc80a901f63e843ae8769036e06ac68640fb81f602a46748151036103ee0548429037d02a6054800f19fa01947d087630f16012c0da829703ee059c67480c307ad02a60078cfd0152179c00780fb0396320c136848b06363ef46b3911082972f7c03081bd16f2052c7d0875d0ed206dc0d581ac829707045bc814b036306c472f41cb8052342c8e78ce88383124c0e08b5d16a62df459f8031002e2dec10f8387075507060a581bf9cbe1d7c3f280290926343460e8c83002e11dc0298a131a163cbc0c88167107e0b4a0dec00f23bd067e9138d56815302a483883248153003c0cf8c8680c301845ef80a90a5e051c8928f8b02b63f820dbc493002e00a40a3800f183a342c67e847705fe3fec16941b58926085c032848b20d902a60548c82835b2df462c8175184101860308bde82af1da432a406180c2055c62a84750bce06341a88031206a01fc30981ad16f23f443b1878b0a5e003c2498d5702ce342c67e83a7222237e46b385a283670e9c77b85a282af06341a8800f0926055c0d68c5118b22fe45a9801708ee42940148c5702ce0bfc26a8f9118b506b65bc8c1d02eb14bc0818e6d07b63f443af87e50ec21d6c3ae87690062014c23b8ab100e241e41438ed282af003c0ab8c5120e231620abc00f1a1a0a5c0ab8fbd16e9055e7e887630f1614bc0078d5702ce37e467e406197be0674030800f04d205d40d68c8302ae411467f8c5104be05344a041ad835a06cc62b895f17f106ce7e881b18eba1da40d541ad967e257c5bd41759906271c007819f033a01840ba419fa08a05bc70d8d0082eb31540078d0d02ea11dc2898c1a82eb00c468582ff200e343a030c19f190611d403089c702ea3f443ae876916f206ae77a8c1c833f124c059417597f242545a94061801e09a407d80610c1e189c0cf817505ca07842e3813283531b1401dc561007606a43ea8451229d06a63fc803a81d7383c22880ea81b300c406c41a788ea304a0d0c0171a35067e0078c512102340a0cccf7701f1065e7728ea882ff1b748b686d682ef003c68d417199ba05b6007815f9eee335a0a9cf7701e901ee03d8e6881cb0bc4072414b82a22712098c00f19f904b656580868247303c6718ebb011904768278dbd1f59043630991228217003c66b40fd8d1e10f207dd14115d103e60078c2481ef003c68c40f5801e2f8a079c15f1c2503ae0a8905b032d02160b88353010903660a580ea81af3b3c6b184c681ab1b7c2c28579085903361a4856d03b902ee01a807e8173051c7f28d65052102de225851080c30fe4149828f04e20fd41628d97046237fc0308ef32202079c36680ba8167005c68640b1842a479412140a580a606ba042c157026d01ee29c918680f31234193407382a60e2a02ec4870341016e6eb82d8802b010400a402d862a165a00bc05d002e335c02d861b0b4a0214136802d1de6005c3778605043a42a4013405b80b6017400b8cd680b71234016805d002e01cc02d80850b4a187c1368fa500f2010411c90a9070206cc100821d0cf618146d08333060101e600b8027010900b602e8017005a) (ReplayFast.packedGroup 6 0x1fc0598091026711d40998b9d174205040d68ba682832e845ce81491e923a1c0b28b9b173e040c91241338282184c099414197de3a1c07d8bdc8167009c0ce80b18bce052a048c0b11d0e0242058c0b319e901fe013807f016205045d2861308ea05845e14141885e03ca058c0270162016c5f740b180fe00a423a814101620f8460140b18bce0f946168b911d7a3a1c05841418c6605040b1ce870119050601484750b42067c14686330ed6211c3af8e5f1f42141c56482d118ed01fe03f8141004d052e2438f7509aa14ec76089d300d2164c3258e9b0a4205f437c91d10226385a0a0c613085e0504079c6130b3a11d4014825f1fd6385415287650eba1d7c36186b9102e207c3a987e50d0a0b2c24b81fb001a1054209824b21fe1f743d8828b109e203c353858b0be101fe013807f01e605065d281338b4211d40cf828d0ede207c2f985871d8103ce1fa860f0c2a2fcc5f785470da63d241388e870e9a0bec099407f80fe016e234805a812318cc046407f80fe3bd4616407f8ed61d7c7e88c6b016a03ca013c19d004e01fc0488d6b04a605047c9809189260674013809100fd05061d290471495018e1fa816f07f6018c08981790032352a03fc07f092605ec7a9407f80fe3bec68c407f80fe2f8a03ace731a6e01d203fc493010201fc048c0e305d901fe007802908ea05ec0ec83a51f42051c89187650ec21d8c03f860f0f261d4c3ba878b1a3234742348e871e92023462f81031aae059c0488cef04c205041de800b095a435c53840919d0e02342348b0104e20b7c36991010b363b9c3a082571d96004475b4027804e02440a5800f184a11d430981d902c3058483c414b9f2603d2048c027001e257c61240278122003c07b8c250926009c0a541618fc61da40cf414b801e2f8c046803700a6003c0d78cee812302440a58fa0812307640078cb10122052e007875d0ed23bd461240fb80a606bc04640919fa2317a024c049208605dc024907100c2012404881d101e9024602480fb012207640148147016e003c1bc40fb9f12003c301409788d60adc2c28a69205d0246007907109260582024c0610092024407d809717e200a4007805308ee346c29d8cc318da05348db8f2e821b023468e8265070d02767968ef8812f025c048819d013a003c2498017014a346204ec029001e11dc0ce848d014a2c0404e859f04be211c311840106061bbc16082870c1219bc03d409d836a347204bc493002e003c0488049033a02745f28a9d012d027602980910092067400784770a76058c0a5852d0d7a185c24b87e50fc637bc3b4810d013a059c8cc80971796167c12c85be821b003c0b1814b0c2e04320b1c53b0c4610048ea809717c504360078477029614b424b87e5021a37bc4218bdc821b14ec086414b97d22a7c04b410d82e643ac8cc8085851202f47558269010a1ffc87540fb80c20244617800f01f6309205bc52d0d7a02dc17f40fb833a029624489d3012f088c244853b09aa3b040ea858d02260c8c866409180920674086809101f6025c007814b02ea029468f8f4918c102960528d2e8297003c5f38bf5014b11a405240978926005c297805308ee003c0a5802902ea3e840a3875d1e5e448c3b481670c1e37f414381cd1a32005c244822318d6058c02684c12232462426a8ec108b2025c21585290b1a043c6c4867109ed052e249801717dd0436024810d029632640298477001e06445f3802902ea051c6308f2f05fe013426081671a42109c78e853904210646029847717e200a40a38f2f05fe059c5c48d328297043402984770092003c0a581d901ea00a40a38f2f05fe059c5638d1c82970674024810d0322052c0d581b70052014c23b808d1f5a09943ae83870ed2068c04e41b7805212244e98c3b05a213042cf825f1fd632046e287650d8a074a0dac25f070d06ae014805308ee14bc0a391231e5e0bfc30781ab02ce16bc563848913a6088c637804d1dbe130476084d508b210ac7538097021e13da0d5c48913a6059c2448ac718de0b4488c84d51e95052e5e181ab08ee2ecc046804d098210ac2ac814b0c2e0f243f28def133d06ae244847713a62ecc168859f17ba09741d0814a8323003c0c881d902ea2f8a0c8c02b00a611dc0c8814d02ea3cbc17f81a382ce2e2464d4191978600ac23b852f0206050c0c883c902950646029848908ee1f8c3f387eb0ed21d6c3c68e57202601c40d18167050e089c1ed82c309aa0c74760414b9ff62fca086c19d0092043461780f902960d6c5d291c91cbe099c3af87e503223fec618414b983212245fd8aad009a02d40ad822305ce052a086cc2f001e309405f81bd011a06ac0b28c190d8a04320d5c1bd0356094c0468ba518063eb429781030ebe129c3f2816703222b1c61841ab844606dc0d5835b037a06d45d28c031f5a14bc08187651cda24e43a983db1fbe256a0dec1b7017e16bc0de816518321b144ac86dd180606fe297832c837b073c0db835b04d206d20dbc14d02862e720dac1ab12822e946018fd10a5e040c3af897b12721f9427784e5032226047178dab00ce16cc4b941ab84be2e92024cf930091025676080691ded01260ce80490129058e76f8c6a812b124c04a84451a36058600b8d1881f732642498017192d02562358095014b016c69740959a7e40e433e846b0912)))) (q (q (q (ReplayFast.packedGroup 6 0x183c30b87650ea6023468e8479078903ae0b0849301e6005c007910708ee009c035808d160200cc2cf8847021a0a1c75982271a8a15643118043022211e473286f108aa1822011c623004603aa043c4771032205c3b387e91faa021c0c7849682c700c44234093804e3ddc04940eb88f23da404640238de213640114093801e33bc01381630472058400780f3012603ac0ec861706dd058e0b0800f0102124c07980170506058c3078cef02c203cc013809303b20ca458080ee81d70584013826701d63afc1d241638102124c00b825f050625fc31186dd15a6260a011cd3500450586013816121e2054a0b0c027092603cc00b80fd08d6259a07ec153004d03ce0798e3b004d03ce07e80a50216029407980f902c2058c0bac47501210586052800f004e3f8c5f14157819a04a4366820a81e7009c24980a501e607640a5c17100d608d2079c0f3014a003c66d800f01e6029466c800f01e602940a58c250c2614bc82787e51bde390413f846b07d614bc82787e50f3e003c64e8ebb04a637ec0ae82548297003c07980a5181602944af80f481e703cc07ec0a502ed03ce0798613014a03da07dd08701f6211a079c0a501e635ac13784750a5e003c24b87e51c8237bc07e8c2704fe305a07ec4750a5e125c3f2879f001e35ac13790f101fa32e41208cf481fb11d429784970fca37bc720800f04fe33ba079c0a5001e03cc23a852f092e1f8c3b480f507c2000487b40f3984e03cc5d140fb800a3bc2079c25f012d031602f8c06812f421c3af87e50a5e125c225844d012d02967bb8026812f009c0219087028e310a02ec59b1c0d009e01380fb01fa03cc0628477014a025c20f849300ba085c5ca8f7516c213540ae81571dae1da41d387e3079104ce1378f1b002245fa062c0a500ba03cc00780c510222d02062c0a5018a025c02e80f3026641c40528b44826720445a440f381e6467a04bc133012e01740ae80fd0c26167407d8475029641e43f287e30f3e1da414689d52026059c004916f026d055e00c80511e7e04d20a5c47503b20a347608f750b0e01446548f59013d04ce0528133168903f607e80a5172504ce02e8811012f003c05280fb01fa124c06280f3170a0764071809681fb02940078b8301e63d7402e40f381f6017406280a5004e107c24980fd08de124c8218f7500a21354243816f01e62d8459a8b45028e3f9401a80b708ee1d745cb85391f9d03f659a8493002e107c01a8b611f3e1d7c3f280fd0f022e5207ec493002e3dd403481b31d8100867ba80690022006424389d32446056c1a982e70041017601380a5018a03ec02e8cc1083e2d8414a841f0926085c099841f09262d1423b859f04ba0e847fd83a6812b1b144ac405d814a2e540ba819d004e029407d80fd16c2107c02e8295029612cc04a8b92829706c45ac405d8a5e3e8c8c08167030e34dc1ac805d059233d40ab89d480bb3e8c0c38159016a0114007814b0292191c0bc84ad02c2025402e8b98812b14bc04a417996e247420bac0270926107c10b80fd08da05be0cd8e811ee905863c08e6f1475052e0d88b8481fb03ec0528027083e03f414a8b61166a05242978493002e3f943b187a11726097c362912b1c05050689585c081fb009c20f8141052a009c0528b3501fa2e520a0c027083e0a5407d80a5004e2d840a4800f091e06148688d370a52050426a8b328283123c0c28529029613540a0414b940a124c05d814b0a72288a0a5c48f030a0f0a07dc0fb004d03f65508b4481f7107c2498513042d03160528b6c81671a3406240a982aa3e62052c447004d025e599895f1681023e582809e80eb097c70a40498d2203f2013c02700922db2030d0eb00e90126013810b0092009c6684049a086012202dc4690b523b9c1164049804e016c02480371ad6124c00b819d011e09f202dc02700b6304c059804880b7009c02d8049006e124c218863119c2121c664819d0d8a26dc047809680b701246b5827b04f2332407d8ce2809302940248bd5181e11dc0148493002e31ec0a390a507c2059c6708b8922c9012602480a517aa00a402d80611822304c0548bfc80c30124014843107c207e463e404988ee069a013c027009201820a0c00f170d01860078b82809301840139043009102c60a3814d1695012602480b1006e3e4c5ca813316e60e545b04133892603ce00b8b928163012405880a5166a2e540798b930c2e3fec5cb40f397262d1423b8b6104be4382052c19d014a052a058c493002e2e52024c0b3033a2cd402480b100b603cc2978b6081e72a1423a905501e62d644af8b4481e7121c78e816701e6274c16840f388ea125c3f1876913aa03ca08ec2df0b4615cc78c40f3968e047459d40918b4218b203fc0511ee90126024851313be059404880f30c2a184c03f8b99037e2d8a03fc0490a26024423a846916ae00c40cd859b00fe2d12079c47500b603cc7fc8b5b206a2d42079cb63206a2d62048c04913be0594595852f129e02444aa86150a722ce2048cb3100b62cdc36289590e761b7203fd1352379012602685e709820244215402780c2012403f9043004d01fe013807f016734fc2f38090812b413c7379212812302547ba407f804e11d403f80b3026600a404880f30c26473c1f08bfe81e7009c048805b18590246013807f016604cc21780f3004e) (ReplayFast.packedGroup 6 0x3b600a80fc81271bbc311848d0c12278c72583ef0d3e1eb200ac01519a20054095816c802b03b400a812b188d00560768015025606e463d401580720054076812b039a346404986210ca1024e70087630f4204fc04941cd802a03b40958ce1027e38043ae876900ae1d8c3d08537043a024e2598f7119c9022e29b84830116116404940ed835e005401c810b206206ec07c80b91c021d8c3d0875d0ed204fc7bf816709662b1c0ff4015802a48640958bd48127015c23d87690fb23dfc6a98167050e03b200ac171002a008c10c8093037d00560118219002900e60e68f7700722dac095c6251af100e67bb8b93042a3ddc01c812b169e38fc0ed8b648257073401c82151eee06ec10d8b4d1f5612b426a85371eea13c42798067068e04aa10dc215007238fc04681db84ca170a0e6c0fd02da069c01c840d042a073471f808103b609948d341cd807208540d781bb01f2122483585871c7e10bc700813f0eca108c40b87930ea612c425b81db04ca43cc2cf81c50a9a3f4c2e086a5039a1f6c0c742159eee2de47bb8b93042a086c01c82151eee2cb45948561165e189410f90c91655087e75487d30f4212cc0a18f711ff62ce201cc0391eee2db210ec6210135086e233808b1d8217e41564211998a3b0201cc2150c4a432487e8b790422085487e80b1010200e45ab90fd0c4a12cc5c98b61211a1d743b18f750ed21e8429b80511ee2026c5cb42159eee03f2108c21121fa412c59a4211a1fa03f208cc0110032046479a408582e6067404240758b3e01d204dc09b2195083e3128acc81bb11a406e420d82ba09d44e6420b8932026e22c86210a7a1bbc420809b0cc5035615b80d4840711642d685ab097a10b2100c48d056907fe7b880f683fb3fdc1cf9212811f3124000c47d051a27f412f80050002023a0fdc28d13fa097c0028d55210d077e09f81de83f3193c68541f7812202320fac091197107c655081be83df35cc88c41ed9e7a395a0f5c167069643420f4c15d037d024e0d7808d0126069a06ac04f01a9024623e80908353098c0d44063930e018a0d2c1a5058d079e30e8016832b05240ca40f1a2ea03c2042c08521d50476234811c83cb05b40dd81a6834b119400b400f801e06920f1c00f07bd07860078a0683bf003c4b141db801e32f20ecc00f1501075e0078b1283a7003c69441cf801e34920e6c00f1615072e0078a828383003c58a41bf801e33ca0dec00f17d906de0078c94836b003c58b41b3801e2c3a0d8c00f178106be0078c62835b003c58d41ab801e2c620d3c00f1a45068e0078b8c8343003c689419f801e34aa0ccc00f192506460078c64831f003c224418d801e333a0bfc00f19bd05ee0078b7682f3003c5754177801e341a0bac00f19f505b60078d0482c7003c6294161801e319a0afc00f18d1054e0078abe829f003c61c4131801e3112092c00f1a1104460078b8e821b003c696410b801e337207ec00f171503e60078c9081ef003c69340f5801e2c32079c00f1a2903ae0078c5c818b003c5c040bb801e32d205cc00f1a2102de0078cd4814b003c57c4087801e345a035c00f16bd01260078cae8077003c64f402d801e2d9a013c00f197d008e0078bea803b30a4007c0271c76009c0cc80271eee003c024801d001e021a00ec03b004600b413680270472124c03580a5201a361c00d905f15420072052c06b0076008c016826d004e3f8c052818d15c202ec7bb800f031a008c1d28c5f1a3a189c05c40a5804e086c249802702e2475c01640978ab246ca043c15f004d00ee01380231fc6054a016c02d0926009c0078023002e00ec7bb8d1a8093124c0d08022807705d4046402d804e3ddc249802702e2008c7f180f48047029407b80271eee003c0138e3b184a009c7bb810b004606740138239008200ec00784770926025c0ec8049006a405c573859f04be3fac4238d1b0ebe0a1c3f283c91a3a188c1d7802d1415008e01184931bbe00ec0078023081a441c04b81d9010e185c67e8d1d1c7e125429c89a480f701ec3688748810f003c2498087016e38fc4cf9000816f008c67e4097801e008c0dd8cfc8127098c259814f0351005676d826b002900ee013803b02d900f67eb823e807703f401d826b004e3b6c10c8015004d00ee035802701fa00f40118493081a3ddc04981d9011a00ec10c801c807738fc013835b0d8a098c0a4803b095a12cc2208c5f023e2b4403e88151365024e01381250a763e72035c0271eee012601181308067390473e4023814a003c66b80271eee03cc249801701ee009c079849300d6058404980490046475c13482391c762ab4601825f001e025c6128617044639440888c30804701240b08027092601ac71d80f3002e097c0628f01011a300c019859f1f5a051c05b876518621d4c01140c5804e38ec07c804981260584013849300d603cc00b806d08ee03ac0e7823904d2043402f82231c5e01247808e51018a15642bc84e70b3e097c08884e502c6051c29783a11c0628744f986c3045d058e0408c9b1f6e14b47018a1f02fe2b82088c0270c46076c5eb410d812603ac013823902c2003c23b859f04be475c0ec83a1012e183c1348b011a3a2f5c168828702c6317a075c0271eee03aa011c05f009238bc2448043004503ae0b0800f004e124c0798017220e03ac0ec8097210e)) (q (ReplayFast.packedGroup 6 0xc3418c806f014901ee0a38015006e15f404a807b035e38040498763095a1e840ff4093802a15f403d80c1006e38043b2875d0ec6205c3d0809301ee452c225844f01c2156406840e1a296114435e825f0b81024e70087630f4200c400a857d00f6024c0a3803702ce03846ae80f680f714e4377862307ee01ec04540e19daa3cbc03f80c48183024c0a38015006e123423d80c1039638d40b38ed48183005401b8095035e015c23d8147002a00dc0188e011e5e1d8c0b387a1158e0304700875d028e015c23d80311e5e059c5638411002a00dc068855901ee14c435e825f1c050346215801304be04ec09a8397073625e44be89830b621412049c015012600dc02a4093802a0df47bb8147006e15f404980eb014a3804044825f0ec611643d0808b010e14c435e83e71ee1024e00a837d028e00dc246847b00ae024c0a98e3500622b02049c01506fa051c01b80170afa022422c808b012607840af90870a621af43b18e030f4215640684093802a15f404484590116051c01b8e010ec61e8404980c1895a07fa049c0150afa38043b288170112116404580371bee156412f859f0b821af407b4033802a00dc01980f9006f118c6a84033802a024c0118037037e052400a846b0402005c24680c10d2207040e581531c6a38c476b81670a5600cc0d640c1802a11ac15685ab030615f47489038812b02d4260804d0afa488c0ad8f1d07a22dc470880e90302392c08783890722084c15d4093802a005c011846b21e2259a045c0931dad022602182ad084e060c7af405d82ca1b744ac40338206355c0f68787089600ca01cc32b1efd00967bb804b0a16135429d811b0a323b047ba84f923a2130c6cf81190d3e0a04012401580ba01e400b80390102005402e846f0912274c11184d503363b047ba86010022019c2948187033a462405a82b3063e043c060403d816a00fc01e405d80ba0224045862519a1022e02e816c80eb110c5c9405d8112017401c860f03ce18943108ce119ca00d435e807480bb02240f3803900ba0794085405d891a00e401a808903ce08ac3078081002a40c480b821701f2047c23782a9012a201c0a38a1300b902260d2819d0112334404480151f3600e408580e11a32022c01c40e181c2335a072c1b902e1022e045875d1fca325a070c25f202a022c3ae403d82b63e2c01e4089811243240f28038813732147d08b7a811302246bc816c811300e404482170a6e03940708c8b028e00d47f587630f421d743b4825f1706014c04d81f31a3a108435e85311c0503960ed84430eba3f945b04089802a00e40408d7908de40c407281bf04ce022405c409389ae024a044c03502a202243b1878b0eca1f0409680f9016a059c0ca8ac701ed03966bc9017023e0252070c071170902568c4815b01ca0aca01cc0391f36005202ac017034d00e601c801500aa487c5ef405582da00e62468039002e079c2328e88807300e402a8015021614dc2338045231212340ac80b5055a08045309129027238c47348391098639da03cc537091a084202acbd5007300e402a8015243e069c00a921f01f200547d18181030e056490f8045033a110c03c84d517b23b5c07081bf0dba052404a40e1816a0b9c07a831e80f3005490f80b880ab00e400a921f00aa01ac03c81a280ab056466380b5027201540894079802a3e8c0c08159198e02d490f8045033a01e40e680550396031426a8bd9021e0c7c15180e105ce12b417481bf005a05240d440559eee01520e6c159198e02d409c921f01fa044e2468f77022501e600a921f085e073407e805582b2331c05a8139008a047c10c80551db63c541ac82ab061201e20e6c015243e05642178cc7016a04e424680fd0227394c10c845906b234dc3258caa807304ac011402f866e08fa00ac1a5005e342c0178c55002a00bc66890e502d900560898039002a00ac017816d13c2020c3b187a10eba1da40298625011633f41058dd102ce3b542258c831cfa343a01cc039022700bc66840398226155401c4113805e2f7a01cc16d005f00bc635802f002a00e42898070807300e40178015022601c464b84d51c021d8c6e88ed70f16059c83f8d308227073401c40718886346201cc1a7005f01c401c802f022606ec6234113988e14fc1078bb2807301c401780150226311c040803915c2110c7e68c5f0ec613543d08dd11dae059c6378d5d1da9044e038802f022614dc1078c46822700bc5d94071835e00be0388215037600bc29b8015091a01b479084430ab238fc66b84d51eea088c4e981d50022006c033850b063e044c4e084f90676081210ac02f002a01c429b848d00a612cc7e8814d0eba1d8c22187690f42082c10881f399163dc468e402f802a01c401784430a2602e2017c02f00a603e422181031c0202e42598f2103e61d842ac8e3f1eea0b5c3ad838f1e8901c603881cd8a6e123400a81cd0423135410841cd88862f8c1078cd680e300540e6851309aa12cc01780531eea008c07c810302863b5c07b86bd0a623dc43fa810b0fee0f743ad87750fa206fc03880031d5209bc1138c051d99073600a806d042d03b60c090c2807306ec61d4015802a2de400a8b93002a00e45c180ed039a00545ab82151bd22db210ace010eba2db40edc625011507360e6801516d907360768483002a189459a84671d11) (ReplayFast.packedGroup 6 0x7dc00a91d71eee00c423e802f000e03ac03b811f007900c601780070062051c01f81fb1eda06443b58e870ebe3f340b1403f823e11f4017803d851a168407d825b1f1606fa018c05708fa00bc003814f023e0a347c581bf02a2096c77e809e805f3ddc017800f000e31b40178bc70372003c6f380511a1a346c64c803508f6051c79781671e3a024a017c015005e414c6f38051006100be81284650372001c61d81fb18d50056017803f007a107c00a80071896193c61f403d823e41bc01e803f005e107c00a809923f240543b28753024500fe01f805f011e047c79c403f807e023e0038c46807f00fc88f80e5005e00d420f80151992023c66d8c7f08f6015c0a28f2f02ce024a047c08f1991024e240853703dd023e550802e807f447c017841f002a06fc550817e805f001c01f802f19a212bc7d989ad0972067455a848101b6023a017c18d000e00bc098403f801e001c0498161024a379c01f811f0982006403e8df701ce0df40694093801e334c0078007010b12bc636402f823e00fc1148de70982006403e802f01cd009e77a8a870ed5001e0078007004e11fc05f84d50a6e374429083d900ff3dd40088ec109aa11fc4e9864900da47443218e2d09e101be760847f13a608ac315806e80eb12cc7548e27000501b67b0843880c311fc232849a8087003c6474027801e009c0308c99000e009c8ec80610002325a018c0430119009e0038bc7004e021404a802700da00c47cf875d0ed21d943a980151a0211f41468f111dea027c65691ef16e901b6013806d199a00c47cf875d0ed2354c0078027013228a4036cbc7000d009e0368027011a107c00a84b31f5607e46974027804e01fc700875d0ed2110c20f801509663c842ac80751eda2e52013ce010eba1da403f841f002a009a03fccd700da107c00a84b31e4201fc0498e3f03e9024e68f8fab197501fe20f80151a3601b42598f210ab201d470087610eea0b343ae87690ece3bd42078b8514fe194c0c7855b0abe13f427f87da80eb356411c8f4500fa0b5c49e406d800e01b404a896919ad01b6700875d0ed2107c00a800712d2336c013cded1aa5001e00781cf000e018407c4007800e38043ae876908fa0a3403f809e800f009c700875d0ed2024c04c8097013a001c05b81e31aa5001e1388e010eba1da409f847d00ea0a347b6809f018a02ec003806c813b07c401340978c9e009e03a802702f602547bb8174812b0a3408a4093804e024c5738094812700040bb406d847201b2013c0931d0e07dc013404388fa0a346af8f10804f01d4049800f00c206dc0da81ab022204fc0ee8e87008603342ac80270e8212b406c81bf01ba04a41aa815701e6147c2088057013901d603a800f1dea073a049c00f00c2024c0e98199012b38043ae8769012a3bd40d14095801e074c1468d531eee0682049c00100f5022625c8f3080c301840078093039d01ee00781ce80c32f1c04a80890a8a0184029807b21f212848128d0b0c1e167404b85f50dc605cc62740978112003c04c859480f70254044800f013228a403d4095811212040078af51a190226044809380c235347e8408b837634ba044c00f00c2110c2898d1a810b003c686407b80c211f46fe80758ed61d7c7e8406f90524742030c06f00c203f40a5816c80df06e403090c708c62de2030c41f002a018403781bb033a01ec0d18a8b0a8a152403a8b8508fe374426a8f751d8205f429088291e6901ee03790f900c203f2037c06116d901b67e687610eea00c42598f21012e033a030c40701c901760e98f530341015608381b6809f3a1400c806080730e5c73940338ee61e7c7b980ca801f0054019800f09062bd2007c10b002e069c00a848d006614ec0768ff102e638a426885270de6144c01c8cb100ba00a4007802900a605cc12f8e390eca1d743a980b9011a104402a400f891a05cc71a857d0102013c04282311d5610ac8f981af001e12b4057823d1fa20b5c417405d891a00cc0b9853b1c6a00547f880ef01f901560e2874f07763f4a01cc015006600de7c98022806700545e3810b002a00dc07c8033002a00dc00b8055037e00e4036805d034606847d08f7509aa1d943b180191dae1f043c5819f04b6065202ec015006e01540df8033028e020413390870eca1d8c3e0878b00ba005401b806f0d223b5c0d6406f8066005401b8055037e099c8438765102e1b140a380810afa01bc0b2804d01ee022c2cd91bb040501be01b80170afa12344a089590dba022c141845901a901b60198081002a00dc01c8055037e051c00b847b00da068c7d08ed50eca059c3e090d1158e0d2c0cf83dd0d82096c1c2406d8066020400a803700aa06fc0a3801704ce1b14843812d0eca059c3e090d1158e0d2c36e838512b2064c0b28ff7009a436a01cc015006e01540df8033028e020400b857d1eee00e40d080a504ce022484384590eca1d8c04587c10f16021c02ed21d03d6030a01cc015008601b401b8055037e00cc0a38081002e15f403781c103ae06cc044845901161b740cf83dd0d8200e402e816702d202fc26080b5023e43446fb80e706960b5c06980c7070627ec4e187bb065e1da40848d5302d61de2037c1470102099c3629087025a1d943b181670f821e84868834b070a064c0fe40558066005401b8055002a00dc2be80c100f6))) (q (q (ReplayFast.packedGroup 6 0x760e780011ea602e2006c00100120674023848f011214e47189043001a0474033400d8002000c0238055001a006e07181ce802b00ec7a981aa801300040e88008801b01740004009806e000e000800d0c56150c0018008801b04ac00640098002150c315819d090a002402381851ce6390c3e68a0500ce02ac097839b002200fc059400b830a002a006c0010a6e014a005c0ab052e014a004c1890001001e000848f00a247fc0238165030a39cc72180391c6a0e4c008801b077100161cd8f0a8003000400e8005243e002a002c01d000a4764004400580020074257802b006a00b400686bd004e005401781b90b3a010400381471c0e001413290530119009e018802500020074257802680630074016800d0d7a0004257802b006a06e400381470a6201a2016c01d1cc60012013c079004d00060008d790039000600e8001002a1894002400180020074314800480030004022801c800300f4000802d008e001c006802b0a6200c425985150ffa1d9c00e92191fa2002a01ecbc7003900c600e813d029a40ec005402d801a1af400440278062110c0154015803a0094016804b001a14f401e802708860054018402d805a010c005825f005e00b430886bd0b3a009402182af0015012e00680458c560012016c045001100965b6805f172600b40128d79009e011c012860f0c5601ac12f80610096015c5cb406b978e0092034c59f04be42343b28763102e1e840a04067830a045c502405f80be2db2027c04f1669017e4b480fc809f486407e403d807a432a023c04f000a013c02380430015011e02f848115ea013c02f90f9008e00aa030c03500522de202fc04f0039015e2cf91a880a739cc1e98a0480a3062c8a1404b827a3e0c0584049891e120400e404783760022022c00512d20072021d21900390106308800c807f1a7c1fe403d88c600aa01dd141014900de00e8e3b006700cc0b64025804a03f2019cda920860072000c00117f500c60008c24805f0004617402d80022d12015c0011839009e0008aaa804b38ec00ec0010039003e1e98e72801b0004618400b80022e92004c0011859001e0008c02800b00046074003890a39fa000c0012432000a000c005000600045e38bde800b001c018800f00022fc4000819d0006002473181b900162fbc54c8bf30b3a184435e84810a6e03b40068bb315c212cc0cb8f71201e1fdc0208d5904721dd43e8801b000a01f2006c96f030e3a52004c003001e0004006819d0012005629b848109aa3a6c0368521030e009a003c001000e2f0a006cbc70005002e8ec800280132f8c0008b3508862f7a001c00300f5001607f80748007000c3b580051eee3db405c400580061dac146847d1bfa0092001c28d002a167401780070f3e001400180f8800b01148c0815906963ff41264003835e00bc00a8def051a1e7c8b4802b0ee6167423e8003037e1b1412e85c11ef609341658559000a002c00681c3038e07241a7834d08a613f4046802d05ae0022016c143019e032425984b5020204140bc82088013011c103826b0215000e0a1802f002a37bc146879f22d200ac2ce800904a60afc024803b09660864001802c801300bc04c815d028600546f7828d0f3e45a401587cf0b3a11f40078f7b049a002400681c30696114c09c8137002602f40b380a30eda1e2c019827501ae272c10682a10966140410c8d5702f500ce0248e3f1d5100ae2ce846b1a7e156401585c10d8a06fc90d9077007500ae129825d03d237ea001c02b0206000a00ac1a7021600bc7f1801508da003c0b78216804b1684146847d0ed6206c04f8f6d014201440628167090e135421f85f70041000e3cf87730006032c01980af001609441a5836503d204e200ac10b1df600ba003c007002a00ba003c0150216003c29d817302aa009451f800707a6313a00aca0f002a00c60008bd4802b003c01b8031002a110c0008be2806f120429d84d509423a6c290817d00dd00c60dc80011669005600a8bc7002a000401b402f8002008a00ac01502d9009620080a8802b00942338014804f192c017807e804b001c00ac00117bd001e0aa8e450731000600391d90001001e00381af002a009c0ec81cb23120004012847d1f3601ac0a3828d0b42024407d802d04a6096c02581bf22da056c7c591251e3a41644a189db01e1009e0128f9b004e03e2010c487078500060128021000200545c94021804a00c401e80211f36009c0cc4021807a3e6c01e8031007e067422185370902009423e8e9502ce2a8476a8cf5028e0084646403f807a12bc00a8031004a353404d403d8062001c63540318002009600780251a3601ec29b8481000e135476089d3094208ac6e8852107b2474471684f9024231b2017cf7500d212044e984d50a6e374429083d90df247440878e16804b01ec003808500f614dc012802f005211ec0298481000e110c62c81471e5e059c74a4025804a00be00a8b94804b009403d8007010a3432012c07b090214dc64c80251ac2022a012c02f1932001c636807b0a6e018400a807b1eea01a4760853709aa046c27c8ef70a3212b424089d3083e02043248df5004a34bc7d5808c804b135408d84f90a323dd40338069004a3d140be80df232a366a017c07b090214dc0178443008635840dd8070805f001c6258f9b18fd0056007802f039e) (ReplayFast.packedGroup 4 0x1e0c28000800b011c001819d000a005c00a800108d2123c044805b055100160008005001a1b7400181bf0012003c71d8025001600440de8199033e0f743608959132e39b40038073066a03fc05a804d1f01002e000800d0a56123c00540118002000c00480f901c6123c0c280ab052e073a007c151029206c2003c00102ca1f32002c001000e04cc00240078002061400340058006001401140078002214c00e4005800200147c48001000e001414b8003002e38ec0128029001a003c07c81df01061d8c3d080f7017202b40d380110d7a3dc4221853104be380c2568fdb02d9003e82e8000800f0004838800581020014000905d030a067400780070269003e00081850032415a002c001001a0614265801f05260a3c0028065004241947b5400580020204265800f000a2812007c001001a003a002c001008e009c0018055003e0a3c1498185002a123c0ce852909ae1374271831f07e600141558126800b00040018e3b134e085c00280130e82006a002c13b000a04d200fc001030a123c023800d1bf202b40138019027604d400f83d307360e5c4d38a0509c614a200ec001000603d4031801c804f00040068003004e043200ac0150001009e7a980868037000400d81a6801b003400080031c76061429c8e9b042d00360008cb70019)) (q (ReplayFast.packedGroup 1 0xc221800a8007003c5e3800c8003000c7f48000801f000c668400d8006042a005c00319ad002602c8000800b029c0004003800238ec00280030065) (ReplayFast.packedGroup 0 0x10092000c00380048007002401240018006003403c80010007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26544 : (runProg 6 (evenMask 217) (s26544,get4 s26544 0) p26544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h46 h47 h52 h72 h77 h85 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u109 := (R u111 (R u101 (R u77 Z2317 77) 101) 111)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s26544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,Z5420,Z931,Z931⟩,⟨Z1652,Z7072,Z1652,Z1652⟩,Z2843⟩,⟨⟨Z247,Z4108,Z247,Z247⟩,⟨(R Z1145 u85 85),Z5998,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u111 (R u101 Z1986 101) 111),(R (R Z7440 u52 52) u116 116),(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R u121 Z2982 121)⟩,⟨⟨Z566,Z4604,Z566,Z566⟩,⟨(R u27 Z1371 27),(R (R Z6588 u52 52) u116 116),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 Z2330 46),Z7739,(R u46 Z2330 46),(R u46 Z2330 46)⟩,Z3267⟩,⟨⟨(R u111 (R u77 Z763 77) 111),(R (R Z4810 u8 8) u72 72),(R u111 (R u77 Z763 77) 111),(R u111 (R u77 Z763 77) 111)⟩,⟨Z1521,Z6848,Z1521,Z1521⟩,(R Z2591 u116 116),Z3462⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),Z5494,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1726 36),Z7135,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2893⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4288,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1197 u85 85),Z6102,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2062 u72 72) u100 100),(R (R (R Z7508 u24 24) u52 52) u116 116),(R (R Z2062 u72 72) u100 100),(R (R Z2062 u72 72) u100 100)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u108 Z607 108),Z4692,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1395 27),(R (R Z6694 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u111 (R Z2429 u109 109) 111),Z7796,(R u111 (R Z2429 u109 109) 111),(R u111 (R Z2429 u109 109) 111)⟩,Z3283⟩,⟨⟨(R Z801 u8 8),(R (R Z4880 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1539,Z6890,Z1539,Z1539⟩,(R u37 (R u21 Z2716 21) 37),Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u116 116),Z5574,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u36 Z1819 36),Z7205,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u121 Z2931 121)⟩,⟨⟨Z471,Z4368,Z471,Z471⟩,⟨(R Z1251 u72 72),(R (R Z6218 u52 52) u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2158 108),Z7545,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u46 Z3174 46)⟩,⟨⟨Z683,(R (R Z4753 u8 8) u72 72),Z683,Z683⟩,⟨(R u91 Z1427 91),Z6739,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u111 Z2471 111),Z3308⟩,⟨⟨(R Z829 u72 72),Z4989,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1566 27),Z6938,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2778 u38 38),Z3603⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4000 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1112,Z5796,Z1112,Z1112⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u109 109),Z7263,(R (R u101 (R Z1904 u69 69) 101) u109 109),(R (R u101 (R Z1904 u69 69) 101) u109 109)⟩,(R u57 Z2950 57)⟩,⟨⟨Z506,Z4480,Z506,Z506⟩,⟨Z1330,Z6498,Z1330,Z1330⟩,⟨(R u108 Z2253 108),(R (R (R Z7682 u24 24) u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3210 u110 110)⟩,⟨⟨Z711,(R (R Z4784 u8 8) u72 72),Z711,Z711⟩,⟨Z1503,(R (R Z6789 u52 52) u116 116),Z1503,Z1503⟩,Z2560,Z3375⟩,⟨⟨Z909,Z5172,Z909,Z909⟩,⟨(R Z1628 u24 24),Z6998,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2803,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,Z5431,Z935,Z935⟩,⟨Z1656,(R Z7108 u24 24),Z1656,Z1656⟩,Z2856⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4136,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1160 21),Z6018,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1996 101),Z7453,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z589 u44 44),Z4628,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1380 91),(R (R Z6614 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 Z2342 46),Z7746,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3271⟩,⟨⟨(R u111 Z768 111),(R (R Z4831 u8 8) u72 72),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1527,Z6855,Z1527,Z1527⟩,(R Z2616 u52 52),Z3471⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z5506,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R Z1761 u100 100),(R (R Z7148 u52 52) u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2901⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4312,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1229,Z6138,Z1229,Z1229⟩,⟨(R u121 Z2100 121),(R (R Z7518 u52 52) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z611 108),Z4708,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1399 27),Z6714,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u111 (R Z2434 u109 109) 111),Z7815,(R u111 (R Z2434 u109 109) 111),(R u111 (R Z2434 u109 109) 111)⟩,Z3292⟩,⟨⟨Z807,(R (R Z4885 u8 8) u72 72),Z807,Z807⟩,⟨Z1543,Z6902,Z1543,Z1543⟩,(R u101 Z2734 101),Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1044 21),Z5584,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z7235 u24 24),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R u121 Z2938 121)⟩,⟨⟨Z480,Z4408,Z480,Z480⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6340,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,(R (R (R Z7639 u24 24) u52 52) u116 116),Z2170,Z2170⟩,Z3186⟩,⟨⟨(R u46 Z687 46),(R (R Z4757 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1446,Z6746,Z1446,Z1446⟩,Z2481,Z3314⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5083,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1584 91),Z6948,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2791,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4020 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,Z5869,Z1132,Z1132⟩,⟨(R u101 Z1937 101),Z7271,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z510,Z4512,Z510,Z510⟩,⟨Z1347,Z6536,Z1347,Z1347⟩,⟨(R u108 Z2261 108),(R (R Z7693 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3236 u47 47)⟩,⟨⟨Z729,(R (R Z4793 u8 8) u72 72),Z729,Z729⟩,⟨Z1508,(R (R Z6802 u52 52) u116 116),Z1508,Z1508⟩,(R Z2565 u52 52),Z3382⟩,⟨⟨Z914,Z5179,Z914,Z914⟩,⟨Z1634,Z7008,Z1634,Z1634⟩,Z2811,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z5443,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7115 u24 24),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2861⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4188,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1181,Z6058,Z1181,Z1181⟩,⟨(R u101 Z2000 101),(R (R Z7464 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z596,Z4652,Z596,Z596⟩,⟨(R u91 Z1384 91),Z6618,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z7772 u52 52) u116 116),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3275⟩,⟨⟨Z783,(R (R Z4847 u8 8) u72 72),Z783,Z783⟩,⟨Z1531,Z6862,Z1531,Z1531⟩,(R Z2641 u116 116),Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1016,Z5510,Z1016,Z1016⟩,⟨(R u36 Z1773 36),(R (R Z7169 u52 52) u116 116),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2908 u116 116)⟩,⟨⟨(R u1 Z408 1),Z4328,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1236,Z6166,Z1236,Z1236⟩,⟨Z2126,(R (R Z7527 u52 52) u116 116),Z2126,Z2126⟩,(R u121 Z3144 121)⟩,⟨⟨(R u77 Z656 77),Z4724,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u27 Z1403 27),Z6720,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2451 46),(R (R Z7850 u52 52) u116 116),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3299⟩,⟨⟨Z816,(R (R Z4890 u8 8) u72 72),Z816,Z816⟩,⟨Z1548,Z6909,Z1548,Z1548⟩,Z2758,Z3578⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5606,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1885 37),Z7248,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z485,Z4428,Z485,Z485⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6385 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u111 (R u108 Z2197 108) 111),(R (R (R Z7648 u24 24) u52 52) u116 116),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3197⟩,⟨⟨(R u46 Z691 46),(R (R Z4762 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R Z1470 u13 13),Z6753,(R Z1470 u13 13),(R Z1470 u13 13)⟩,(R u121 Z2519 121),Z3319⟩,⟨⟨Z885,Z5127,Z885,Z885⟩,⟨(R u91 Z1591 91),Z6958,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2795,Z3635⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4036 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1136,Z5954,Z1136,Z1136⟩,⟨Z1958,Z7291,Z1958,Z1958⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z531 27),Z4536,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1352,(R (R Z6555 u52 52) u116 116),Z1352,Z1352⟩,⟨(R u108 (R Z2270 u100 100) 108),Z7703,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3246⟩,⟨⟨(R u77 Z753 77),(R (R Z4799 u8 8) u72 72),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1513,Z6830,Z1513,Z1513⟩,Z2577,Z3390⟩,⟨⟨Z922,Z5190,Z922,Z922⟩,⟨Z1642,(R (R Z7032 u52 52) u116 116),Z1642,Z1642⟩,Z2827,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z5462,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7124 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2881 u24 24) u52 52)⟩,⟨⟨Z300,Z4240,Z300,Z300⟩,⟨Z1193,(R (R Z6088 u52 52) u116 116),Z1193,Z1193⟩,⟨(R Z2058 u100 100),(R (R Z7484 u52 52) u116 116),(R Z2058 u100 100),(R Z2058 u100 100)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z603,Z4672,Z603,Z603⟩,⟨(R u91 Z1389 91),Z6624,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 Z2415 111),(R (R Z7791 u52 52) u116 116),(R u111 Z2415 111),(R u111 Z2415 111)⟩,Z3279⟩,⟨⟨Z796,(R (R Z4858 u8 8) u72 72),Z796,Z796⟩,⟨Z1535,Z6882,Z1535,Z1535⟩,Z2646,Z3510⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1027,Z5529,Z1027,Z1027⟩,⟨(R Z1813 u100 100),Z7194,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4352,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1245,Z6194,Z1245,Z1245⟩,⟨(R u108 Z2145 108),Z7536,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u46 Z3166 46)⟩,⟨⟨(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R Z4736 u8 8) u72 72),(R (R u77 (R Z669 u69 69) 77) u109 109),(R (R u77 (R Z669 u69 69) 77) u109 109)⟩,⟨(R u91 Z1423 91),Z6730,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u111 (R u108 Z2467 108) 111),Z3303⟩,⟨⟨(R Z825 u72 72),(R (R Z4900 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1558 27),Z6932,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2771,Z3593⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3984 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1102 21),Z5749,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1892 101),Z7255,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2946⟩,⟨⟨Z498,Z4456,Z498,Z498⟩,⟨Z1319,Z6390,Z1319,Z1319⟩,⟨(R u108 Z2205 108),(R Z7657 u24 24),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3206⟩,⟨⟨(R u77 Z702 77),(R (R Z4766 u8 8) u72 72),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R Z1495 u85 85),Z6761,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2541,Z3341⟩,⟨⟨Z901,Z5158,Z901,Z901⟩,⟨(R u91 Z1598 91),Z6982,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2799,Z3642⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4068,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1140,Z5986,Z1140,Z1140⟩,⟨(R u37 Z1970 37),Z7409,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z555 91),Z4552,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1356,Z6572,Z1356,Z1356⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z7729 u52 52) u116 116),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3259⟩,⟨⟨Z758,(R (R Z4804 u8 8) u72 72),Z758,Z758⟩,⟨Z1517,(R (R Z6844 u52 52) u116 116),Z1517,Z1517⟩,Z2587,Z3432⟩,⟨⟨Z926,Z5338,Z926,Z926⟩,⟨Z1648,Z7043,Z1648,Z1648⟩,Z2833,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z5425,Z932,Z932⟩,⟨Z1653,(R (R Z7078 u52 52) u116 116),Z1653,Z1653⟩,Z2850⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4116,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1146 u85 85),Z6000,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1987 101),(R (R Z7449 u52 52) u116 116),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z576,Z4608,Z576,Z576⟩,⟨(R u27 Z1377 27),Z6590,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 Z2332 46),Z7740,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3268⟩,⟨⟨(R u77 Z764 77),(R (R Z4811 u8 8) u72 72),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1523,(R (R Z6852 u52 52) u116 116),Z1523,Z1523⟩,Z2592,Z3463⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),Z5495,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1737 u38 38),Z7136,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2894⟩,⟨⟨(R Z326 u5 5),Z4292,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1198 u85 85),Z6130,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2063 u72 72) u100 100),(R Z7509 u24 24),(R (R Z2063 u72 72) u100 100),(R (R Z2063 u72 72) u100 100)⟩,Z3105⟩,⟨⟨Z608,Z4696,Z608,Z608⟩,⟨(R u27 Z1396 27),(R (R Z6696 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u111 (R Z2430 u109 109) 111),(R (R Z7812 u52 52) u116 116),(R u111 (R Z2430 u109 109) 111),(R u111 (R Z2430 u109 109) 111)⟩,Z3284⟩,⟨⟨(R Z803 u8 8),(R (R Z4881 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1540,Z6892,Z1540,Z1540⟩,(R u37 (R u21 Z2719 21) 37),Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1039 u116 116),Z5576,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u36 Z1822 36),(R (R Z7211 u52 52) u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2932 121)⟩,⟨⟨Z472,Z4372,Z472,Z472⟩,⟨(R Z1252 u72 72),(R Z6304 u24 24),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2159 108),(R (R Z7561 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u46 Z684 46),(R (R Z4754 u8 8) u72 72),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1428 91),Z6740,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u108 Z2478 108),Z3310⟩,⟨⟨Z830,Z5010,Z830,Z830⟩,⟨(R u27 Z1570 27),(R (R Z6942 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2779 u38 38),Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4004 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1113,Z5803,Z1113,Z1113⟩,⟨(R u101 Z1932 101),(R (R Z7268 u52 52) u116 116),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z507,Z4492,Z507,Z507⟩,⟨Z1331,Z6500,Z1331,Z1331⟩,⟨(R u108 Z2255 108),(R (R (R Z7683 u24 24) u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3211⟩,⟨⟨Z714,(R (R Z4785 u8 8) u72 72),Z714,Z714⟩,⟨Z1504,Z6790,Z1504,Z1504⟩,Z2561,Z3376⟩,⟨⟨Z910,Z5174,Z910,Z910⟩,⟨(R Z1630 u24 24),(R (R Z7005 u52 52) u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2804,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,Z5432,Z936,Z936⟩,⟨Z1657,(R Z7109 u24 24),Z1657,Z1657⟩,Z2857⟩,⟨⟨Z290,Z4156,Z290,Z290⟩,⟨(R u21 Z1161 21),Z6020,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1997 101),(R (R Z7457 u52 52) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z592,Z4636,Z592,Z592⟩,⟨(R u91 Z1381 91),(R (R Z6615 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2345 46),(R (R Z7763 u52 52) u116 116),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3272⟩,⟨⟨(R u111 Z770 111),(R (R Z4836 u8 8) u72 72),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1528,(R (R Z6859 u52 52) u116 116),Z1528,Z1528⟩,(R Z2618 u52 52),Z3472⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3839,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1013 u52 52),Z5507,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1762 u100 100),Z7151,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2905⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4316,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1231,(R (R Z6154 u52 52) u116 116),Z1231,Z1231⟩,⟨(R Z2112 u109 109),Z7519,(R Z2112 u109 109),(R Z2112 u109 109)⟩,(R u121 Z3136 121)⟩,⟨⟨Z612,Z4712,Z612,Z612⟩,⟨(R u27 Z1400 27),Z6716,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,Z7816,Z2435,Z2435⟩,Z3293⟩,⟨⟨Z809,(R (R Z4886 u8 8) u72 72),Z809,Z809⟩,⟨Z1544,(R Z6905 u24 24),Z1544,Z1544⟩,(R u101 Z2738 101),Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5587,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1879 37),(R Z7236 u24 24),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z481,Z4412,Z481,Z481⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6362,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2193 u44 44) u47 47),(R Z7640 u24 24),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3188⟩,⟨⟨Z688,(R (R Z4759 u8 8) u72 72),Z688,Z688⟩,⟨Z1447,Z6749,Z1447,Z1447⟩,(R u57 Z2490 57),Z3315⟩,⟨⟨(R u65 Z859 65),Z5088,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1585 91),Z6950,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2792,Z3619⟩⟩,⟨⟨⟨Z139,(R (R Z4024 u8 8) u72 72),Z139,Z139⟩,⟨Z1133,Z5870,Z1133,Z1133⟩,⟨(R u101 Z1938 101),(R (R Z7287 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z511,Z4520,Z511,Z511⟩,⟨Z1349,Z6539,Z1349,Z1349⟩,⟨(R u108 Z2262 108),Z7694,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3239⟩,⟨⟨(R (R Z747 u13 13) u47 47),(R (R Z4795 u8 8) u72 72),(R (R Z747 u13 13) u47 47),(R (R Z747 u13 13) u47 47)⟩,⟨Z1509,(R Z6819 u24 24),Z1509,Z1509⟩,(R Z2567 u52 52),Z3384⟩,⟨⟨Z918,Z5181,Z918,Z918⟩,⟨Z1636,(R (R Z7012 u52 52) u116 116),Z1636,Z1636⟩,Z2813,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z5452,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7116 u24 24),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2862⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4196,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1182,Z6062,Z1182,Z1182⟩,⟨Z2011,Z7465,Z2011,Z2011⟩,Z3052⟩,⟨⟨(R u108 Z598 108),Z4660,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1385 91),Z6619,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z7773,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3276⟩,⟨⟨Z787,(R (R Z4855 u8 8) u72 72),Z787,Z787⟩,⟨Z1532,(R (R Z6878 u52 52) u116 116),Z1532,Z1532⟩,(R Z2642 u116 116),Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,Z5518,Z1018,Z1018⟩,⟨Z1791,(R Z7190 u24 24),Z1791,Z1791⟩,(R Z2910 u116 116)⟩,⟨⟨(R u65 Z434 65),Z4336,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1238,Z6174,Z1238,Z1238⟩,⟨(R u46 Z2135 46),Z7528,(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4728,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u27 Z1404 27),Z6722,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2455,(R (R Z7851 u52 52) u116 116),Z2455,Z2455⟩,Z3300⟩,⟨⟨Z819,(R (R Z4892 u8 8) u72 72),Z819,Z819⟩,⟨Z1549,(R (R Z6913 u52 52) u116 116),Z1549,Z1549⟩,Z2764,Z3579⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3891,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z5661,Z1095,Z1095⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7249,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2943 121)⟩,⟨⟨Z488,Z4436,Z488,Z488⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6386 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2198 108),(R Z7650 u24 24),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3199⟩,⟨⟨(R u77 Z698 77),(R (R Z4763 u8 8) u72 72),(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u77 Z1476 77),Z6754,(R u77 Z1476 77),(R u77 Z1476 77)⟩,(R u121 Z2525 121),Z3326⟩,⟨⟨Z894,Z5129,Z894,Z894⟩,⟨(R u91 Z1592 91),(R Z6972 u24 24),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2796,Z3637⟩⟩,⟨⟨⟨Z181,(R (R Z4040 u8 8) u72 72),Z181,Z181⟩,⟨Z1137,Z5958,Z1137,Z1137⟩,⟨(R u37 Z1959 37),Z7401,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z541 91),Z4540,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1353,(R (R Z6556 u52 52) u116 116),Z1353,Z1353⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z7708 u52 52) u116 116),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,(R u111 Z3251 111)⟩,⟨⟨(R u111 (R u77 Z754 77) 111),(R (R Z4800 u8 8) u72 72),(R u111 (R u77 Z754 77) 111),(R u111 (R u77 Z754 77) 111)⟩,⟨Z1514,(R (R Z6835 u52 52) u116 116),Z1514,Z1514⟩,Z2584,Z3413⟩,⟨⟨Z923,Z5320,Z923,Z923⟩,⟨Z1643,(R (R Z7033 u52 52) u116 116),Z1643,Z1643⟩,Z2829,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z5463,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7128,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2887⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4252,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1194,Z6090,Z1194,Z1194⟩,⟨(R (R Z2059 u72 72) u100 100),(R (R Z7485 u52 52) u116 116),(R (R Z2059 u72 72) u100 100),(R (R Z2059 u72 72) u100 100)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u108 Z604 108),Z4676,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1390 91),Z6628,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 Z2418 111),(R (R Z7792 u52 52) u116 116),(R u111 Z2418 111),(R u111 Z2418 111)⟩,Z3280⟩,⟨⟨(R Z798 u8 8),(R (R Z4869 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1536,Z6884,Z1536,Z1536⟩,Z2700,Z3512⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,Z5530,Z1029,Z1029⟩,⟨(R Z1814 u100 100),(R (R Z7198 u52 52) u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z447 65),Z4356,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1248 u72 72),Z6198,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2147 108),Z7537,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u46 Z3168 46)⟩,⟨⟨(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R Z4745 u8 8) u72 72),(R (R u77 (R Z670 u69 69) 77) u109 109),(R (R u77 (R Z670 u69 69) 77) u109 109)⟩,⟨(R u91 Z1424 91),Z6734,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u111 (R u108 Z2468 108) 111),Z3304⟩,⟨⟨Z826,(R (R Z4901 u8 8) u72 72),Z826,Z826⟩,⟨(R u27 Z1559 27),(R Z6934 u24 24),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2774 u38 38),Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3988 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1103 21),Z5750,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1894 101),Z7256,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z499,Z4460,Z499,Z499⟩,⟨Z1324,(R (R (R Z6478 u24 24) u52 52) u116 116),Z1324,Z1324⟩,⟨(R u111 Z2207 111),(R Z7658 u24 24),(R u111 Z2207 111),(R u111 Z2207 111)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u77 Z703 77),(R (R Z4767 u8 8) u72 72),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1500,Z6782,Z1500,Z1500⟩,Z2547,Z3353⟩,⟨⟨Z904,Z5159,Z904,Z904⟩,⟨Z1606,Z6983,Z1606,Z1606⟩,Z2800,Z3656⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4072,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1141,Z5990,Z1141,Z1141⟩,⟨(R u37 Z1971 37),(R (R (R Z7430 u24 24) u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z557 91),Z4592,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1357,(R (R Z6585 u52 52) u116 116),Z1357,Z1357⟩,⟨(R u108 (R Z2275 u100 100) 108),Z7733,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3264⟩,⟨⟨(R u111 Z759 111),(R (R Z4806 u8 8) u72 72),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1518,Z6845,Z1518,Z1518⟩,(R Z2588 u116 116),Z3433⟩,⟨⟨Z927,Z5371,Z927,Z927⟩,⟨Z1649,(R (R Z7049 u52 52) u116 116),Z1649,Z1649⟩,Z2837,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,Z5428,Z933,Z933⟩,⟨Z1654,Z7087,Z1654,Z1654⟩,Z2853⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4120,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1147,(R (R Z6014 u52 52) u116 116),Z1147,Z1147⟩,⟨(R u101 Z1988 101),Z7450,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z577,Z4616,Z577,Z577⟩,⟨(R u91 Z1378 91),Z6594,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2335 46),(R (R Z7744 u52 52) u116 116),(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3269⟩,⟨⟨(R u111 (R u77 Z765 77) 111),(R (R Z4826 u8 8) u72 72),(R u111 (R u77 Z765 77) 111),(R u111 (R u77 Z765 77) 111)⟩,⟨Z1524,Z6853,Z1524,Z1524⟩,(R Z2593 u116 116),Z3469⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z985,Z5496,Z985,Z985⟩,⟨(R Z1759 u100 100),(R (R Z7141 u52 52) u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2895⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4300,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1200 u85 85),Z6134,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2067 57),Z7512,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z609 108),Z4700,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1397 27),(R (R Z6698 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u111 (R Z2431 u109 109) 111),(R (R Z7813 u52 52) u116 116),(R u111 (R Z2431 u109 109) 111),(R u111 (R Z2431 u109 109) 111)⟩,Z3287⟩,⟨⟨Z804,(R (R Z4883 u8 8) u72 72),Z804,Z804⟩,⟨Z1541,(R (R Z6897 u52 52) u116 116),Z1541,Z1541⟩,(R u101 Z2729 101),Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u116 116),Z5578,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u36 Z1825 36),(R Z7230 u24 24),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2934 121)⟩,⟨⟨Z475,Z4400,Z475,Z475⟩,⟨(R Z1253 u72 72),Z6318,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2163,(R (R Z7562 u52 52) u116 116),Z2163,Z2163⟩,(R u46 Z3178 46)⟩,⟨⟨Z685,(R (R Z4755 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1429 91),(R (R Z6744 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u108 Z2479 108),Z3311⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5079,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1571 27),Z6943,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2784,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4008 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,Z5805,Z1114,Z1114⟩,⟨(R u101 Z1934 101),Z7269,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z508,Z4500,Z508,Z508⟩,⟨Z1344,(R (R Z6518 u52 52) u116 116),Z1344,Z1344⟩,⟨(R u108 Z2256 108),(R (R (R Z7684 u24 24) u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3233⟩,⟨⟨(R Z723 u110 110),(R (R Z4791 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1505,(R Z6794 u24 24),Z1505,Z1505⟩,(R Z2563 u52 52),Z3378⟩,⟨⟨Z911,Z5175,Z911,Z911⟩,⟨(R Z1631 u24 24),Z7006,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2805,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z941 27),Z5437,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1658,(R Z7110 u24 24),Z1658,Z1658⟩,Z2858⟩,⟨⟨Z293,Z4163,Z293,Z293⟩,⟨(R u21 Z1164 21),Z6026,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u111 (R u101 Z1998 101) 111),Z7458,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z593,Z4644,Z593,Z593⟩,⟨(R u91 Z1382 91),(R (R Z6616 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 Z2348 46),(R (R Z7764 u52 52) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3273⟩,⟨⟨Z777,(R (R Z4838 u8 8) u72 72),Z777,Z777⟩,⟨Z1529,Z6860,Z1529,Z1529⟩,Z2632,Z3475⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1014 u24 24) u52 52),Z5508,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1763,(R (R Z7167 u52 52) u116 116),Z1763,Z1763⟩,(R Z2906 u116 116)⟩,⟨⟨(R Z352 u69 69),Z4320,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1232,(R (R Z6156 u52 52) u116 116),Z1232,Z1232⟩,⟨Z2117,Z7522,Z2117,Z2117⟩,(R u121 Z3138 121)⟩,⟨⟨(R u77 Z647 77),Z4716,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u27 Z1401 27),Z6717,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2449 46),Z7817,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3294⟩,⟨⟨Z813,(R (R Z4887 u8 8) u72 72),Z813,Z813⟩,⟨Z1545,Z6906,Z1545,Z1545⟩,(R u101 Z2740 101),Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5591,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1880 37),Z7238,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z482,Z4416,Z482,Z482⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6366,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2194 u44 44),(R Z7643 u24 24),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3193⟩,⟨⟨(R u46 Z689 46),(R (R Z4760 u8 8) u72 72),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u21 Z1449 21),Z6750,(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2511,Z3316⟩,⟨⟨(R u65 Z866 65),Z5093,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),(R (R Z6955 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2793,Z3620⟩⟩,⟨⟨⟨Z141,(R (R Z4028 u8 8) u72 72),Z141,Z141⟩,⟨Z1134,Z5871,Z1134,Z1134⟩,⟨(R u101 Z1941 101),(R (R Z7288 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z518 27),Z4528,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1350,(R (R Z6553 u52 52) u116 116),Z1350,Z1350⟩,⟨(R u108 Z2265 108),Z7696,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u111 Z3240 111)⟩,⟨⟨(R u77 Z751 77),(R (R Z4797 u8 8) u72 72),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1511,(R (R (R Z6825 u24 24) u52 52) u116 116),Z1511,Z1511⟩,Z2573,Z3386⟩,⟨⟨Z920,Z5187,Z920,Z920⟩,⟨Z1640,Z7013,Z1640,Z1640⟩,Z2815,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z5458,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7118,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2867⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4220,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1183,Z6070,Z1183,Z1183⟩,⟨(R u36 Z2028 36),Z7466,(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u108 Z600 108),Z4664,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1387 91),Z6620,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7774,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3277⟩,⟨⟨Z789,(R (R Z4856 u8 8) u72 72),Z789,Z789⟩,⟨Z1533,(R (R Z6879 u52 52) u116 116),Z1533,Z1533⟩,(R Z2644 u116 116),Z3496⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1021,Z5519,Z1021,Z1021⟩,⟨Z1811,Z7191,Z1811,Z1811⟩,(R Z2911 u116 116)⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4344,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1240,(R Z6188 u24 24),Z1240,Z1240⟩,⟨(R u46 Z2136 46),Z7531,(R u46 Z2136 46),(R u46 Z2136 46)⟩,(R Z3155 u109 109)⟩,⟨⟨(R (R u77 (R Z666 u69 69) 77) u109 109),Z4732,(R (R u77 (R Z666 u69 69) 77) u109 109),(R (R u77 (R Z666 u69 69) 77) u109 109)⟩,⟨(R u91 Z1421 91),(R (R Z6727 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2460 u44 44) u47 47),Z3301⟩,⟨⟨Z822,(R (R Z4898 u8 8) u72 72),Z822,Z822⟩,⟨Z1552,Z6914,Z1552,Z1552⟩,Z2766,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3976 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1100 21),Z5747,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1889 101),(R (R Z7253 u52 52) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2944 121)⟩,⟨⟨Z491,Z4444,Z491,Z491⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6387 u52 52) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u111 (R u108 Z2201 108) 111),(R Z7652 u24 24),(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,Z3202⟩,⟨⟨(R u77 Z699 77),(R (R Z4764 u8 8) u72 72),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u77 Z1483 77),Z6755,(R u77 Z1483 77),(R u77 Z1483 77)⟩,(R u121 Z2529 121),Z3337⟩,⟨⟨Z896,Z5136,Z896,Z896⟩,⟨(R u91 Z1596 91),(R (R (R Z6978 u24 24) u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2797,Z3639⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4044 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1138,Z5962,Z1138,Z1138⟩,⟨(R u37 Z1961 37),(R (R Z7407 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z544 91),Z4544,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1354,Z6558,Z1354,Z1354⟩,⟨(R u108 Z2272 108),(R (R Z7727 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3252⟩,⟨⟨Z755,(R (R Z4801 u8 8) u72 72),Z755,Z755⟩,⟨Z1515,Z6839,Z1515,Z1515⟩,Z2585,Z3415⟩,⟨⟨Z924,Z5327,Z924,Z924⟩,⟨Z1646,Z7034,Z1646,Z1646⟩,Z2830,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z5491,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7133 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2888⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4256,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),Z6092,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2060 u72 72) u100 100),(R Z7503 u24 24),(R (R Z2060 u72 72) u100 100),(R (R Z2060 u72 72) u100 100)⟩,(R u108 Z3094 108)⟩,⟨⟨Z605,Z4680,Z605,Z605⟩,⟨(R u91 Z1391 91),(R (R Z6690 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 Z2427 111),(R (R Z7793 u52 52) u116 116),(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3281⟩,⟨⟨(R Z799 u8 8),(R (R Z4874 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1537,Z6886,Z1537,Z1537⟩,(R u37 Z2703 37),Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5536,Z1032,Z1032⟩,⟨(R Z1815 u100 100),Z7199,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4360,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1249,Z6202,Z1249,Z1249⟩,⟨Z2152,(R (R Z7542 u52 52) u116 116),Z2152,Z2152⟩,(R u46 Z3172 46)⟩,⟨⟨Z671,(R (R Z4751 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1425 91),Z6737,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u111 Z2469 111),Z3305⟩,⟨⟨(R Z827 u72 72),(R (R Z4902 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1560 27),Z6935,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2776 u38 38),Z3599⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3992 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1104 21),Z5751,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1896 101),Z7257,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z501,Z4464,Z501,Z501⟩,⟨Z1326,(R (R (R Z6480 u24 24) u52 52) u116 116),Z1326,Z1326⟩,⟨(R u108 Z2250 108),(R (R (R Z7663 u24 24) u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u77 Z705 77),(R (R Z4777 u8 8) u72 72),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1501,Z6783,Z1501,Z1501⟩,Z2551,Z3372⟩,⟨⟨Z906,Z5162,Z906,Z906⟩,⟨Z1622,(R (R Z6988 u52 52) u116 116),Z1622,Z1622⟩,Z2801,Z3661⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z4088,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1143 u85 85),Z5994,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1974 37),(R Z7431 u24 24),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z560,Z4596,Z560,Z560⟩,⟨Z1358,(R (R Z6586 u52 52) u116 116),Z1358,Z1358⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z7737 u52 52) u116 116),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3265⟩,⟨⟨(R u111 Z760 111),(R (R Z4807 u8 8) u72 72),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1519,Z6846,Z1519,Z1519⟩,(R Z2589 u116 116),Z3437⟩,⟨⟨Z929,Z5385,Z929,Z929⟩,⟨Z1650,(R Z7070 u24 24),Z1650,Z1650⟩,Z2839,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z5430,Z934,Z934⟩,⟨Z1655,(R (R Z7091 u52 52) u116 116),Z1655,Z1655⟩,Z2855⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4132,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1148,(R (R Z6016 u52 52) u116 116),Z1148,Z1148⟩,⟨(R u111 (R u101 Z1995 101) 111),Z7451,(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z588 u44 44),Z4620,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1379 91),Z6598,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2341 46),Z7745,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3270⟩,⟨⟨(R u111 (R u77 Z766 77) 111),(R (R Z4827 u8 8) u72 72),(R u111 (R u77 Z766 77) 111),(R u111 (R u77 Z766 77) 111)⟩,⟨Z1526,Z6854,Z1526,Z1526⟩,Z2594,Z3470⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z989,Z5498,Z989,Z989⟩,⟨(R Z1760 u100 100),Z7142,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2900⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4308,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1228,Z6136,Z1228,Z1228⟩,⟨(R u121 Z2093 121),Z7513,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z610 108),Z4704,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1398 27),Z6706,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u111 (R Z2432 u109 109) 111),(R (R Z7814 u52 52) u116 116),(R u111 (R Z2432 u109 109) 111),(R u111 (R Z2432 u109 109) 111)⟩,Z3291⟩,⟨⟨Z806,(R (R Z4884 u8 8) u72 72),Z806,Z806⟩,⟨Z1542,Z6898,Z1542,Z1542⟩,(R u101 Z2732 101),Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u116 116),Z5579,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u36 Z1831 36),(R (R (R Z7234 u24 24) u52 52) u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z2935 121)⟩,⟨⟨Z478,Z4404,Z478,Z478⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6334 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2168 u110 110),(R (R Z7563 u52 52) u116 116),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3180⟩,⟨⟨(R u46 Z686 46),(R (R Z4756 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1430 91),Z6745,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u108 Z2480 108),Z3312⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5081,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1580 91),(R Z6947 u24 24),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2790,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4016 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1115,Z5841,Z1115,Z1115⟩,⟨(R u101 Z1935 101),Z7270,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z509,Z4504,Z509,Z509⟩,⟨Z1345,Z6534,Z1345,Z1345⟩,⟨(R u108 Z2259 108),Z7688,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3234 u47 47)⟩,⟨⟨Z724,(R (R Z4792 u8 8) u72 72),Z724,Z724⟩,⟨Z1507,Z6798,Z1507,Z1507⟩,(R Z2564 u52 52),Z3380⟩,⟨⟨Z913,Z5176,Z913,Z913⟩,⟨(R Z1632 u24 24),Z7007,(R Z1632 u24 24),(R Z1632 u24 24)⟩,Z2806,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z945 27),Z5441,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z7114 u24 24) u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2859⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4176,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1180,Z6046,Z1180,Z1180⟩,⟨(R u111 (R u101 Z1999 101) 111),Z7459,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 Z595 108),Z4648,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1383 91),Z6617,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z7765 u52 52) u116 116),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3274⟩,⟨⟨Z781,(R (R Z4842 u8 8) u72 72),Z781,Z781⟩,⟨Z1530,Z6861,Z1530,Z1530⟩,Z2639,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1015 u24 24) u52 52),Z5509,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z1765,(R (R Z7168 u52 52) u116 116),Z1765,Z1765⟩,(R Z2907 u116 116)⟩,⟨⟨Z406,Z4324,Z406,Z406⟩,⟨Z1234,Z6162,Z1234,Z1234⟩,⟨(R u46 Z2124 46),Z7523,(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u77 Z650 77),Z4720,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u27 Z1402 27),(R Z6719 u24 24),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2450 46),(R (R Z7849 u52 52) u116 116),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3297⟩,⟨⟨Z815,(R (R Z4888 u8 8) u72 72),Z815,Z815⟩,⟨Z1546,Z6907,Z1546,Z1546⟩,Z2753,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5596,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1882 37),(R (R Z7244 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z484,Z4420,Z484,Z484⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6370,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2195 u44 44) u47 47),(R Z7644 u24 24),(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,Z3195⟩,⟨⟨(R u46 Z690 46),(R (R Z4761 u8 8) u72 72),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u21 Z1456 21),(R Z6752 u24 24),(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u121 Z2516 121),Z3317⟩,⟨⟨Z883,Z5120,Z883,Z883⟩,⟨(R u91 Z1590 91),Z6957,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2794,Z3633⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4032 u8 8) u72 72),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1135,Z5872,Z1135,Z1135⟩,⟨(R Z1957 u110 110),(R (R Z7289 u52 52) u116 116),(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z522 27),Z4532,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1351,(R (R Z6554 u52 52) u116 116),Z1351,Z1351⟩,⟨(R u108 Z2268 108),(R (R Z7701 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u111 Z3245 111)⟩,⟨⟨(R u77 Z752 77),(R (R Z4798 u8 8) u72 72),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1512,Z6829,Z1512,Z1512⟩,Z2574,Z3388⟩,⟨⟨Z921,Z5188,Z921,Z921⟩,⟨Z1641,(R (R Z7031 u52 52) u116 116),Z1641,Z1641⟩,Z2824,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z5461,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7119,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2873⟩,⟨⟨(R Z298 u69 69),Z4232,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1184,(R (R Z6086 u52 52) u116 116),Z1184,Z1184⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7483 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z3074 u52 52)⟩,⟨⟨Z602,Z4668,Z602,Z602⟩,⟨(R u91 Z1388 91),Z6622,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 Z2414 111),Z7775,(R u111 Z2414 111),(R u111 Z2414 111)⟩,Z3278⟩,⟨⟨Z793,(R (R Z4857 u8 8) u72 72),Z793,Z793⟩,⟨Z1534,(R (R Z6880 u52 52) u116 116),Z1534,Z1534⟩,(R Z2645 u116 116),Z3508⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1026,Z5521,Z1026,Z1026⟩,⟨(R Z1812 u100 100),Z7192,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z441 65),Z4348,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1242,Z6190,Z1242,Z1242⟩,⟨Z2137,(R (R Z7535 u52 52) u116 116),Z2137,Z2137⟩,Z3158⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R Z4733 u8 8) u72 72),(R (R u77 (R Z668 u69 69) 77) u109 109),(R (R u77 (R Z668 u69 69) 77) u109 109)⟩,⟨(R u91 Z1422 91),Z6728,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u111 (R u108 Z2466 108) 111),Z3302⟩,⟨⟨(R Z824 u72 72),(R (R Z4899 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1554 27),Z6916,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2768,Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3980 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1101 21),Z5748,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1890 101),Z7254,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z497,Z4448,Z497,Z497⟩,⟨Z1307,(R (R Z6388 u52 52) u116 116),Z1307,Z1307⟩,⟨(R u111 (R u108 Z2203 108) 111),(R (R (R Z7656 u24 24) u52 52) u116 116),(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u77 Z700 77),(R (R Z4765 u8 8) u72 72),(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R u77 Z1489 77),(R (R Z6760 u52 52) u116 116),(R u77 Z1489 77),(R u77 Z1489 77)⟩,Z2537,Z3339⟩,⟨⟨Z898,Z5146,Z898,Z898⟩,⟨(R u91 Z1597 91),(R Z6979 u24 24),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2798,Z3641⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4048 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1139,Z5974,Z1139,Z1139⟩,⟨(R u37 Z1962 37),Z7408,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z550 91),Z4548,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1355,Z6570,Z1355,Z1355⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z7728 u52 52) u116 116),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u111 Z757 111),(R (R Z4802 u8 8) u72 72),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1516,Z6840,Z1516,Z1516⟩,Z2586,Z3417⟩,⟨⟨Z925,Z5337,Z925,Z925⟩,⟨Z1647,Z7035,Z1647,Z1647⟩,Z2832,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),Z5492,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1712,Z7134,Z1712,Z1712⟩,Z2889⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4280,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),Z6100,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2061 u72 72),(R Z7504 u24 24),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u108 Z606 108),Z4688,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1393 91),(R (R Z6692 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 Z2428 111),Z7794,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3282⟩,⟨⟨Z800,(R (R Z4876 u8 8) u72 72),Z800,Z800⟩,⟨Z1538,Z6887,Z1538,Z1538⟩,(R u37 (R u21 Z2710 21) 37),Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u116 116),Z5540,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1817,(R Z7203 u24 24),Z1817,Z1817⟩,(R u121 Z2930 121)⟩,⟨⟨Z459,Z4364,Z459,Z459⟩,⟨(R Z1250 u72 72),Z6204,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2157 108),Z7544,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3173⟩,⟨⟨Z682,(R (R Z4752 u8 8) u72 72),Z682,Z682⟩,⟨(R u91 Z1426 91),Z6738,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u111 Z2470 111),Z3306⟩,⟨⟨(R Z828 u72 72),(R (R Z4903 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1565 27),Z6936,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2777 u38 38),Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3996 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1105 21),Z5752,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1899 101),(R (R Z7261 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z504,Z4468,Z504,Z504⟩,⟨Z1329,Z6494,Z1329,Z1329⟩,⟨(R u108 Z2252 108),(R Z7665 u24 24),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3209 u110 110)⟩,⟨⟨Z709,(R (R Z4782 u8 8) u72 72),Z709,Z709⟩,⟨Z1502,Z6785,Z1502,Z1502⟩,Z2558,Z3373⟩,⟨⟨Z908,Z5163,Z908,Z908⟩,⟨(R Z1627 u24 24),(R (R Z6997 u52 52) u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2802,Z3663⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z4100,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1144 u85 85),Z5995,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1985 101),(R Z7432 u24 24),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z565,Z4600,Z565,Z565⟩,⟨(R u27 Z1363 27),(R (R Z6587 u52 52) u116 116),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7738,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3266⟩,⟨⟨(R u77 Z761 77),(R (R Z4809 u8 8) u72 72),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1520,Z6847,Z1520,Z1520⟩,(R Z2590 u116 116),Z3439⟩,⟨⟨Z930,Z5398,Z930,Z930⟩,⟨Z1651,Z7071,Z1651,Z1651⟩,Z2841,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26544 ok26544)
