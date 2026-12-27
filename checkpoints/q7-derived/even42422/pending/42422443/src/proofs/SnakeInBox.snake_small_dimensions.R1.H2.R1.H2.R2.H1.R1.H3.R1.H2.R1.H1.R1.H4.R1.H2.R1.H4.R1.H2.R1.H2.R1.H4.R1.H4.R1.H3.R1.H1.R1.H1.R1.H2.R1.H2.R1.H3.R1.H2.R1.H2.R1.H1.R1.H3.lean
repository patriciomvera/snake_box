import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 1062952874743267388) (lf 57349)) (node (lf 811043) (lf 1144021519816441908) (lf 811043) (lf 811043)) (node (lf 11953940565910847266882) (lf 900812291967615016) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443547813) (lf 5460866824533992112136) (lf 16443547813) (lf 16443547813))) (node (node (lf 22541666164743) (lf 3309933) (lf 22541666164743) (lf 22541666164743)) (node (lf 163831125229602) (lf 125357412712548) (lf 163831125229602) (lf 163831125229602)) (node (lf 14027432133) (lf 954868681635692608) (lf 14027432133) (lf 14027432133)) (node (lf 958563) (lf 666609712007069708) (lf 958563) (lf 958563))) (node (node (lf 46730922074131) (lf 138551552508028) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002857884217955877012) (lf 1008916277358231624) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 936825696293617676) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 891797393312530446) (lf 16980599003) (lf 16980599003))) (node (node (lf 6862900449933387776138) (lf 954849991749959710) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11658630518499585720348) (lf 1144008873822109724) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 14295867549) (lf 1062947928685772826) (lf 14295867549) (lf 14295867549)) (node (lf 3227913) (lf 999880489727410196) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3342663) (lf 1062958372301406278) (lf 1204359)) (node (lf 125906229436579) (lf 963877535526600768) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093634) (lf 1116994973712973882) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15504023753) (lf 936823494652575752) (lf 15504023753) (lf 15504023753))) (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154436111) (lf 1135043458626453624) (lf 3154436111) (lf 3154436111)) (node (lf 14027448519) (lf 630578718045208584) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 8707529812508821061644) (lf 1859763) (lf 1859763))) (node (node (lf 117110136348821) (lf 1116976279800709144) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564823) (lf 7822122132363240767512) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 98417296834574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 1062952873400696846) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86322065875085) (lf 1008898684836642856) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472877) (lf 864776897878818844) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658228184424664121374) (lf 891816088298897468) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195157) (lf 8191237158922709663770) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 6912532515) (lf 109960491827272) (lf 6912532515) (lf 6912532515)) (node (lf 1646791) (lf 1117015864433901664) (lf 1646791) (lf 1646791)) (node (lf 8255283307) (lf 7674539163777948139528) (lf 8255283307) (lf 8255283307))) (node (node (lf 17985404941) (lf 83572548526104) (lf 17985404941) (lf 17985404941)) (node (lf 105564794618024) (lf 1008892088102420508) (lf 105564794618024) (lf 105564794618024)) (node (lf 1008921229322191048) (lf 1112492471180820488) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712114357) (lf 7305757406889440149516) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 878304192388087836) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 8412526029114077249560) (lf 12416622761) (lf 12416622761)) (node (lf 15101141145) (lf 129754385448974) (lf 15101141145) (lf 15101141145)) (node (lf 70927023808609) (lf 129750962896910) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 2080563215) (lf 123156846174304) (lf 2080563215) (lf 2080563215)) (node (lf 4228243487) (lf 1134992876326748188) (lf 4228243487) (lf 4228243487)) (node (lf 8657838161) (lf 1112503470323793988) (lf 8657838161) (lf 8657838161)) (node (lf 3178789) (lf 8191201135623248773156) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 1333096278779002888) (lf 117657073221718) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1486246157188972610) (lf 864790092018352180) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127590573) (lf 846751505326768136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697043081) (lf 107215269789760) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661720085) (lf 98967590404148) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 806225706555179020) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693423836756623476) (lf 936825696897597452) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 101715094446217) (lf 1135014318951071772) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393243) (lf 711654510547943452) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827035) (lf 1112503467102568468) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 8191201126827155750932) (lf 3162371) (lf 3162371))) (node (node (lf 6509813785) (lf 1135002772938129454) (lf 6509813785) (lf 6509813785)) (node (lf 8657575997) (lf 9150449838557864919070) (lf 8657575997) (lf 8657575997)) (node (lf 55531981545509) (lf 1062958371697426502) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359023) (lf 999889285820432420) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 891820486949388356) (lf 155655)) (node (lf 29139809902627) (lf 1008908580441292858) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377215173) (lf 1008901985586118702) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 7231754255613330292744) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9740205143286557491204) (lf 3457393) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342130966965370914) (lf 1144039659006836836) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1679557) (lf 8412724209487914467392) (lf 1679557) (lf 1679557)) (node (lf 811059) (lf 882782497342078988) (lf 811059) (lf 811059))) (node (node (lf 46732801155093) (lf 878287699444989976) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 1144024266179592264) (lf 516147) (lf 516147)) (node (lf 16443416725) (lf 999876091076919308) (lf 16443416725) (lf 16443416725)) (node (lf 16846250171) (lf 84670985486350) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618172539877081226) (lf 107212987826206) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11658900736126696718364) (lf 7379508363183486566428) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1008926177527169180) (lf 882803944261713956) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3195149) (lf 7305649328194964455450) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3195211) (lf 1062971566440939614) (lf 1335435)) (node (lf 125905692565637) (lf 1026927930309902400) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 1008911881190768704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503794345) (lf 5682263782215928414216) (lf 15503794345) (lf 15503794345))) (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564847) (lf 1144052856904466556) (lf 1564847) (lf 1564847)) (node (lf 1695943) (lf 98415417606152) (lf 1695943) (lf 1695943)) (node (lf 8389599349) (lf 7305604284502109274124) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230218758660702340) (lf 1144021517937393688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361316282518) (lf 711652311524687896) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950551) (lf 108856349188110) (lf 16711950551) (lf 16711950551)) (node (lf 2089087) (lf 999906875724562446) (lf 2089087) (lf 2089087))) (node (node (lf 10537361549) (lf 1116985075893731368) (lf 10537361549) (lf 10537361549)) (node (lf 139100905971869) (lf 8265096193911231774748) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862815) (lf 1112503469786923068) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408153) (lf 8191246166121964421146) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 1135017070347386952) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 139649520484464) (lf 14027399365) (lf 14027399365)) (node (lf 15906726115) (lf 6936714436824497684488) (lf 15906726115) (lf 15906726115))) (node (node (lf 95118293082253) (lf 86871082819614) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 94568604368926) (lf 1466419) (lf 1466419)) (node (lf 1008921229322158224) (lf 1112497968739041288) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443547861) (lf 846753704350023692) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 900827138327379996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 8412580072309605793816) (lf 12953526425) (lf 12953526425)) (node (lf 1008923978503880856) (lf 16576937998) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70927023611969) (lf 7674539170375017906196) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 122606218076311) (lf 11543863408) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575583) (lf 837764099294576670) (lf 12953575583) (lf 12953575583)) (node (lf 1843409) (lf 107760730013747) (lf 1843409) (lf 1843409)) (node (lf 3326245) (lf 7674728330355460833316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3391845) (lf 1543626759) (lf 1543626759)) (node (lf 1384615) (lf 1135024766928781398) (lf 1384615) (lf 1384615)) (node (lf 1925325) (lf 9150593965840568942644) (lf 1925325) (lf 1925325)) (node (lf 1135037413930401964) (lf 8707745983091911983112) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1204243) (lf 116561319952468) (lf 1204243) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 123156846215264) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308434414017740820) (lf 806234502648332300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2040053) (lf 693635708220506126) (lf 2040053) (lf 2040053))) (node (node (lf 828746454143238280) (lf 94568604327966) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126003273486450842) (lf 8264898035527627112476) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967070931) (lf 1062947928283119636) (lf 14967070931) (lf 14967070931)) (node (lf 3260675) (lf 7674728321559367811092) (lf 3260675) (lf 3260675))) (node (node (lf 6510092317) (lf 954862086377865268) (lf 6510092317) (lf 6510092317)) (node (lf 106115624304824) (lf 954857690277511208) (lf 106115624304824) (lf 106115624304824)) (node (lf 13134604257418382426148) (lf 108860242059334) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473717) (lf 8191237177614407335996) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 8707863109667572662340) (lf 548899)) (node (lf 55528894308389) (lf 1135014320964337722) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 1008905284121002036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1612353544697692198) (lf 8707493781512778776584) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 9740205152083657170948) (lf 3391859) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12684992653) (lf 1144040762276560998) (lf 12684992653) (lf 12684992653)) (node (lf 1679501) (lf 1116998268758130752) (lf 1679501) (lf 1679501)) (node (lf 2007251) (lf 1062926485121253388) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840616371656237074) (lf 878300893584719896) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93696104730989123072213014) (lf 5829873772398985314328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104419007622332438) (lf 98415686975500) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727732019261) (lf 936838887815544846) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 4093878299) (lf 94569275416616) (lf 4093878299) (lf 4093878299)) (node (lf 103916399665309) (lf 810733702350274588) (lf 103916399665309) (lf 103916399665309)) (node (lf 1135030265628426396) (lf 936847139790258212) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 3326221) (lf 7231970438291049119770) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 107215269527616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 963886880033259604) (lf 44535120453641) (lf 44535120453641)) (node (lf 136354878750920) (lf 7305577260705321746440) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953444521) (lf 837753103238774808) (lf 12953444521) (lf 12953444521)) (node (lf 62128917192777) (lf 806229004821676040) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566549) (lf 693631317019148300) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080579607) (lf 756690508633669660) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 837764098891923480) (lf 8120639541) (lf 8120639541)) (node (lf 16711868569) (lf 114354578415630) (lf 16711868569) (lf 16711868569)) (node (lf 17114816703) (lf 999907975236206606) (lf 17114816703) (lf 17114816703))) (node (node (lf 12684861589) (lf 1144021519011135528) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401697948) (lf 9150548916650155622428) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161194654) (lf 1112518862949941308) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3244315) (lf 8707800036183045177370) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 13221568645) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 116557561593940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490495625) (lf 8264952088618760306734) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 8191093033839028895752) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 11543904395) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 417811) (lf 864777999537930270) (lf 417811) (lf 417811)) (node (lf 6107603027) (lf 999897532694511624) (lf 6107603027) (lf 6107603027)) (node (lf 1040503) (lf 8707745985290935238668) (lf 1040503) (lf 1040503))) (node (node (lf 1677893641) (lf 1008892087766876188) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 6198817663272125448220) (lf 1531963) (lf 1531963)) (node (lf 1117015867118911640) (lf 846758097833058324) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889525345) (lf 6936714443421567451156) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 999903581552459926) (lf 138550008963196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 1026915283644481566) (lf 17114325179) (lf 17114325179)) (node (lf 6913024035) (lf 936857579513495603) (lf 6913024035) (lf 6913024035)) (node (lf 3457321) (lf 7674737337554715590692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79187223900077411688054791) (lf 3408231) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1384613) (lf 123154631360608) (lf 1384613) (lf 1384613)) (node (lf 1925327) (lf 9150449853951027707962) (lf 1925327) (lf 1925327)) (node (lf 139653682086094) (lf 8707754990291166740488) (lf 139653682086094) (lf 139653682086094))) (node (node (lf 5570256915) (lf 123158389719136) (lf 5570256915) (lf 5570256915)) (node (lf 103915996881045) (lf 864790094165835828) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916741) (lf 882782500765073420) (lf 14295916741) (lf 14295916741)) (node (lf 8389615707) (lf 891794094777597966) (lf 8389615707) (lf 8389615707))) (node (node (lf 50031738740763) (lf 878300893987373086) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738222026781) (lf 837764099160358940) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101288661) (lf 846775146571595802) (lf 15101288661) (lf 15101288661)) (node (lf 3416479) (lf 7674737328758622568468) (lf 3416479) (lf 3416479))) (node (node (lf 1297089473536049180) (lf 1026927929504596020) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 680003) (lf 1135001675372658728) (lf 680003) (lf 680003)) (node (lf 15369789637) (lf 1062963873282097232) (lf 15369789637) (lf 15369789637)) (node (lf 3408183) (lf 8191246184813662093372) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 8707800060372300988486) (lf 1204357)) (node (lf 10773348927598900822020) (lf 900827140743299136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768226848834) (lf 954865387127341114) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892551) (lf 738665108095483912) (lf 1892551) (lf 1892551))) (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 138551552344176) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 9150593976835685220424) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7231790286609372577804) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190675) (lf 954870333587488792) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 6641530511643681980440) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 84665818103822) (lf 14967038103) (lf 14967038103)) (node (lf 16980599021) (lf 882808885621522446) (lf 16980599021) (lf 16980599021))) (node (node (lf 1946329101) (lf 864783496760524840) (lf 1946329101) (lf 1946329101)) (node (lf 106115557138605) (lf 7379562406379015110684) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690001951) (lf 882808893070671932) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 8707709964190497603610) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3260753) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1135014321366990912) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1117010366875762774) (lf 13490512069) (lf 13490512069)) (node (lf 136354878521512) (lf 666607520231620616) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 11611218065) (lf 783712106733486108) (lf 11611218065) (lf 11611218065)) (node (lf 1513271053890756686) (lf 806234502379896840) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852433461) (lf 8191093036038052151308) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838725143) (lf 783712106397941788) (lf 5838725143) (lf 5838725143)) (node (lf 3825541145) (lf 6641611576436974796824) (lf 3825541145) (lf 3825541145)) (node (lf 16711852233) (lf 122052099334158) (lf 16711852233) (lf 16711852233)) (node (lf 70927023841393) (lf 1062963868517138446) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 2080595991) (lf 105564660129856) (lf 2080595991) (lf 2080595991)) (node (lf 4362592287) (lf 9298167905236374257692) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 135802303545404) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 1062934183045595162) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 11074183301) (lf 11074183301)) (node (lf 1333096278779019300) (lf 1135023663659057236) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1646729) (lf 837768494254080052) (lf 1646729) (lf 1646729)) (node (lf 1639378441600868458) (lf 7305757404690416893960) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1216014782356905990) (lf 107214464483380) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1466515) (lf 1026907586123563038) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 74775381598216) (lf 14430150867) (lf 14430150867)) (node (lf 2089207) (lf 8707754992490189996044) (lf 2089207) (lf 2089207))) (node (node (lf 10330428896601853558792) (lf 85771236016156) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67624059232283) (lf 7084261378811794538524) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376087579) (lf 1112496870032703508) (lf 6376087579) (lf 6376087579)) (node (lf 70926621089857) (lf 8707601874500905631764) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 2080612377) (lf 963865987097739310) (lf 2080612377) (lf 2080612377)) (node (lf 1581121) (lf 6862999530218191224862) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 999907975236206643) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195179) (lf 8191291207615796346916) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355901063) (lf 3539303) (lf 13355901063) (lf 13355901063)) (node (lf 1384585) (lf 1135030260728823904) (lf 1384585) (lf 1384585)) (node (lf 1925339) (lf 8265042170506912530496) (lf 1925339) (lf 1925339)) (node (lf 139653413453998) (lf 936823497874341896) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 10403111059) (lf 13087408240) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 900822189719748666) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1745093) (lf 891789700019830796) (lf 1745093) (lf 1745093)) (node (lf 8255266875) (lf 81372450553870) (lf 8255266875) (lf 8255266875))) (node (node (lf 10404369013426501156891) (lf 864777999202385950) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860061) (lf 1008900885000749084) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101239453) (lf 891811142845382682) (lf 15101239453) (lf 15101239453)) (node (lf 3383707) (lf 8191291198819703324692) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 1116999922052169780) (lf 2617548835) (lf 2617548835)) (node (lf 1728707) (lf 7379562412976084877352) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1062971569863491678) (lf 16443613413) (lf 16443613413)) (node (lf 3522871) (lf 8707800054874742849596) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3195197) (lf 7674737355146901635140) (lf 155653)) (node (lf 11208532131) (lf 878307492936286266) (lf 11208532131) (lf 11208532131)) (node (lf 11953868501719538221060) (lf 1008898683024703528) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369543845) (lf 5682227753418909384712) (lf 15369543845) (lf 15369543845))) (node (node (lf 40134925950983) (lf 3342701) (lf 40134925950983) (lf 40134925950983)) (node (lf 163834346455074) (lf 1117018061242564708) (lf 163834346455074) (lf 163834346455074)) (node (lf 1712333) (lf 9150539929242110165056) (lf 1712333) (lf 1712333)) (node (lf 958547) (lf 693631310173945868) (lf 958547) (lf 958547))) (node (node (lf 46732801122323) (lf 139647641542782) (lf 46732801122323) (lf 46732801122323)) (node (lf 466995) (lf 1026930675867746376) (lf 466995) (lf 466995)) (node (lf 16443416725) (lf 1112503466565697548) (lf 16443416725) (lf 16443416725)) (node (lf 16980598971) (lf 936833390257324046) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043492070650799079562) (lf 954870333990141982) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11658900736126696767540) (lf 6641611578635998052380) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16980287645) (lf 1112518860668239898) (lf 16980287645) (lf 16980287645)) (node (lf 3260681) (lf 1062930884510711828) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3375433) (lf 8707863116264642429008) (lf 1335431)) (node (lf 99517413531813) (lf 1008911878976176192) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 1135009372222488634) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504023721) (lf 999873890375286792) (lf 15504023721) (lf 15504023721))) (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228243471) (lf 1144050654123114616) (lf 4228243471) (lf 4228243471)) (node (lf 14966989007) (lf 806221308240166920) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 666609719254876172) (lf 1728691) (lf 1728691))) (node (node (lf 6641530511650192507012) (lf 1116999920173121560) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023615) (lf 8412417942723020161048) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 103358119960590) (lf 15101255893) (lf 15101255893)) (node (lf 16980549821) (lf 103362683437070) (lf 16980549821) (lf 16980549821))) (node (node (lf 103914386186389) (lf 1008913530189774888) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 9150449837458353291292) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424395685918) (lf 936852081955274803) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227925) (lf 8707745992987516633114) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 6912598055) (lf 109964249923656) (lf 6912598055) (lf 6912598055)) (node (lf 13490512009) (lf 1135033561478299750) (lf 13490512009) (lf 13490512009)) (node (lf 893035) (lf 8191047997842755108872) (lf 893035) (lf 893035))) (node (node (lf 147336437276676) (lf 107212585435160) (lf 147336437276676) (lf 147336437276676)) (node (lf 95669055717520) (lf 1026906486611935260) (lf 95669055717520) (lf 95669055717520)) (node (lf 8265082710607389065360) (lf 882803942382665736) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980549861) (lf 7674692288364302270476) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546515) (lf 864776899690758172) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 9150395792063801491480) (lf 12416622745) (lf 12416622745)) (node (lf 16711950489) (lf 129750358917134) (lf 16711950489) (lf 16711950489)) (node (lf 70927023808577) (lf 6936669407425293664276) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 4228112399) (lf 123158389948512) (lf 4228112399) (lf 4228112399)) (node (lf 8523341871) (lf 9298275991627431346204) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 999906881429028932) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 8707709969688055742500) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 117660831318102) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695949) (lf 9150449850652492824628) (lf 1695949) (lf 1695949)) (node (lf 1135037413930598604) (lf 7305793433487435923464) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14026940557) (lf 109960827592776) (lf 14026940557) (lf 14026940557)) (node (lf 64325524299797) (lf 102266125287482) (lf 64325524299797) (lf 64325524299797)) (node (lf 1531287650685304900) (lf 1112470481216372748) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 13872528070710259515448) (lf 8707863078881247084556) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876937) (lf 1144000076588236828) (lf 10268876937) (lf 10268876937)) (node (lf 855787295844221082) (lf 9150296715071022415900) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794259) (lf 999880487445356564) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 8707709960891962720276) (lf 3195139) (lf 3195139))) (node (node (lf 6510092319) (lf 878304193998700596) (lf 6510092319) (lf 6510092319)) (node (lf 11806492703664705601592) (lf 1134993975838375966) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 64328745918533) (lf 1112518863621029958) (lf 64328745918533) (lf 64328745918533)) (node (lf 3440943) (lf 1062939680603734052) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286727) (lf 3408193) (lf 8191291225207982391364) (lf 286727)) (node (lf 55528088969251) (lf 1008913531397734458) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670172896167502018) (lf 1135002775152721966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134705543946405) (lf 7305541231908302716936) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9740205152082650513412) (lf 3482023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12684992677) (lf 1144039662764933220) (lf 12684992677) (lf 12684992677)) (node (lf 15906480325) (lf 1008911877164236864) (lf 15906480325) (lf 15906480325)) (node (lf 111830139851395718072385586) (lf 891789696731037708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801187861) (lf 711652313336627224) (lf 46732801187861) (lf 46732801187861)) (node (lf 417831) (lf 1008922874427998292) (lf 417831) (lf 417831)) (node (lf 1761367) (lf 1062947927746248716) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 846766893925957646) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 1116979578335592478) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 7822230220953321111580) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135030266031145116) (lf 1112496871106445348) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 3244301) (lf 7674584209669826576410) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3244363) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 1035933476740448320) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 963880282963492936) (lf 1646665) (lf 1646665)) (node (lf 16711983305) (lf 6051198663690790535176) (lf 16711983305) (lf 16711983305))) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745468585) (lf 702645114417414168) (lf 11745468585) (lf 11745468585)) (node (lf 1827023) (lf 74774776758280) (lf 1827023) (lf 1827023)) (node (lf 8121131093) (lf 7674539165976971395084) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230220957683957892) (lf 711654512359882780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 6641584554839210524696) (lf 4362543157) (lf 4362543157)) (node (lf 15101255833) (lf 108863664209934) (lf 15101255833) (lf 15101255833)) (node (lf 14093889002893577470014) (lf 1062957271447273486) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 12684861595) (lf 1134999474403246120) (lf 12684861595) (lf 12684861595)) (node (lf 139100905906333) (lf 9150539909450900865052) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699579551) (lf 999902483382517820) (lf 140202699579551) (lf 140202699579551)) (node (lf 3490073) (lf 8707755000186771390490) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 11745419399) (lf 1144024265844047944) (lf 11745419399) (lf 11745419399)) (node (lf 114912455598217) (lf 1135043457082949752) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 7231862342004387381256) (lf 16846266603) (lf 16846266603))) (node (node (lf 6346382602072256233604) (lf 107212988088350) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 434227) (lf 783713206245113886) (lf 434227) (lf 434227)) (node (lf 1008921229187940496) (lf 936847137911209992) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547829) (lf 7305793435686459179020) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 954848892238331932) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 864774698855563288) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227672) (lf 806229005626982420) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889590897) (lf 8191048004439824875540) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 122608365592731) (lf 13087637616) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114341567) (lf 900814494077878302) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 107764153057348) (lf 1859683) (lf 1859683)) (node (lf 3375401) (lf 8191237164420267802660) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617368583) (lf 3457381) (lf 2617368583) (lf 2617368583)) (node (lf 11342766217) (lf 1144031962425442390) (lf 11342766217) (lf 11342766217)) (node (lf 1679499) (lf 1144013269855240244) (lf 1679499) (lf 1679499)) (node (lf 1135037413527748780) (lf 882780302345797640) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1543675923) (lf 117657408987222) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 136350985748600) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 846775145632071692) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114361) (lf 738671705165299726) (lf 16712114361) (lf 16712114361))) (node (node (lf 1269787) (lf 94568603738142) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 9371702679952213475356) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846151899) (lf 1112518860265586708) (lf 16846151899) (lf 16846151899)) (node (lf 3293443) (lf 8191237155624174780436) (lf 3293443) (lf 3293443))) (node (node (lf 6510092313) (lf 954870335466537012) (lf 6510092313) (lf 6510092313)) (node (lf 1597507) (lf 1008900885806055464) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 135802974634054) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506485) (lf 8707746011679214305340) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 9518817198302440767492) (lf 3227973) (lf 999906878006476868) (lf 9518817198302440767492)) (node (lf 10773132748219717271556) (lf 1144016569262653498) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412670172895966150788) (lf 1026919682630516788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1612353544697462822) (lf 630578723212591112) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 84122371432583) (lf 3424627) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906349229) (lf 136348770959472) (lf 15906349229) (lf 15906349229)) (node (lf 15906480269) (lf 1144019866925006912) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 76974403993612) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840614172431630340) (lf 878304192119652376) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515699) (lf 6198808653873847435288) (lf 1515699) (lf 1515699)) (node (lf 14967038163) (lf 76974404853772) (lf 14967038163) (lf 14967038163)) (node (lf 70926889492541) (lf 999889283538255886) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15944730714125) (lf 107213927809064) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021045) (lf 9150395794262824747036) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 1112503468176310308) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 7305757414586021543962) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 1116998270033264704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 1117009267364134996) (lf 44535120437257) (lf 44535120437257)) (node (lf 136354878750888) (lf 7674512142180183867400) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 7379454317793767399558) (lf 3441021) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745435793) (lf 711654512695427100) (lf 11745435793) (lf 11745435793)) (node (lf 12396716473473078771784) (lf 693629117391912968) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8389566517) (lf 7231862344203410636812) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838675991) (lf 878294296783290396) (lf 5838675991) (lf 5838675991)) (node (lf 4362543145) (lf 900814493675225112) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 114361222430734) (lf 15101239497) (lf 15101239497)) (node (lf 17114587327) (lf 1062958370958917646) (lf 17114587327) (lf 17114587327))) (node (node (lf 12684861581) (lf 107214062059566) (lf 12684861581) (lf 12684861581)) (node (lf 9298010295745849426076) (lf 8412724189696705167388) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9371954918371161129118) (lf 103362683437107) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277083) (lf 936833393478991898) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 116561319690324) (lf 1384489) (lf 1384489)) (node (lf 1712329) (lf 7822284274044454305838) (lf 1712329) (lf 1712329)) (node (lf 62129722712165) (lf 8707601867903835865096) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 7527046286980775231620) (lf 11543904323) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482931) (lf 900806796556959774) (lf 1482931) (lf 1482931)) (node (lf 5704933395) (lf 1062947927477813256) (lf 5704933395) (lf 5704933395)) (node (lf 974951) (lf 882782501369053196) (lf 974951) (lf 974951))) (node (node (lf 3825410069) (lf 1008913529384468508) (lf 3825410069) (lf 3825410069)) (node (lf 4228358203) (lf 774706007795548188) (lf 4228358203) (lf 4228358203)) (node (lf 1794139) (lf 846775146168942612) (lf 1794139) (lf 1794139)) (node (lf 70926889525313) (lf 7231862348601457147924) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 122058542669978) (lf 138551552737404) (lf 122058542669978) (lf 122058542669978)) (node (lf 12819226783) (lf 94568604106782) (lf 12819226783) (lf 12819226783)) (node (lf 106993846205060452603936802) (lf 936857586157355078) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3506473) (lf 8191246171619522560036) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10134560903) (lf 3424615) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 123158389456992) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695883) (lf 1144016568390123578) (lf 1695883) (lf 1695883)) (node (lf 139653682086062) (lf 891787501600555016) (lf 139653682086062) (lf 139653682086062))) (node (node (lf 10134659219) (lf 125357412974692) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 900818891184865332) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916693) (lf 1112496869495832588) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 936830091722391566) (lf 8389615675) (lf 8389615675))) (node (node (lf 50031738707987) (lf 837756401438113822) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723839311931) (lf 900814493943660572) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980386011) (lf 882803943590625306) (lf 16980386011) (lf 16980386011)) (node (lf 3482023) (lf 8191246162823429537812) (lf 3482023) (lf 3482023))) (node (node (lf 1297089473536049176) (lf 98965375549492) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 811075) (lf 1144008874627416104) (lf 811075) (lf 811075)) (node (lf 15369789605) (lf 1112518864292118608) (lf 15369789605) (lf 15369789605)) (node (lf 3424567) (lf 8707755018878469062716) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 936857582734803014) (lf 1335429)) (node (lf 10773348927599102173188) (lf 954868683447631936) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 98530627489893313900199942) (lf 963872586382098490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892519) (lf 846751500762988552) (lf 1892519) (lf 1892519))) (node (node (lf 84122371432581) (lf 3375481) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884109) (lf 139647305891952) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465167) (lf 9150593984532266614870) (lf 5436465167) (lf 5436465167)) (node (lf 2023603) (lf 7305577262904345001996) (lf 2023603) (lf 2023603))) (node (node (lf 99516339658901) (lf 1008889888743620632) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466535) (lf 6862891440528599253016) (lf 1466535) (lf 1466535)) (node (lf 14430036119) (lf 98416625664014) (lf 14430036119) (lf 14430036119)) (node (lf 139105067180221) (lf 891816085010481166) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4093878293) (lf 878307491728326696) (lf 4093878293) (lf 4093878293)) (node (lf 106115557138589) (lf 7822284264148849655836) (lf 106115557138589) (lf 106115557138589)) (node (lf 52232909938719) (lf 882808889044140092) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293455) (lf 846761400931418138) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (node (lf 3154452519) (lf 1144019867797536832) (lf 3154452519) (lf 3154452519)) (node (lf 14027399367) (lf 1135024765385277526) (lf 14027399367) (lf 14027399367)) (node (lf 136354744303784) (lf 6936669400828223897608) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 12953428113) (lf 810733704497758236) (lf 12953428113) (lf 12953428113)) (node (lf 1513271053890756680) (lf 846751500763291656) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16980582645) (lf 8707601870102859120652) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838659591) (lf 878297595318222876) (lf 5838659591) (lf 5838659591)) (node (lf 8120639529) (lf 7084360455804573614104) (lf 8120639529) (lf 8120639529)) (node (lf 14295834777) (lf 122057803939854) (lf 14295834777) (lf 14295834777)) (node (lf 70927023841377) (lf 114357799878670) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 2080595983) (lf 107215270019136) (lf 2080595983) (lf 2080595983)) (node (lf 4228341807) (lf 1026906484464451612) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329681) (lf 891820490371940420) (lf 70925010329681) (lf 70925010329681)) (node (lf 3244321) (lf 7231970443788607258660) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3162463) (lf 13221666949) (lf 13221666949)) (node (lf 1333088032240467976) (lf 1135023667417153620) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 745551) (lf 7379562419573154644020) (lf 745551) (lf 745551)) (node (lf 1639378441399517284) (lf 7674692286165279014920) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1216014783430647814) (lf 102264246198330) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1482805) (lf 86871083188254) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 135798813884424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023655) (lf 891789700623810572) (lf 2023655) (lf 2023655))) (node (node (lf 84122774184073) (lf 107212853608476) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 7379409283991684235292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107586587) (lf 891811142442729492) (lf 6107586587) (lf 6107586587)) (node (lf 70926620958785) (lf 7231970434992514236436) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 4362330141) (lf 95666840666158) (lf 4362330141) (lf 4362330141)) (node (lf 4362592317) (lf 7084360459103108497438) (lf 4362592317) (lf 4362592317)) (node (lf 1876069) (lf 1112511167039520838) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 8707800041680603316260) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 12416524425) (lf 1135030264486920288) (lf 12416524425) (lf 12416524425)) (node (lf 1794187) (lf 900825486107148352) (lf 1794187) (lf 1794187)) (node (lf 70926084186193) (lf 8707863076682223829000) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14161240211) (lf 136349106659448) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1008908580776837178) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2007253) (lf 1112497969007476748) (lf 2007253) (lf 2007253)) (node (lf 8255135803) (lf 738675003700232206) (lf 8255135803) (lf 8255135803))) (node (node (lf 10404369013426366930962) (lf 878307491057238046) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977629) (lf 94568469889052) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980385997) (lf 936847139119169562) (lf 16980385997) (lf 16980385997)) (node (lf 3490055) (lf 8707800032884510294036) (lf 3490055) (lf 3490055))) (node (node (lf 303139) (lf 1135006071473012788) (lf 303139) (lf 303139)) (node (lf 1859779) (lf 7822284270745919422504) (lf 1859779) (lf 1859779)) (node (lf 15906676933) (lf 129750962896947) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 936852085176664124) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3277117) (lf 8191246189211708604484) (lf 286725)) (node (lf 15235063971) (lf 900822189384204346) (lf 15235063971) (lf 15235063971)) (node (lf 11953940559313576148996) (lf 9298167911833444024360) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134706081079493) (lf 6051162634893771505672) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 163834346553390) (lf 1117018065000661092) (lf 163834346553390) (lf 163834346553390)) (node (lf 15906513101) (lf 8265105220901695832128) (lf 15906513101) (lf 15906513101)) (node (lf 958515) (lf 738667307118739468) (lf 958515) (lf 958515))) (node (node (lf 29139004497941) (lf 139651064135806) (lf 29139004497941) (lf 29139004497941)) (node (lf 466983) (lf 109960827371592) (lf 466983) (lf 466983)) (node (lf 16443416773) (lf 999876089398845452) (lf 16443416773) (lf 16443416773)) (node (lf 17114816731) (lf 999883785980035086) (lf 17114816731) (lf 17114816731))) (node (node (lf 8043618172539944263818) (lf 963857191004717086) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11658900736126696767516) (lf 6862999529118679597084) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16980222109) (lf 98416626499610) (lf 16980222109) (lf 16980222109)) (node (lf 3326217) (lf 6936714446720102334490) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3539273) (lf 999913475076243536) (lf 1597575)) (node (lf 125906229469349) (lf 1008913531800387648) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 1144016571477246010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999689) (lf 1062924286097997832) (lf 16711999689) (lf 16711999689))) (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 1360121175480778766) (lf 1144050657881211000) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1712335) (lf 1112466082901360648) (lf 1712335) (lf 1712335)) (node (lf 9224480056518695862450) (lf 6051225687487578062860) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822122132367603810436) (lf 1135014318682636312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 9150287705672744402968) (lf 1368215) (lf 1368215)) (node (lf 14430150809) (lf 103366105989134) (lf 14430150809) (lf 14430150809)) (node (lf 16980484285) (lf 891820483057057806) (lf 16980484285) (lf 16980484285))) (node (node (lf 10537361557) (lf 92368305782824) (lf 10537361557) (lf 10537361557)) (node (lf 103915996946589) (lf 8265042150715703230492) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202833862871) (lf 936852088599216188) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277077) (lf 882790197950447642) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 15503532199) (lf 1117002668079775816) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 136350985551984) (lf 13490512009) (lf 13490512009)) (node (lf 1007723) (lf 8707556831907562078216) (lf 1007723) (lf 1007723))) (node (node (lf 86321394720901) (lf 85771571781660) (lf 86321394720901) (lf 86321394720901)) (node (lf 105564794585232) (lf 1116978479159509020) (lf 105564794585232) (lf 105564794585232)) (node (lf 941365585509941392) (lf 891787497708085256) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549845) (lf 8191201122429109239820) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546503) (lf 878307490923020316) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 7822284261949826400280) (lf 16711622837) (lf 16711622837)) (node (lf 16711753881) (lf 135805524606990) (lf 16711753881) (lf 16711753881)) (node (lf 70927023743073) (lf 7231817312605183361044) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 6375596047) (lf 125357413204068) (lf 6375596047) (lf 6375596047)) (node (lf 12953575611) (lf 9372062967922403770396) (lf 12953575611) (lf 12953575611)) (node (lf 15101321425) (lf 1062957276212330564) (lf 15101321425) (lf 15101321425)) (node (lf 3227941) (lf 846766898489557028) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3228003) (lf 2617319431) (lf 2617319431)) (node (lf 11342766245) (lf 1117010364661170262) (lf 11342766245) (lf 11342766245)) (node (lf 1679555) (lf 9371810779537410097204) (lf 1679555) (lf 1679555)) (node (lf 1135037413930598572) (lf 7674728314962298044424) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14026940553) (lf 109964250185800) (lf 14026940553) (lf 14026940553)) (node (lf 93091568025198314593337380) (lf 109962706681928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1531270608053633044) (lf 806229005090111500) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1693419988264583224) (lf 999876091680899084) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12416393365) (lf 1144021518205829148) (lf 12416393365) (lf 12416393365)) (node (lf 1126004373065261234) (lf 774711505353768988) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 2056411) (lf 999897533499818004) (lf 2056411) (lf 2056411)) (node (lf 3227907) (lf 846758102396534804) (lf 3227907) (lf 3227907))) (node (node (lf 4362313753) (lf 864790093830291508) (lf 4362313753) (lf 4362313753)) (node (lf 12953575613) (lf 837764099965665320) (lf 12953575613) (lf 12953575613)) (node (lf 59930162274341) (lf 108860241657907) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522863) (lf 7305793462074738245692) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 8707800059272789360708) (lf 286739)) (node (lf 55528894275619) (lf 107214866874426) (lf 55528894275619) (lf 55528894275619)) (node (lf 7822338331541218279556) (lf 837768498280611892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074083391570215076) (lf 7674476113383164837896) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 79791760605869319544422404) (lf 3539313) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611185293) (lf 126456924340326) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 9150593972437638709312) (lf 13758931085) (lf 13758931085)) (node (lf 2023669) (lf 936825693675831308) (lf 2023669) (lf 2023669))) (node (node (lf 83417800140907063963435012) (lf 94568201674776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 417815) (lf 1026943870007279712) (lf 417815) (lf 417815)) (node (lf 12618104422856248672326) (lf 1112518859728715788) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9372081034554964132026) (lf 882795691481792526) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1946378261) (lf 1135014319085289502) (lf 1946378261) (lf 1946378261)) (node (lf 106115557187741) (lf 8264952078723155656732) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135030266031079580) (lf 891802890870874148) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3260685) (lf 8191093043734633545754) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 1035935129564659776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 1135017068803883080) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711983273) (lf 6936642379230459625480) (lf 16711983273) (lf 16711983273))) (node (node (lf 7379382255801213173892) (lf 3375485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953444525) (lf 711652313672171544) (lf 12953444525) (lf 12953444525)) (node (lf 1712209) (lf 806225706286743560) (lf 1712209) (lf 1712209)) (node (lf 8121131061) (lf 8191048000041778364428) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309060) (lf 711654507528044572) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 756688307798474776) (lf 3825639465) (lf 3825639465)) (node (lf 16711868617) (lf 108859637678094) (lf 16711868617) (lf 16711868617)) (node (lf 115457138711704186634616894) (lf 107760730013710) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103914386137229) (lf 1135014319756378152) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084401006900703232156) (lf 8265105201110486532124) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918371161194702) (lf 1112511166368432188) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162395) (lf 891797397205205018) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 1144024269602144328) (lf 15503581351) (lf 15503581351)) (node (lf 1646789) (lf 1144050656337707128) (lf 1646789) (lf 1646789)) (node (lf 1925347) (lf 7305649318299359805448) (lf 1925347) (lf 1925347))) (node (node (lf 7526974222789667537028) (lf 92368641548328) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 483379) (lf 810734804009386014) (lf 483379) (lf 483379)) (node (lf 1728595) (lf 936823497270362120) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 7674728317161321299980) (lf 16443416757) (lf 16443416757))) (node (node (lf 1677910037) (lf 954870333855924252) (lf 1677910037) (lf 1677910037)) (node (lf 12416524441) (lf 9298023787849274884120) (lf 12416524441) (lf 12416524441)) (node (lf 1117010369560772760) (lf 1112473780288176148) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889590881) (lf 8707556838504631844884) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 104464276209814) (lf 136350985707640) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819325103) (lf 954857689606422558) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 107760730431556) (lf 6913040483) (lf 6913040483)) (node (lf 3408169) (lf 8707745998485074772004) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4764852231) (lf 3506533) (lf 4764852231) (lf 4764852231)) (node (lf 12416524453) (lf 1144031966183538774) (lf 12416524453) (lf 12416524453)) (node (lf 1695939) (lf 8265006138411358617658) (lf 1695939) (lf 1695939)) (node (lf 17114685671) (lf 7674737322161552801800) (lf 17114685671) (lf 17114685671))) (node (node (lf 1812111379) (lf 117660831580246) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 138550009004156) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531287650685190164) (lf 882782497342382092) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2039993) (lf 846758097832804366) (lf 2039993) (lf 2039993))) (node (node (lf 32437673631771) (lf 107213927727134) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 783720903631814684) (lf 1548349) (lf 1548349)) (node (lf 14967070875) (lf 806234503587856410) (lf 14967070875) (lf 14967070875)) (node (lf 3318163) (lf 8707745989688981749780) (lf 3318163) (lf 3318163))) (node (node (lf 1297071879068287000) (lf 1008905281906409524) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 565315) (lf 94569275195432) (lf 565315) (lf 565315)) (node (lf 13134604257418382180388) (lf 999913478498795600) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522869) (lf 882808889648119868) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1062957272789778500) (lf 1106053)) (node (lf 10773348927599102173218) (lf 1144021520219095098) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1630279) (lf 1116991675178090548) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 666607512983814152) (lf 1892579) (lf 1892579))) (node (node (lf 110510650499207) (lf 3506547) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906218125) (lf 136352529055856) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 8412724213885960978504) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371454885892) (lf 864774700667502616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564857) (lf 774704908015468568) (lf 1564857) (lf 1564857)) (node (lf 14430134471) (lf 135799082319884) (lf 14430134471) (lf 14430134471)) (node (lf 14020102025499227619388) (lf 1062939679260966926) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 33537051025429) (lf 810740301231980584) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399599773) (lf 7084387479601361141788) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690034775) (lf 999897534573559844) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 7674692296060883664922) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1116999922857476160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477224663142154248) (lf 1135023665873649748) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 126459139653800) (lf 8191020976244990836744) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 7379454317793767399556) (lf 3539325) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12953444497) (lf 756690508969213980) (lf 12953444497) (lf 12953444497)) (node (lf 1513262256791076936) (lf 1112473779482869768) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852564565) (lf 7305649320498383061004) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080563219) (lf 94568470110236) (lf 2080563219) (lf 2080563219)) (node (lf 4362543129) (lf 1008900884732313624) (lf 4362543129) (lf 4362543129)) (node (lf 16711950549) (lf 114357195898894) (lf 16711950549) (lf 16711950549)) (node (lf 1148555360443547838) (lf 108860241657870) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 846763051944411276) (lf 107214464712756) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592315) (lf 1008892085954936860) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 103366106546236) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3293467) (lf 8707863086577828479002) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 1117009265149542484) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399305) (lf 8265006131814288850990) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930661) (lf 738665114269679624) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 25840603750407) (lf 13087637648) (lf 25840603750407) (lf 25840603750407)) (node (lf 1532083) (lf 954849992085504030) (lf 1532083) (lf 1532083)) (node (lf 6107619411) (lf 1112518859460280328) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 7674737324360576057356) (lf 974935) (lf 974935))) (node (node (lf 31337759285257) (lf 1035913685531148316) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124059) (lf 6420178592157042720796) (lf 4094124059) (lf 4094124059)) (node (lf 6376087635) (lf 846758101792555028) (lf 6376087635) (lf 6376087635)) (node (lf 70926889394241) (lf 7674584206371291693076) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122058542669974) (lf 139649520590974) (lf 122058542669974) (lf 122058542669974)) (node (lf 17114325167) (lf 1116987276192055326) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 936857582130823238) (lf 15504023779) (lf 15504023779)) (node (lf 3522857) (lf 8707755005684329529380) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208302727) (lf 3457383) (lf 11208302727) (lf 11208302727)) (node (lf 11342749833) (lf 1117015862219309152) (lf 11342749833) (lf 11342749833)) (node (lf 1794243) (lf 7822320312737077985344) (lf 1794243) (lf 1794243)) (node (lf 128658297176238) (lf 8191291192222633558024) (lf 128658297176238) (lf 128658297176238))) (node (node (lf 10403094675) (lf 126453502009446) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460757) (lf 954862086713409588) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916741) (lf 891789696731340812) (lf 14295916741) (lf 14295916741)) (node (lf 8523833451) (lf 999880487445102606) (lf 8523833451) (lf 8523833451))) (node (node (lf 10404224882845128286226) (lf 837756396606275614) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064504349) (lf 954857689472204828) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980336797) (lf 1112496870435356698) (lf 16980336797) (lf 16980336797)) (node (lf 3514795) (lf 8707754996888236507156) (lf 3514795) (lf 3514795))) (node (node (lf 1297089473536032792) (lf 107214464221236) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1614019) (lf 7379508369780556333096) (lf 1614019) (lf 1614019)) (node (lf 130307497681093) (lf 114361222824016) (lf 130307497681093) (lf 130307497681093)) (node (lf 3473719) (lf 891816088902877244) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 8707863110767084290118) (lf 1597573)) (node (lf 99517145063587) (lf 954870336271843392) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 1008908582655885370) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 882780298318823432) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454789) (lf 3408249) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763625100) (lf 139651063988336) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302181903) (lf 1135024762163953750) (lf 5302181903) (lf 5302181903)) (node (lf 2056403) (lf 7674512144379207122956) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190661) (lf 83572212760600) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466519) (lf 7084252369413516525592) (lf 1466519) (lf 1466519)) (node (lf 122609976631495) (lf 84670381506574) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980598973) (lf 936852081955274766) (lf 16980598973) (lf 16980598973))) (node (node (lf 4093878285) (lf 900812293779554344) (lf 4093878285) (lf 4093878285)) (node (lf 139101174472885) (lf 8265006121918684200988) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364418591) (lf 891816085010481203) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326223) (lf 7305793443383040573466) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 6912548903) (lf 1144021520621748288) (lf 6912548903) (lf 6912548903)) (node (lf 14027399367) (lf 1026943871886327904) (lf 14027399367) (lf 14027399367)) (node (lf 1925227) (lf 7231817306008113594376) (lf 1925227) (lf 1925227))) (node (node (lf 147336437276676) (lf 3441023) (lf 147336437276676) (lf 147336437276676)) (node (lf 12953395345) (lf 900805697045331996) (lf 12953395345) (lf 12953395345)) (node (lf 114912858284177) (lf 846775145363636232) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712114405) (lf 738667313292935180) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 810733704162213916) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 7379508360984463310872) (lf 8120639513) (lf 8120639513)) (node (lf 16711852185) (lf 122053777408014) (lf 16711852185) (lf 16711852185)) (node (lf 70927023841345) (lf 1062971565098647566) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 4228112411) (lf 109964250415176) (lf 4228112411) (lf 4228112411)) (node (lf 4228341791) (lf 9150611967044938924060) (lf 4228341791) (lf 4228341791)) (node (lf 6510338129) (lf 1112497972765573188) (lf 6510338129) (lf 6510338129)) (node (lf 3277089) (lf 7305757420083579682852) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 1144030862913814612) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876623) (lf 7822284277342989189172) (lf 876623) (lf 876623)) (node (lf 139104127639781) (lf 8191201120230085984264) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1216014783430770703) (lf 107214867136570) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 33538930286629) (lf 1116979578671136798) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 76969236611084) (lf 1744981) (lf 1744981)) (node (lf 2023639) (lf 8191291194421656813580) (lf 2023639) (lf 2023639))) (node (node (lf 10268893333) (lf 1116978478823964700) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 7822131141761518780444) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255135771) (lf 936830091722645524) (lf 8255135771) (lf 8255135771)) (node (lf 70926084087873) (lf 7305757411287486660628) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 6509813789) (lf 107214061568046) (lf 6509813789) (lf 6509813789)) (node (lf 8657575999) (lf 7379535385880762466334) (lf 8657575999) (lf 8657575999)) (node (lf 59930162520133) (lf 1062958370958917683) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260715) (lf 936838891037130788) (lf 3260715) (lf 3260715)))) (node (node (node (lf 891803995751907463) (lf 3195245) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 3959808035) (lf 1144037459983581280) (lf 3959808035) (lf 3959808035)) (node (lf 1925259) (lf 9150485886046581620800) (lf 1925259) (lf 1925259)) (node (lf 202318730371180) (lf 999873892657643528) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 7748434236364146507923) (lf 136352529252472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1135012668878323776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1745045) (lf 936825693676134412) (lf 1745045) (lf 1745045)) (node (lf 17114833147) (lf 846761396367736846) (lf 17114833147) (lf 17114833147))) (node (node (lf 102815008792731) (lf 900806796221415454) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311925) (lf 1116987276057837596) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101173917) (lf 1112503467505221658) (lf 15101173917) (lf 15101173917)) (node (lf 3178761) (lf 936830094944108564) (lf 3178761) (lf 3178761))) (node (node (lf 6644080675) (lf 1135014320561684532) (lf 6644080675) (lf 6644080675)) (node (lf 1613893) (lf 8265006128515753967656) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 129750962987116) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 8707863105269526151228) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3309885) (lf 8707755023276515573828) (lf 548869)) (node (lf 1351717) (lf 954870335869190202) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 1116985074618597416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134706081079461) (lf 6936606350433440595976) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9740061028098481635332) (lf 3441009) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 163834346553378) (lf 1135032463510175844) (lf 163834346553378) (lf 163834346553378)) (node (lf 14027432077) (lf 963875880890449984) (lf 14027432077) (lf 14027432077)) (node (lf 811091) (lf 846753699786244108) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 702645114081869848) (lf 46731190542357) (lf 46731190542357)) (node (lf 466967) (lf 1135017066924834888) (lf 466967) (lf 466967)) (node (lf 14295802005) (lf 999897532962947084) (lf 14295802005) (lf 14295802005)) (node (lf 17114816699) (lf 1062934181702746126) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618171440365453450) (lf 86870747643934) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227950108) (lf 7084360458003596869660) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1135030266031145164) (lf 846775147242684452) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 3178765) (lf 7231862351899992031258) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3162443) (lf 1062963869859545168) (lf 1204363)) (node (lf 125906229502117) (lf 1026926277485690944) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 900825490133680192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711999657) (lf 74775380738056) (lf 16711999657) (lf 16711999657))) (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433767) (lf 1144052853146370172) (lf 1433767) (lf 1433767)) (node (lf 14966972615) (lf 74770213355528) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 7231817308207136849932) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309074) (lf 1143997877564981272) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023575) (lf 6862900447727854010392) (lf 2023575) (lf 2023575)) (node (lf 15101255881) (lf 107764152565774) (lf 15101255881) (lf 15101255881)) (node (lf 1139548161054703804) (lf 936856480001851406) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103914386186381) (lf 107213658914856) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971885) (lf 9150485866255372320796) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025097375) (lf 936852084572684348) (lf 123710025097375) (lf 123710025097375)) (node (lf 3375385) (lf 7674737332057157451802) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 11745419427) (lf 1117002671837872200) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 138550008840304) (lf 14027399365) (lf 14027399365)) (node (lf 1941739) (lf 693629117995892744) (lf 1941739) (lf 1941739))) (node (node (lf 95117487743109) (lf 86871083409438) (lf 95117487743109) (lf 95117487743109)) (node (lf 105564660367504) (lf 756691608480841758) (lf 105564660367504) (lf 105564660367504)) (node (lf 1008921229322190992) (lf 891811141637423112) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980549813) (lf 8707709956493916209164) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429708439) (lf 900805696709787676) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 8265006119719660945432) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253227720) (lf 12013535246) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70927023743041) (lf 7305604288900155785236) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 52228882915343) (lf 126456924831846) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 774711505487986718) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 1112518863486812228) (lf 15101321425) (lf 15101321425)) (node (lf 3309861) (lf 7305793448880598712356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3375461) (lf 4764803079) (lf 4764803079)) (node (lf 11342766217) (lf 1135024763170685014) (lf 11342766217) (lf 11342766217)) (node (lf 1794253) (lf 8265042163909842763828) (lf 1794253) (lf 1794253)) (node (lf 1067481769849749676) (lf 8191237149027105013768) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114358941221000) (lf 116557897359444) (lf 114358941221000) (lf 114358941221000)) (node (lf 93091568025198314593337364) (lf 117659288076374) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287650685304852) (lf 1112473779751305228) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1693423836756623416) (lf 1062926486464200716) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 12416393353) (lf 756691608145297438) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 6641584557038233780252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794203) (lf 1062930883168067604) (lf 1794203) (lf 1794203)) (node (lf 3252619) (lf 7305793440084505690132) (lf 3252619) (lf 3252619))) (node (node (lf 6509797401) (lf 878307492533633076) (lf 6509797401) (lf 6509797401)) (node (lf 12953559225) (lf 900814494748966952) (lf 12953559225) (lf 12953559225)) (node (lf 64328208785445) (lf 108863664685126) (lf 64328208785445) (lf 64328208785445)) (node (lf 3391797) (lf 7674728343549600366652) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 936856483223175236) (lf 548883)) (node (lf 29139809902597) (lf 1116999922454822970) (lf 29139809902597) (lf 29139809902597)) (node (lf 8412634141899923931268) (lf 900818893063913524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 8190984947447971807240) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152083657170950) (lf 3359091) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15906218149) (lf 1135033563021803622) (lf 15906218149) (lf 15906218149)) (node (lf 1941709) (lf 9371954901322555981888) (lf 1941709) (lf 1941709)) (node (lf 2056437) (lf 999876089398542348) (lf 2056437) (lf 2056437))) (node (node (lf 83418980732527781374738436) (lf 107213927677976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 319511) (lf 123154966904928) (lf 319511) (lf 319511)) (node (lf 12618104422856248672278) (lf 76974404296716) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 891802890870751246) (lf 2072701) (lf 2072701))) (node (node (lf 1946378253) (lf 1144001176099864606) (lf 1946378253) (lf 1946378253)) (node (lf 103916399665325) (lf 8412526031313100505116) (lf 103916399665325) (lf 103916399665325)) (node (lf 1135026967093543068) (lf 891811143516471332) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 3293453) (lf 738675009874329626) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 105562445316160) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 1144024268058640456) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711753897) (lf 7231790284410349322248) (lf 16711753897) (lf 16711753897))) (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745468561) (lf 810731505474502680) (lf 11745468561) (lf 11745468561)) (node (lf 62128917192783) (lf 693629112828510216) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566565) (lf 8707556834106585333772) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 878288799225069596) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 810742501127651352) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 135802974158862) (lf 14430052505) (lf 14430052505)) (node (lf 17114816735) (lf 936857579513495566) (lf 17114816735) (lf 17114816735))) (node (node (lf 10537312397) (lf 1144006673658003496) (lf 10537312397) (lf 10537312397)) (node (lf 9298023808194401697964) (lf 963856089681149980) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8265145767599913156766) (lf 1062952878165819452) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195163) (lf 8191291202118238208026) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 1008922877850550356) (lf 15503515783) (lf 15503515783)) (node (lf 13490495625) (lf 1144052855360962684) (lf 13490495625) (lf 13490495625)) (node (lf 2056427) (lf 7674584199774221926408) (lf 2056427) (lf 2056427))) (node (node (lf 7527046280383705464964) (lf 107213659177000) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 417827) (lf 837756401773658142) (lf 417827) (lf 417827)) (node (lf 5839167571) (lf 1112503466297262088) (lf 5839167571) (lf 5839167571)) (node (lf 991351) (lf 8191237151226128269324) (lf 991351) (lf 991351))) (node (node (lf 1677910025) (lf 963856091493089308) (lf 1677910025) (lf 1677910025)) (node (lf 9150449853405299277976) (lf 9150593950447406153752) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253129368) (lf 806234503185203220) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889590849) (lf 693635715065659412) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 122056462254230) (lf 136352529481848) (lf 122056462254230) (lf 122056462254230)) (node (lf 12819325087) (lf 1008900885134966814) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 135802840416324) (lf 7181475939) (lf 7181475939)) (node (lf 3424553) (lf 882795695508586532) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4765048839) (lf 3359079) (lf 4765048839) (lf 4765048839)) (node (lf 11342749833) (lf 1026943873429831776) (lf 11342749833) (lf 11342749833)) (node (lf 1794255) (lf 864793390553235514) (lf 1794255) (lf 1794255)) (node (lf 17114652847) (lf 8191246156226359771144) (lf 17114652847) (lf 17114652847))) (node (node (lf 1812127763) (lf 123154967126112) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 139649520631934) (lf 101716973625493) (lf 101716973625493)) (node (lf 1745107) (lf 882803942651101196) (lf 1745107) (lf 1745107)) (node (lf 8523849851) (lf 882786895388639246) (lf 8523849851) (lf 8523849851))) (node (node (lf 50031738724379) (lf 810734803673841694) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738222026805) (lf 810742501396086812) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 846761396367941658) (lf 16846119067) (lf 16846119067)) (node (lf 3326211) (lf 882786899415564308) (lf 3326211) (lf 3326211))) (node (node (lf 1297089471254331416) (lf 1008913530995081268) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 581699) (lf 1116987276863143976) (lf 581699) (lf 581699)) (node (lf 15906676963) (lf 1112511167710609488) (lf 15906676963) (lf 15906676963)) (node (lf 3359031) (lf 7674737350748855124028) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 8191291226307494019142) (lf 1138821)) (node (lf 10773348921001831055364) (lf 900825487919087680) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630687899719) (lf 900822191598796858) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007367) (lf 693629111150690312) (lf 15504007367) (lf 15504007367))) (node (node (lf 92919001325703) (lf 3539315) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915460010125) (lf 138547794247792) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1008916275210747976) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 6936642381429482881036) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371656237060) (lf 878307490654584856) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515671) (lf 6420169582758764707864) (lf 1515671) (lf 1515671)) (node (lf 14967038151) (lf 98416222961678) (lf 14967038151) (lf 14967038151)) (node (lf 14020088513050675347516) (lf 90168543707150) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537051025421) (lf 837761898996252712) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021037) (lf 7822257242551085383708) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701911) (lf 882808885621522483) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 8191201130125690634266) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855876) (lf 1135012668542779456) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 1144030865128407124) (lf 13490512069) (lf 13490512069)) (node (lf 1117019166727536808) (lf 8707529810309797806088) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 12953428137) (lf 94568470151196) (lf 12953428137) (lf 12953428137)) (node (lf 1513271052884099144) (lf 738665109102297096) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7852564533) (lf 7674584201973245181964) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838659603) (lf 107213927710748) (lf 5838659603) (lf 5838659603)) (node (lf 8120705081) (lf 1026915283241828376) (lf 8120705081) (lf 8120705081)) (node (lf 15101239449) (lf 135803645329422) (lf 15101239449) (lf 15101239449)) (node (lf 70927023841401) (lf 999913472794427406) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1302559) (lf 107214867365946) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 9150593952646429409308) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 103362683920444) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178785) (lf 999883788262293530) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 1117009268907638868) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399305) (lf 1008901981559586862) (lf 14027399305) (lf 14027399305)) (node (lf 1639371844329750628) (lf 7231970428395444469768) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1215997190170861574) (lf 107214061830190) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466531) (lf 1008893187614048286) (lf 1466531) (lf 1466531)) (node (lf 6107586579) (lf 74775381041160) (lf 6107586579) (lf 6107586579)) (node (lf 2040055) (lf 8191246158425383026700) (lf 2040055) (lf 2040055))) (node (node (lf 3825410057) (lf 1035935127148740636) (lf 3825410057) (lf 3825410057)) (node (lf 8254890043) (lf 6862900449926877265948) (lf 8254890043) (lf 8254890043)) (node (lf 8255168603) (lf 882803943187972116) (lf 8255168603) (lf 8255168603)) (node (lf 70926621089889) (lf 8191093040436098662420) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 999903581552459926) (lf 139651064365182) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 1135001674701570078) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 1112503470458011718) (lf 15772475619) (lf 15772475619)) (node (lf 3162411) (lf 891802894763343908) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3506535) (lf 13355786375) (lf 13355786375)) (node (lf 1515689) (lf 1117015865977405536) (lf 1515689) (lf 1515689)) (node (lf 1925315) (lf 7896107289032050409536) (lf 1925315) (lf 1925315)) (node (lf 139653681889454) (lf 8707800026287440527368) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 14161191059) (lf 9664815216) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 1008905282241953844) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916693) (lf 891811141905858572) (lf 14295916693) (lf 14295916693)) (node (lf 8523833403) (lf 1062930883167813646) (lf 8523833403) (lf 8523833403))) (node (node (lf 10404368998033204142098) (lf 878304192522305566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860085) (lf 963864888726962204) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980386005) (lf 891797393312735258) (lf 16980386005) (lf 16980386005)) (node (lf 3547567) (lf 891794098670321684) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1116991672963498036) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 8264952085320225423400) (lf 1630403) (lf 1630403)) (node (lf 130307497681061) (lf 135803645722704) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506487) (lf 8191291220809935880252) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 999907977518104646) (lf 1138823)) (node (lf 99517413499043) (lf 963875882702389312) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 102266125025338) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999717) (lf 891787497707782152) (lf 16711999717) (lf 16711999717))) (node (node (lf 110510650499205) (lf 3424633) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 1135043454868357240) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 135802974158899) (lf 6375989263) (lf 6375989263)) (node (lf 2056371) (lf 8191020978444014092300) (lf 2056371) (lf 2056371))) (node (node (lf 117110136316053) (lf 107212585173016) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564839) (lf 7379400274593406222360) (lf 1564839) (lf 1564839)) (node (lf 122609976533143) (lf 90163376324622) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549869) (lf 999902477677985806) (lf 16980549869) (lf 16980549869))) (node (node (lf 33537050976269) (lf 963862688562855976) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557073053) (lf 8412580074508629049372) (lf 106115557073053) (lf 106115557073053)) (node (lf 105784551419033653416149022) (lf 891816092325429308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 7674728324857902694426) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 3154436131) (lf 1008916280780783688) (lf 3154436131) (lf 3154436131)) (node (lf 114912455614601) (lf 123156845953120) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742819) (lf 7305604282303086018568) (lf 7315742819) (lf 7315742819))) (node (node (lf 17985282052) (lf 3309953) (lf 17985282052) (lf 17985282052)) (node (lf 864786797510852752) (lf 954848892573876252) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 123709085524113) (lf 846751504722788360) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712114389) (lf 7231970430594467725324) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 878300893853155356) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 7822230218754297856024) (lf 12953526453) (lf 12953526453)) (node (lf 16711950537) (lf 129749620252686) (lf 16711950537) (lf 16711950537)) (node (lf 70927023808625) (lf 122054381387790) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6375596059) (lf 116561320181844) (lf 6375596059) (lf 6375596059)) (node (lf 8523341883) (lf 1116978477548830748) (lf 8523341883) (lf 8523341883)) (node (lf 8657838175) (lf 936856486645727300) (lf 8657838175) (lf 8657838175)) (node (lf 3326241) (lf 7674692301558441803812) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (node (lf 1333096278779019272) (lf 1144030866671910996) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 876635) (lf 8265006135112823734324) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 8707709954294892953608) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731940489) (lf 105562781081664) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286613) (lf 1134993977180651550) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 98415686041612) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 8707800028486463782924) (lf 2039929) (lf 2039929))) (node (node (lf 10268893321) (lf 1116999920441557020) (lf 10268893321) (lf 10268893321)) (node (lf 138001528627387) (lf 8264852999531353325596) (lf 138001528627387) (lf 138001528627387)) (node (lf 12765696389844703002650) (lf 936847138716516372) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 116061638510494949099438144) (lf 7674692292762348781588) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 4362330137) (lf 1116988374428614702) (lf 4362330137) (lf 4362330137)) (node (lf 70922862567481) (lf 8265006123018195828766) (lf 70922862567481) (lf 70922862567481)) (node (lf 59930162520101) (lf 1062958375723958342) (lf 59930162520101) (lf 59930162520101)) (node (lf 3309867) (lf 8707863092075386617892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 7181131823) (lf 1144037463741677664) (lf 7181131823) (lf 7181131823)) (node (lf 8634058124478226382986) (lf 8265096213702441074752) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 202317723697232) (lf 1062924287440945160) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 1220629) (lf 138548129915004) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 963880281084444744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 936847138179645452) (lf 16443416773) (lf 16443416773)) (node (lf 16980599019) (lf 882790193923571726) (lf 16980599019) (lf 16980599019))) (node (node (lf 120407194820755) (lf 900806791725080606) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570810909) (lf 1135001674567352348) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980385949) (lf 999897533902471194) (lf 16980385949) (lf 16980385949)) (node (lf 3211529) (lf 8707863083279293595668) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 1144013270727770164) (lf 319523) (lf 319523)) (node (lf 55531042054213) (lf 8265042157312772997160) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547845) (lf 630578715562180616) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 999902479959965756) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p35078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe741d389b993721d6c4e0509988f611ac2c6909d073e426284fc6e505ca21bc44e509da13a29e43a78a22a13b1d343ad8a36a13327043a689d0a1170f5c0e64a9f89fa04aa0e9c3c90399073e0e7832103a504f636c813c93ef133c3ba884709cd277e0f789a98f1222ac3dc41d787ae075a481c5c90b1123ee1e2836283af02e40a381d69183214443ac88b10e91ea645887a8911f1de4447868a8f4f420c3d3480b901621be45887e68fdf1c1c39a47cf8ef21fbc18846c991421f3a312c8b910dd153e05b85c701cd14b6845852d1352153c36486251199222644588888d931b5c2a1853113421d743a88999135604f61e586fd027a1cd2312d0ab016e1b222a7c0b7135e1d144d08543211a23342e480e68a5b422c855852d0a9e2a8c3a38a33216e23ea2a7c0b70a9e19bc31289030e8e23045114903816e29f4460c5430d934234073466f8eba1d1451d462591be1d1c481454f8a9e150c2a2853d0c4a240c3a288ee8c4b27dc15a909e8a9f02dc84680e71182240c3a2873911de23fc29a853f11c602142bf88e71182009c00b88c5024a42c2296c54f2182277c84e90ab211614b447d82bb139914b684683cb08fa11ec05b802b0052009c37686e90c4a18ac29c852d0bb2136c337875107d2039c36486d908f611cc05c90b30b5e073418e8a758e5e1a92337c47d08e623bc15a86748a9f43044ef909d2156422c2a7866f11eb23bc15d89c08cdf423405b87510cde1bf4475c0e711fd19be376908d07961b6423e84730e6a19bc33a88eb09620ad447148eb88fa11cc33a801f005641dc53a82b5054e0ca428c90c511c6021473688f5082e23aa53acccb056a4262337c3cb0dda42343378751016e0fa407386c985860e8447f454fa11a1b6453a854f1242154431c863b148a1d4436484d90baa12c40428a9f19961bf4352508d803e005c84650c193be42741e5908b003e005c1a490cb2182057c05782bb056a433486189cca19b1b6423e84730e6a1a7c8648674a1970f2c36c85450a5e29d409e87510e6a1bf454f50c1a15642744fb89df07961b6484588fb0a6204f439a86fd11de1d4447f49f7816e039a09ec47b08e602e40158029003e005c2d7813d0399277e84e83cb215602dc86085410692150c29b852b0c7218ec5328a550cde277c11d89f701ce23ea4fbc6d50db202e403f909302be07344c5813913ee1f2c3bc884b2076164c39a869f2193186c19449f784be096c196820713ee431e36582fea183007c00b908d213a42ac2e190c0a18b02dc07388c0a18302dc07383cb0172074c47d86ed0a5243041f490b3073e0b0a860c027002e14d429f81251182238c47388c7118a021408380b91c2a38d40e38e28a17b26e43ae89c0a17310b4663509d8db242ac845909d07aa430485d90bd0dfa1cd485c90c388f611cc05c801f002e1164058815f0a6207342d750b9816e039c85c80b701ce237a860d09d21821bb42a185290b8642ce1ea86d90e6a1a7c85950c187aa1b648458a330ea62a7c37e90bf8b861cd284ed0ab213a0b1285cc75d11dd427684580b7003e005c07384590162424c16090b9217614f484e50bda17a1d743a88a36a17b288c3a98a78a17728cc3ae8a74a173422c235802b002e150c29b86390c7628cc20685d50ea62a7c37e86c30cc21c9c145860ca15711cc23590aaa16f11f423990b5856a19da859c0b9004e007c1ea81d3054e052419450b1820e42b605c80b7215a38a2857c6d5082e184a856c18f1c01422e239846b211642ae22990a98b921302845d08b08fa11cc05b801f002e2a4c33a8625139242a416280e70162424c29e8543213942a615d88f683af16ac0eb50a789f21032852c2d50db21c1c35250a3899e138a850c2d305f50bfe16982fea13f424c84ec47b08d602e405b85870b1206d41d583a30581426e2928588a133238c04288c0a12f11ac2c6509588f611ac2c75093803e005c848c1630161423e22c80aea11b1164058508b91ee0abc4e4508990de22e43e550878e9228ba842c6430cb1420e45c884aa1033834704842d1c1541fe1018250a0fb20543d2c8850f4941ee2b3818285f30b4c17c4b4d85aa1c0c1b44b4b85aa0d8a5a4cb4b169219545a6507987961cd283bc517084521fe43f88139132204a81ac49100a606bc06647f380ae40d23f1c2a506221f8c45087f2884b0fdc2125075816e015c24680cea0e70a34067413d827e04f42d7847b006541c61a68244a08302dc820506f91521f5a3b3c0bf0f161d9c4098404a0db0cfc1f4506b87da179420247df87da179402484048edb1db43ef50698c8e11fa833c04907da101410c88170f8f21843e350658ad21a923ecc8ab0fb1411682287d8a0c715b423f503f808240fc05f50618046006c82fc279015d206e454881aa0bb190c32b505b91721fba82cc7d711521e1a82bc06d01b5415613a80aea0a71214828c4a5098940e61eb86fd2071413e22e8282a09b1e1c825c8a90f25412645487aca08f1ebc822c8ab0f29410e44088610f1d410624380cea07f085c3e2c78b099722643e244c98992118c265503d8d621c5281dc4cf0a1d40e636c85a90e69091636d8245065140de1e8870706cd40d6246840ea06714840a08550a06317342f4502f84ee09a419443e386560dbc1f1502d8b9a1842370c6cf0dc140ae19583351685) (ReplayFast.packedGroup 6 0x272409e83a111a2237a473c4530981237e4e687571381234609784730c4e11f41588674919b0b2c296c6ad0a59212e28b85ae8cdf13bc352452d8d9e0cc484f41d384e20bea09ec12f08fa11cc235852d0d7618b409e866f14e2074c3f6c2b7139119be33782b703a6288c3a38a7c827b1aec37e813d0e4d1f4639a83d587aa19d2337c46b08fa199c39389c10dfa1d144ea452d825e079415b852c83cb079453889351525079685d81e50eae288a296c9cd13821d5c4e441e58eb21d6c53841d38cde421c54d413d8c4e18b433382ab0ce904be296812f13421f42097c52d0fa207940e9812f027a1d043f683a113a90e8e36786ab20761b9447f884a827b0d241e5813d07460fa209ec47b08d604f23f6c34907d20f2c50447d183ca074c097852d0fa224341a483cb07d20e844e047d18a5a074c74b47ab84b20c4482d87ca8a9f27fc0858a5c827b426c09e41e58a5a074c84e89b9079604bc1a4909907d1074e097852d0a8207942a785c90afe1eac0e98a368f571eac05b80e7017206d4858839f11a11eae00f801700fe02bc4f986ad134a28dc15a89510476276a3bbc3d113f5153e295853701fe046c2a786ab0d5a27a22a7c54f0eed1de611d89508eef1ddc2bf86cf1286299c3a58a608eef15fc52c47738eee1fb22a7c33b06622652286c2cb05cd0796296812f0a6e07944a586ab0a56253c26787ab12620cec367891c83cb1eac097852b0a6e14b40f2877302c614342e480b701ce076c46f450d825e14b429b85410a561dcc0b1801708d600ac20687d10b8e153c3bc88c70b5223342868a1f0e8629aa466ca5d0e86286a3bcc967133216a43a189ae8a1b164c239801f0056108c46385a90a1a292c3a18a168a1b0cec26786ab0d9e02e405b86e5113622743bc87711096210428684e9085e10b4840818f1c811f4605c81cf120d1dce36780b90b86073c3e889671302261419d86ab128507963d5812f0a5614dc29686cf017207942e181cf0ee60cec3e889810d561b9444e88b1130a133c42084e68fa302e405b87d11d3e063c7a547d1817207140df8ee88ee7233415d899083cb04bc1a481e50a6e005c235802b0a8210342958473003e108c23d80b9004e058c095839d11f60fa41e583c90b6e1dcc4ce899f132e26bc4b3816d0b3a3e847d4842f1c851dce0138017025e14dc09582d306921b1c1ce82fb040e0fa41e381630f5614ac29680b70b92039c473833b0d9e1aac372889d11461dc43b988410fa2139c12c84cf047627624a1c4cf123b1b9447ac4e711d72274452c8b110811eae09788a50f5624c2452c12f0a56150429b852d0d9e0cec0f287ab1296251c4a786ab0dca226c3bc884b099e1b3c452841712aa1b6c475892b027240ec2c9859d12c61bf483c89430eb22562475c0b9039e04fc2d481cd12c60f243a18942914b02e4288850d0272164c0e7892a8f57063405c85c3039e172429b801708d600ac2a0840d0a5611cc00f8423016e06647568e831d523aac75381c5085a25f20f2c12f0a6e42520e9c0b9016e0e6c0da412f8a5a079409781d3154e1d2c54d41d38a5a04bc39f8737152d04be0f2852d025e249c39f891c825f04bc03f88f50afe079429680b9016e074c2e485c301ce073c0ec88c683a7258c39f8958825f14b419e88eb11ea009c00b87ab0afe04bc07f8123024a05641ce833f0a460fa41e489e0825f23d4475852d067a1eac2bf80b9148222940ac812f0262263c0e9892a931f02e400f8017215a170c05881cf0a4e2782452c8f50afe02e4452896f8b86073a452c8a5127a04242bb894a914b04140ec896e8f5714b419e86cf0f561dd4452898f0d561b924c7c1e50a5a263c52e873f14a12906169839d067e1b1c17e498f8aee23d2485ca4b0e7e2902475c1e511ea14b405c85c30afe073c4758743124e077c4c748eb8172073c4a1891503b225e20f2c8f503ca23aa483c9790eb2261a0f2d0ab14f215fc0f289151216076c48341e5a16625e40f2892aa167077c0ec8942a1571bf436c85c320f123fe45c889a91d723d485985c90a5a02dc85b88ff00fe23aa47fc8ff0a5a269447a80b7003e005c85580e7047602c44a885330d56296285bc74b11ee0aec4e450b38a5a28de51b874f0e9628ba51bca970eb228da4a8c33b0d9e2542858c8ff0e9e237a4d5c88b0fa126964d5874b1349296652c874b14a142ae15a89da94f302e42d481ce93f702e416a870706d527ce4fd874b13e5278609981311309276e4ed874b13c1227e450889e937326e453e873714f126e63a68741154d2436538873f14f923d6296847b08d6009c00b890d0b1226e40d8812911ea268474bca230eb229c247ac33f07d20f2c47a8a098eae1d0454d49b98a5a2434235847b0b0e162405c80b7036a0e8c1d589b886030b4c180490d8a5a13f427d890c91f702e416a88fa93db1bf4393495184be1b9448dc7d11116228a486c47b08d602e405b890d036a16345a690ab12361d5c48e81e712b1246e05c80b7036a27b448d8951141204141ba8e97031e3d0a855c0b9016e06d416982fd067e268448d895103ca288a4d0c757126b1d6c517490da132160c48689a10eb626641d08990921b0db4367833b215624344f6891b12a20b2c356810505ce1f9c3b8889d0dc924363ad90b1074224d40f3890ca16324540f38942a157)) (q (ReplayFast.packedGroup 6 0xb4c17e442787ee109a211c3f7084517661fd85d888170fd4205441387ea104a208c3f50821103e1fa840e819f02dc06740cd816e0332290c6dd0a41182e1fa860a933f0fd44cf4885816e40d23f9c3f50fe5217e442885ea1df20443bf50ed8bb643ae13882308c17017424485050c16104a874c4a908fd42b62b290aca1cf0fdc21b899ea1cb1e243ca4a138912284a871c4a710954386231846f0b11437e2f885ff0d4943761fa84f90825436e104810ca1b3190c4cb478991561e2286ac8ab21a9435e02185e50ecd435602187898f1202fa866c0732199434e3078634a1a313e42a450cf8aca1c9a866c0750651432e25b90c5906a430e45587890181430622c8e5aa17f273404487ab86721eaa844d08904b142f6202887f0cad42ee26e90b68f0b20243c250b78a16052c2a440b5886212da059c0b3002a02d2859c6c30e4d42c61fa848909f20174206423780ce2732117c237003608ba856c5630d4942ae006817aa14f1164056427b84f60ca2544c19d1511427e3b687b48ff30c4440687f894fb0d5457d47af91561eba3deca7d0f7942760168128a0e3154431d90710c61426e35d8726a1330fd4244845100a2429a843c77f20b722ac3c4503787f211fa4f4c0b913d1298616a90368e0b1c1439a47d794c21f5a1b3c2d5079e0d9a7a5c2d506cd3a5e3528a4b07f611fa3d6c7ad021e22a43cf4aa78c0608ca439c8a110e523de2e188f6912322443454aa382f600341434a9b80a6068407a812a952f0d547d94a93804608c2544c1911d552a0e0c8819b1e9129f6442878290fb21f4455883494f313742c747a18efe1e0645587a0812322643c0808f812200040474a7188a61542535c50509ea292a533c42b09811e8e44c87a294cb03b40bd4a619152203a427c8a1109d2976010818906cb0b541b24a5982a2287c0f68a558f5a22a43db47bf90121efa528c47f1497193c32686a490830fd4028844f081d1ea63d48840948b03b40864a418ac227b42d94a3b805e11fa51bc14b024928ce39985b2945f1c0c1b24a2b88fe289e1fd86a4900722ac4014a23a0de21ea50fc45b12292016442880494370d541c2479190121e4250bc1970181284e27c8588941322143de49ff8ac216ca4fdc0b901ea41ea4f9c19d018127a607a856d0305279601b80be93c31b7436c85b693b71b7436c85ac93b311a423189d58c3219d2375c6eb0d49273601b808a91ff063c4ce80ed11fd1ece44287b2939313f40d8858a9383014405849b98a0204924d7c50101ea016c09249a585b20b5c01949a18c3210e421248df8086237a013c0270032124c069499f80b61224283840c933b00fc0cc80bc933308f48164997807e030c82186569103218444045b5891a034a2d8c5b508de16c23f7c6d907a21fba39ac6d90e690e3e1cb83638e061c9a17dc2d5071e0bf417d836300b2087c07a8032932b0144227841093231bbc36887390e55263e169811b06860bf24aac2d512a9262e0fd903e8f271e4c454877c930b186c1284831906211824c0c811106925f60218979817e259e25a89638f22202441e4955879e0d8a4a7c0bf0f16022c4a3c8990f01250e26e8586926b22ac43e480b901614321adc2cd02da0d6a493c2cd06b5248618b8315039922de45c88b6923b15640e38176922b03b40bb490d91a202fa485c795102322ac40849078f0e02f247fc17711f741243c348df91be02f247bc4fd0b11237e20188d18f22202440c47fb903e22643cb47ed90b622a441947e7893a01b406086e7a09a03622a7c16301591336084850c868f22e43fd41d38d9e1b9a09ec1d3025e04f43f68a2f0172170c2bf81cf12b2076c4c341d3827a15dc266813d215604bc23e847303a6188c33842e7864205a20e9c12f099a0d1c09e857f08d600ac01380170826234439f896314ba2a24173854112160ffc2a7812b05a61b1c1ce81d28a9f02e405b8a410a9e1dc674c818f1e890b9e52e86ab12c61b3c05c8027002e04944938a41067a041c4ff86e5059622743b887e705ce0db41ba8b4d1425234623e847311a219c4015846b002e104c2bf80b9004e189c3148a551506257452283ff11be049449085c3020e3dac7a281c71ddd237e55181b708f611cc05c80b70a5629942db859d1f42063c76748d18172237c31388d091bf11f4239867091a325bc4c544cd91a204f4097847d08e613344bc903914761cfc0f28a32899b234409e812f08fa11ec239846b005600a4013801f002e06dc2668a330c5e189c29a85290c5a285c211840d1456286c50f88df144e105c51d85b707fe167480244cd91a204f4097873f147615dc2e184cc8fa317bc35244cd9436133450f84cf0056009c23d84db0d561b3c3e888f70c4618a43638a27142e27941ff83310dca23ec44e44cd8d561bf436c86cf0a4e14ac2d28a17122a1cd43e8833d0642186431186e50a42289c44e84cd07fe23ee3b8884109c5234609e812f0eb2234447d862311fd23ee47d862911ff170c3e8c6fd0db211f423987d091f711f423d802b0052009c46f86270afe29e44ae81db13151dd63ba884709c523de37e86d90e6a0c6430a86a491bf1bf436c85d90c621aec29a852909b61a9418c90be91a31d1c3ac812f08fa11cc55181e58c4e19c209ec473025e04f40f2862708fa19d415582b3217a23da09ec13d0742) (ReplayFast.packedGroup 6 0x1e2c440904b1036204c82b914101b20a7c0db81bb038a07047ca8ff7034a40cc2178e5b0b862284231846921e316bc28590f091433fdc2e18f5f053e010c7fc806d093a368c6d3918d11423efc2f2840709ba137c27085870e1e196c31e863f0c8220b442984ab0e5a43c68788674914301b424e804f04ea12ac44885af0b66142c397841f1142183c05885310c6d463602185db080e13742c386c3113140ce24e806d0316010c05e87870f16204c40d9033083a224c2028e5b0c1e3efc2ed82750c69462e761806d093a43044cf8f5f036a26742b38787209603640db81c51fee122427c85c30816161c2ff8898a313191c831c0b920c5461e0db81bb13f63e52834c49520d146162c7818723070f3c421518182a22aaa860d0c11d8545f60c580c0a18343042208feea2f301840445167a2ce02f2860c49d00da43048bc917d1ebe45243ca905b089a3f9c8bfc043017d45f6215803f08b2396c8bdc151011145e63bf877d20b6412c8bbc99d1ebe45268a080d9036e06ec8a450c1885640cc8605079834a3e52819c18b00da127403f803720f21e1c3c5904b128e40cc04481bb02a23e540d28f5e84f712a413d51758bf61fca8b9c6190c6945c6249829900aa034a8b7c64721d108361068114932b122c4ca516da1ca415a10ec21d006545ae09186cd024945a605f916791a210128b2c64b22c7192435251618246049436690a0822700b4074822d05b6044a8afc41d053e45763078674a2b742b4352864b08fd45662ed840490bb1fdc42e49b980b626e28abc29f229b191c4ea51418ac2159c7fb8f950cbb127c8a04607805a08c2302c48f0bf613e4205412d883a1fec82b4127825a006409345f783f63efa2fac48f0c0e17dc8a64409891617d43028409215a163c32e847ea2ab019c01b87870f16206c4a38813083a08dc20284030b9a08f430886b510e221642f45153891e198c8a8c71f206f1c6485690370d49453e24785f90bde4536856858d0b121c64337514b879a210a8a4d07b1f29451e84380bca28b191c1478666a2871e5482d89e4a283071c06c50dd80ba4372455c78f0f0e1db482588aa932b17ec4ca513fa1861e5289ec761120d443e2fd910ea2771c3c33151398872103a304c05d0c12104a89bd04d01851f462fc87d0a26b1104435504fa09e2902899c46308e2199a3bdc8750ef544c682c82828997132c3c580c2a1bb122c30490dca25f1ecc23051298c8e199a27fd1290c961924278c4f109fe1a92896c8190f2202f2895c5fd0ccd44a624585fb0ccd449e2159102a24b014c095512380aa0a340655121800a0a0a88fc5e501da0fb432181fb08c220c441387b30f92204c0bb82190216101a1b3c70b06cd447682580d8a2371ecc3cc80d8a233186431851178f2a036288ac3ed0f8620443b182190206101a889d04505054446301910f80ae124486e510d8c22178c87c510b83f60a0a884c6190841418e2559062a20f1374209510580ee00ca881c51708411dbe32181fb0ede20c2880c6430fed43be8778404a1ff206c20d50fd891a015c0664a59840a296287dc4590aa143e64308870a1ef1ba452550f58c3619d2879c44d081543c6307841ea1af013c13780aaa17f0d44143507b81ea060a83cce5b20ef00dc05e50738912016c2838412a077190c3f849d589522752819ce5b205b018406c4a5d8952108a52cc5f30c2a1762106c20d0ec1290603080da946703d40924a2f930a0ca24d0c275016126662d987078e0e0f441b248bf838e247445cc00901b122c62b084ab0b6509ee30c842484cf099c13d48af80c21e1c82580da9157036c0058282915300dc85f48a1803e297244cc4ab1481225e0c68a588ecf010c3b348958dba40ca05ac4970169224e1f690d6912312ac519488b8da62662435c4a720ed21a605b907290c71b4c81646138da6184a308c6d30c21100e1f68402880f0fb4203440187da1002202c3ed0809143e36a850e8e5b1b5481d46e38d9e1b8a372c6cf0dc9144636a85108da31b44396472b8da21caa20fc3ef083d10661f78418883b0fbc20e42e585960b92174c2cb05d1106e1f7841a87c70ed41f1484385aa28ba406c4a91341200640688008fcb20343f247d5901a1f52415c8a11055202645088428edf20243b747c990121f223cec8090f391fde45587f68ec722ac3b147c391561f0a038c86300e1214e4318852908f218c4234865911621aa430c8b11121216e45888ae90b322c443447fd91621ff22afc8b90abd1f8645c87e090af218445f480790c2201a2e9c8990ba51d9644c8764903f226440f47f191521fc23b0c8a90ec120be454885a8d17225c345482d912a1a2a415c8930d15174e43285d28abf215c2af482990b2157a230c82d08c1209e41584608fef20a423047f5905e11823f8c82708c10c463fb83108ef71fd418847698fe20c42038c77b00e1004e3b480128ec71d8c009476f8ede004a3b5c76b00251d963b280128ec31d840095057893a415a4cac051081d26461fa89948b6b02dc2da43c38786264281ac6d920f140ae05c907a830b02e40c24181817206020c3c0b9030d062605c818888530fdc214442187ee108219bc33720550dae16a836a86d30b541b441838172060a26dc3f909b5034605b80d081a702dc06940cb816e032a206c3f5081903f616c80fc85fb))) (q (q (ReplayFast.packedGroup 6 0x46f213fcf1d23063f9c72d806123b63fdc24f86050f2a15641f687f71e3a396c03091db1fee18143ca87af038a15640bc816b039e08341048053035e221406982af04fe2d528edc209041a23de2b081af11ed469e11390a0932b11444ca5183841a08240298da3889a469a43dc44d133d0826106849110f63fbc10480771b52368a88dc643050521ee8fc887a9287061c8c1818290f73c747ca894310f63fda4a1c1bb1ebe1274036911b084d21ee7af8f9501da3c7403685610b86368c215820d0412012c7af91db1fce011c1f680df23d221a413c8ff91f7e02cc2f2814b0c8607ec3b0887b0f3e196c087870f1285368e6d184910419368e8fc8da2a3f701dc1fb844310d5475e03b91d6a3f30834104804b035247de06f80cc9b473c741048da31fde01dc1fb820d1f2a06ec221886b039e2d6c56980c91795467e248919e9b47082410680df1b4547d620184dd2389368e10684911b4547ce19886e29b47368c106820923e3012c8cfc1a90199369e364825e9b473c747af8f9523b63f9c6d18da7029b06ec24e806d01da011c88b80d90f2a1e5c3cc87810f5e204440f8a09233e109c0bb841d0836156c2ae85d108061384430868b109a1dcc287814d021a07ec17251ed83f61d8a89ac58d0b121b1437f86a4a0d3110413d4da9885609ea6d2c5610a2e170c214866d0b59185e1fb91348a371374201442781da46e2104ce5b041a082400c8015003a01547df8f1d00c23d7c0a891db1fce011c10680b7092247b47f78427093e3fdc2b090691ff217940fd91150efe0224215886a884f3c748f68fef041a12440308f5f02a2476c7f380471b4a36a48f88f950352159c8158187036e0f3c81687970f32251c504808903de10ac2dc886b0b1216340ea84ef09f61c0c28d86a50c2e109a8f8cf5f01da06ec8f1902d08561e543d7886b123a3fda8f6c0611ebe476c7f38047041a127421791e322f63e543be81a9209640ac8f5c1b72059082610684910411449e1ec82c4841347ac7f78e5b1e3a01847af91db1fce011c1f6820d23da10ac254827b0c32008403c91271fee127c30282090f2a3e542fb81a90ace07548f7c3cf030d08268ed8fe7085601847af8151008e0fb407681bb205a1e543cb87990f021ebc3b189471412043c086891d03ee021c0f784dd05b63fdc12982090b72129c89385171f7e151c30f8232a3db396c78e80611ebe476c7f38047041a478c8bd8f950efe06a440880d3052a0a347fc906b1f7d47ae72d8f1d00c23d7c8ed8fe7008e0fb4106849d085e478c8bd8f950efe1df4825902d036e12442fbce5b1e3a018410681a901a640ac074828d0bee1d8a8f4c0df23cf0a5406751e580c2287a8f1c03900c245ec3bf877d0f5e412c50f51e1837640b28efc4f9086e10328eec1030431445e1f7806d03761d8c88b51db841a476602b848d09f2113420651d7888a09ea8eac5c30b0d474e0b3815f0651474682d899c94571c648b28a2aa39f123c8b751cd86860bf28e5d07d080547261ff8a28a38f00b4074823305b604328e2c5c30b11470e0d291c181ea061a8dfc47f030e1c241b244f1881a103c2f884f0a37b03a4006812b05b608628ddc221006546e60df855902ed436e86d8760a36f06648a3917aa36b156c2ae91b389ce20b6423882c841b083478e51b1847a422444551af899e143c27388a5109946b636086ed214146ae13c80b0a353062438385b6a34f14042064a5594aa07ba8d2c0230465468e3e787cb04bd46860b2815d06514166321828720b203028cbc0b90ace45be1fb916ea30f06dc06c50c18c0a41e60f78ec394121e62450c1bb20f2461a106cec3218208347f79197114142460269090a33f054c0f6832b021928ce0b181a51465467602789a0a32f465c02f827aa32f010c8cb80bea33701ec19451978f0e412c3028ff72327129c28b91088c0b127c3024a1f8376287c06c518b81da043a450d0c11fce08347f7848909f2103400a827a8c0b071406c420d9d86127403688a10c0a3f9c021918d1f2a159c8c59197085e396c8c9820d133a3d7c8ccc0f522ef01348a4c4fd2331083624e806d22ee010c8c68f950ace123c1f787870f16412c3d1914901b245147af81b7038a3efc0cc902b1fee03a42e1858909ba08342035193a2ee010c2478da51b52176c2fc85ef229e101c8c984dd0f2a163c82d8719133a1a947af80f7009a46660b18124a32f12740369177008646347ca8567091e100c26e858f0b121c648c9879520b626747af907b01ea061c8cac3cf06c9464e06c81c50b863fda8bbc80f1032412c3c89176a317010c8c68f9500da12746d28da9031602f43c3878b2096204c06c81c51fee462c8c8c0b9091e191c2559063231f0fec8a9518b8b86159c24785db0bf217bc20384dd0b0e1c6435280fb2067144c26d4605a1821814450d0c11d8640cc8c58fe70086439476190c12066462c7f38043231a3e542b3806d093a415c8a480d91ebe06dc0e281c1033226740c28ff70f1e1e1c3c588811036204c8c7842f1cb622842e184631331463e761804300da127455e841d080a039c30785db04f218d28c6c06d093a06ec0c79137a26e03628c5c06d093a267c2448f5f133a1e1c82580d9036e06ec7ca902b0032450627c840ca0673b0c7fc806d093a43040c5918b1fce010c05e878f0f0e) (ReplayFast.packedGroup 6 0x26042015249808602f28f2c151031a03b4087879f209641248f251e9802a00842b381a9030e40ac069858d079e0e5c421466b892647a2332c66508d219aa923c08512a1491637e85a58b4a40d2380c56d0309091e01989a5048e0ca237fc6ff0e0211fa921c42d096949061fa848908fd48f61f684330ecd48d635686e4a4671bdc4934f4b878a3d2a917c39b07d1486e377872aa4231ac419a837d0999483603b84230a5602b28dac49b096e47dc06d51b18c8e19a28b1c6fd0e6942f607180d09fdf12142604da78f16416c409906b2362101265fc561095611fa434c041017d053622e8656826f10ac1069211026e3964434814d006a011c0248e2d1c9206bc426c28d01a50536426814c9977369c459484d902620dc24b884c829b10142ed814d1c9241ac91e8e5e829b32fc65d8055051a034c0c581a9035e386c71d814d1c5921a672c8e07041a010c24b842b10d13e4e26d91629aa3416c2e0920c90d302fc82d8835109b12d42e08e60826f48cc7f7842b026e00f44268fbd10d23fcc91e85db080a204c41b9235096921a61f686430bca48bc85e484d80aa0a347c980d3035e3d72340c55324350c1e02a8868826f10ac09b8067007a203c40c881310361e1441b841d083648a4044808b096a02d40a78157047a16f42e083070cfa221c439884f0a1b1844343850e860f08f41f68643104e13542878851109a21d44d5886f1116184412c868103fa1434833413780ce00f420284030bb61ad409b8307106620dc40d8947083a106c914923f01150c1e25a85c1247a400209bc03d080a100c033906b0bba490c09b8835106620dc40d8947083a106c044808b0da608f492041378aa6190c26e86b500ce12d42dc85bd0b1246c40c581af03521e043ec8d5102a245ec3be881b083a106c6aa886310e221dc43788530e5a0c1c09b82e5021935560ff8243050535466aa8d51236a3d0a921c03d080a0fb4321906b0fee46c2920c3390266100c26784050d6a0fb4321906b0fee09643e587cd2106229439684e70aae040443082cf0ec548f614a9128a47707ec912c20103fe48928d8c0670efe2074044808b083a0ce48d852339fde48ca91cc6470cc5463e323918f08fd48ce21592331d82019c01e923b2452022c91e8811080a100c35a92391066206c20e841b247f133c273883f0c4a222a91ec835247148ee4a38837247312d42e08ec8a46700f42159233246a25e291bc5410b1148d62e08ff48fd326ac3f451efa3de41ea919c03d08561e24918522584b248942f4523180ce450401e83ed0efe207441a8089083612d40a785bd03ce02f446f878b235e204c35a8404a45f19ec7fa522d88f2199a915c5670b11489642c87cca44711e42c45211a42210ac1069223089a3f940338497244a48a47ad88f71fd23c642de860523ee12d2914c03922f5489624b8947106e4892913c1a120f5488e106842b089a3f9475f84972446489625a85c11fd9488e01b8ff6a443476c25a521f86a248762b38186a4371c3c2c6511da23a1df285fc7d920b6190c3fb80bf0aa6001485f8186a4331f6482d86430fee030405f816f000a0a1a90bc6d70c65458e33586670dfe458a90ac60320e5484e2fd9072a423113472b513d83f644f2907c7650f15483641a84b4a417447441951f78f3a20f27c9c28d01a63c6c0c591e303523e4a8fac0ed222d47ae0dd80d88f931f2444151db8f0a20f28dbc067228300dc8db4fef89363fba10bc1fb042d448e40f88369fef258c05f4fef892e3c6a7f3c07704f53efe005911a8faf01243eb906a9cb7412c8fc45f7804202c213fc56d03a908362fb8e5b041a09fc7cac18b1e3b012c24891f696ab037c89145f7841a12442fb48a18c8e19da2fbd1411fce00f41f6827f0316083478e80610bee014c45080d3052a0a347fc8fbf0bca07ec7f78f9523b640b43ca87c310221d8c5aa91fc9fdf083413f818b0bee014c06982951ff2190c8a08fe71e3a01841f688f71fee3d7e24f85590c0a1e74418490b807a1274217902d121610122fbcf1d00c245047f3803d04fe3d7c0c681511f2a17dc7f791eb1022482c00a8da904fe06347ca856702a201848a08fe7007a062c044877d209618148fa8ff6a41709fc0c5820d01a60a541468ff91f7e07ec2f29114a3d70fdc2b3806122823f9c01e820d016e1dfc3ca80890c0a10ac7fb85c30a2e129c2d684210cda11fa2fbc27f031a3e540a88f1d00c245047f3803d07da01fc0c5849d085e02243bf877d209640b40db902b003217da8d3c6cb234d4506106805724163fbc8f5842b2281482e106805723bd47ae106805704fe368c7af818d1f2a083413f818b1e3a12741f780570b6a0a347df803b00c201fc8bd877f0efa17dc82591eaa41303cc1945207880a205c40c87c70f0a085c005808a841308340d78208a14f058c85352058a0204a2901c3bb0fc5480601081288b6f175435245278b6e149c2d951ff8ff2229a13fc20d092209fa8fec0490bca101a8fcc06d093a036251bc03d0806022426e8a36a3b703d410681a1093a127c7f78ff707ee15b4831907b030e193c0e5836484ff09fc1068209237b037c442518388b202ca13fd1831fce0fb478e820d0412014c72d803d00c2476c7fb86050f2a1f0c408827f1f2a0684069828d052a3efc7fc81fb0bca1d8c2038b5589ba)) (q (ReplayFast.packedGroup 6 0xcde86b833721e6405219bd00105c22cfc5a083ff167a2cbc064845308b2039a075c5850aea15fc0c5871f014202446fd8dfd0e46400436386c50d861aec38786a70c1608bc80a80c91dce010c061878f0f16201c3d18bfb1f062bd41c4833707b60abc5fb8b2b1686043459c823b0dc603ac8ff4bf783d605445fb8c690ef231425fdc059025200b41194af5831608bc0648ee70086030c82d88350f1a28243c589470f1e201c3b6900101fe06d405c8af5070a0d449498233005a0aec1578189036e07b4084926d19062fec8f98c52a527006402781891cfe06dc0a881ec95eb0b7c0218dfb1bfa0dbc1ed8af50466013c73f8551085645ec005806100c601943f1828095eb07dc018828708ba18f423f84a5095612a48139029204216f492140a18e461c7c80086c70d8a1aec0508ee7092222147c192a1110a3e0c57a8aaf020e4ae42bf90d78aa211640a88e7e81430244391871f20021b1c36286c30e1e4adc0508f83007e4ae4061857f0f1e201c9498e7f2546435c1c452a3a546435e1708fe3009e469486b52a3955e07ac57b52938d8a1c7c363872320024adc0508f83007e030c3c3881b257215fc35d855124031104900806720410286362871f0d8e1c8c80092b701221b0c35d812720e615fc80a8043017a1e1c824881b014202a673f80a9240315442a584410856114c2859021204e125c20d50a786aa05d2055c1bb205a116c0bb40a1809a480405540918e461c7c36386c50d861aec0489293214e1244050804b257e0332050d29304a6400473f80a1202a22147c18039092240049548151254e1dfc82d878125454ac69588b3d16820ffc59f50a78d761c8c36186c50e3e1b1c04890011dce429c73f92c1202a00dc80092b704a602f43c58947254e4ac421589cd00c23d02960c25301414aee0288412a14f1b1438f86c70e46024435d86c325264aec7c1804d0252008485352bb8d8a024435d92bb257f15fc87d52bd893a494a95dc6c50e3e1b1c391900101224adc35d86c325264ae65558abb02122afa949d29304f239fa95bc18b033e049c7c152b5963a2e1c94dc10917354a4e1299001014240541f6803d25261dfc3be905b0f021ebc94d8f8302a22c34773819b256a15fc06480c503523ee40768427021a40a41708fe30a9608d428b81f72042019c3b052b58922400458c82e11fc6015415c80d2a567126c25a529384a64a9c94992b1a56205447c152b1824e15fc2a85293807a10ac949808aa537049c0c581af017a3b9a949c06708824082054c06720420024093818b0afe06947dc91b92052145c2a540a189124a4c8398413253a102c7f18f83006a015c3c7878b08560b8477387c7128e273400582128123094c391871f20021b1c36286c30296028473f80a925364054244929d08161e2c2158090a537400494d92afa552067477352ad838e40b2954c19b03223e0c54d8fb8a537052c73f92a7128e20dc3be904b0efe416c01e80bd1dce4a6c21592a92557038c81352a9892239fc7a080610936036430284b5037640a42dc8fb90ac206a42c4529b9cfe00f40a592a70efe416c05e8ee72536038c8138947106e1df482582bd1e82018424d80d9096a078c5cc81bb03523ee294dc491086610bc813929b20414a9e129808f085610cc217902720424a96241929b8b92128426040a98e3e028473f814b04a61c8c80086c70d8a1b0c35d8691015210ac047877f20b61e0494e9015007a4a9c7c192a509224a6a953c71f014239fc36186c50e464004129814b0d221aec054842b011e1dfc82d929d202a00f444280bf1dcd4a960a5900103364a8e80080bd1dce4a7c950c2e1060e3f8a94fcabb021a06a40768fb8a53b122483984131f0600d402b929b9dce2c360cf80c2815302a480a8b0b8912102a054c0a92532409a054ce7f069a052c1298433011e1dfc4a3905b106e02a42a3814102d22214773819d249102a62dc85c3096a126481440a18e461c7c80086c70d8a1b0c35d86910152028c94c9027014202a420890150146058c7c1819b161a47ec81485bd161615fc55e8abf07fe2b0a586d021085a2bcc17082751fc52c2e5808b0b07fe2c3294cc4830b92151c26184a30942225294bc1b1024d4a5624881b301a54a4e02e8412a523018488e808aa51f0b4c16c8a9ea51b03b401f927b02f54a2e01e90ef251149e608f9278a51310cc01e8088a50f126c06d528580c2019c695512585a60b648925283906612da45fd0492096127c45f52818f6620e293fc06100da382a8b3c04322cd49f630a8674a4f71ecc3c680c2a4f31b3417f521b80c2035a45dc6ef24361c5442d88baa4ef126c06e5275893612da939c981096d49c60238402a48f12dc023924aa3e708ec92346ad8d5a47ca937c347115949b6021890d080549ae24b84b6a4d311e423792678db61b64338526580c2022a931c0790849498602c81228ecf0fb43b35047a08e2472904c059024e04941699208a4bf433405846e780c21b9a92ec387070a0cac174525b836e16ba92cc78b20b6204c41a8403096a13742dc858a8b2301b420e458b8b16119c2c851e3831a478a928d05b2096494405e40ad828a04fc056466b809619aa92bc1b30522034292ad04902e9494e036841a92c7258c25c479b8f1e1e6c05f925180020362927c643050d4936033841aa497) (q (ReplayFast.packedGroup 6 0x2df2198c33105d221bc58e42dd964a0b745a2842b07fe1d6c5918a1a964b2ef43ab8bba85bb0b743538b450eb62d9c2978b2496cf2e6415d8b72968b2df415d83e117452c963ad87570dca22744528baf16422e6c591c2bb16e92c8626784e691eb1b1c36286c30d761a9c5db8bb317522e3419883ff174a14bc5d684cf11e92c7644e923496373fac8088fa317120f842df81bf173a2d7c58cc3c910b1076639186c50e3e1b1c04880a90d5a07642488483162f058c073496784b21fa41744779941220e425a46ad824e15ec0ec85888af73d8c1f085610ace3dfc7a685bf032206fc5ce8b5f0792074418b83e883b33d8c1f0848309223dec75085c1033a2e7415d8b7881530244363871f0d8a1b0c39186bb0d4e16e42bf857b0152049c0ec92bb0d5a3d8c7b683e101be03947508f7b1dee0674924849b0ef2416c15e89668ef3116450d46ad8ef22c5a2b9d2b50ae6041c356477980fe16e406f80e50ef223ac07280df256a09e402383e115ef08347638f21017a126c82d8967906a2c6c25a4779808e16e41ec82bb056a0af41178779041a3b1c7908af7033202f424d842b12cd1de60cd80470b721de41708ebb1e2a2c343c68a0903e2170c0e28fde8ef32e4c5b3877917052c5e0938feb01d60f8495a82bb057a08bc7e682e116dd076636286c70152024438f86c30e461aec0ec4b1392ce02f2356c10518b915ce3568b1c897f0fdc87441d98afe15cc2bd870f03b2102c20984bf00ae039a475c19903363b1a296c2e11631076609381d911d616e45a28b1916422c8c59282cb16263fac72f83ff0b92170c1068ffd093212d441b8947011e08442964b1396320cc41f082e1163a0ad415e8b17162608ec91a891b04b12d162dc81511cbe39a41f085c90b8639dc73d8499171e20d45a2880305764a6c1c44b8f896a10ac57b8a1a968b20d441e905b0f5e1efc924842703e2384472281b701a6006481548eb8b723d8c7b68e3707c217242e18f7b1efe10cc24c84b5106a20f440187bf03e206dc0df8f4d030a0d441c241d9824e16e407588eb1ec638dc0ce8ea103b2038c7bd8b451ded07662dc81d90b92170c7bd8f7f0866126425a8833209640b477b4b4588662d12475c5b90336397c0a888eb085612fc1068f21168b018424d922125112cee0ed8f2100c2126c8168793251123ae0cd8e5f02a20664763804715ee1ab40ed80e3041a3c8431d84330936094c94846ad9676042c5a240eb9fd6066c7b640a98af615fc04886c70e3e1b1436187230d761a9c35680eb1fd60f842a08af70152066c5c48f6c815323ac5c38ba3173e0b8416f9235015217b2475cb8717462e6c198923511d613b25c4c19d03223b4454d8fa281d715040754af5831e4922075c6bb0e461b0c38f86c7012215fc36280eb029616e42e485c30a562bd41f0820d1cbe3ff431d84330932094c25a91db011d2bd60a58af51ff239dc8118b8917161edc82586051e712e2e0f981f5037e066c0ce8fb11ef62a6c76f4b8980c23ce257ac14b15ea397c7fe8433093212d441b8947251201847904b438b3a2d0609c91ae967f12a48844af58d4e2bd4219842d223239c257acaf515ef0af431d4af5943631dc63e8c5b18ea066c267833111eb23d491a4ac38422303a50dcb9917360ffc5cf485986920fa2356c541081503ae05280a30c7502a642c889c814308441c440918e3e1b0c35d80910142286c73f80a90e3e286c075857f01221c8c80086c70d8a1b0c35d92af158a2b0c55d8ab506621ab410888a31356098251dca3b030d2bc602580cc943703ac05087230e3e1b143618af10b92286c8134af1806a00f419b9014943716e40a590011e82018424d8a1b0efe251c82d8837253a4054305c433096903ae050814b01221c8c38f90010d8e1b1436186bb01d639fc3058af51dce124444292a9060e3e0c1738fe300720b8455d8af1253e2bdc0d481e30f3e3ee48248b3981da429a57ac71f01d639fc59c90270d861b14050814b15ea3d0259ec01523492ce638f86bb0e461b0c36286c701220284075860b0d22114c94c4b2b8946130a305c14b0c164004773819d1cfe00dc061878b128e3d040308089163710ac31d4af580c200dc05f878b128e286e9448089202a10ac585460b892239fc0a590012552182c7c180e3204e3d0450d85890ac2159c81481cf1f7206fc2de8b5e85cf0d2417383e8943706a40628fb9066e478c21990148c174aa42488053035e2a6c2c4812b1f7215840749029237206fc82487b703de16f495540eb88b203aa19bc489082503ae35d86c3012218ea054c0a50c750286391871f20021b1c36286c30152049c7c1819b01422e2c58c8b8f02a239fc4c88459202a0ffc5c440a18e461c7c80086c50d8e02a40938f830336028404886c30d761a3c35382e105be3f8c11780eb1cfe05445898b250dc6228c4d5825904760abc58b40eba002049c7c182e11fc6013c119802d01d6159c0c39195030503ae8008fb906d20d545cb8109163502a638f80a101221c8c80086c70d8a1b0c35d870f031615fc2c280eb1fc60cdc7c19073035e069480a8ee71f720124061878f0f0e201c824881b0c16286c1b780a9009a04a47a080e9037605d2305d073202a0124061860b1cfe01340948f410042463405884452041182e3c3881b24024ac21edc89b0dc5) (ReplayFast.packedGroup 6 0x397c072820c86cf011c1b3857b097a39dc06f80a51dbe3ce42a38b0d0a161e1c825881b0c0a1e0c59144bd8296066c1f080470906038c0728e111c4a2c343c3878d2096282430281ed1cf612f40db8561112915ee0a5819b07c2011c2bd80e301ca38447128b0d00da1e347388a090aea07b40e28e7a8af7052c1f080471cee037c0528edf1e72151c586806d0f1a2c8c50485bf17150d9e1b3857b1cee154479c844300da40622bdc0e51c4a1544036850f887639c21b3c04706ce038c0728e111c4a2c342a585510f0e142c21d881b0f0639c21b3c0471cee037c2a585511dbe3ce42858443161a40643c3849d21fd04ee2878a1b0282031405480910e3e1b1439186bb07c2066c0a887bb03ea07b42df81b702760d9c03080671e723cf42ba8f3286cf1254023917b22821dfc2bd905b093a0d9c58b9023164615842d74b1781c615d4771413b8d761b1438f80a9018a050450d850f0336054404883e10f7607d403f80ff0d8e1b0c3918b170a960b9c09d47bb808e1ee43dd905b128e2c3491480610af504ee2a3819b07c201fc2df813b0eae318c5d182e108a63f6c138822f0192039a09dc547033631846408ba105be0b846488453190e3f6c138822f01920e8c76f813b22812c5e1f0807f01fe2c5c2a882e718f231f43ab8c7a962f05440cd83e1008e2c5c2bd8b0d22821e340338a0903ea16fc591843b1e652c8e8118517203115ee2bd8f38962f142c023806122f61dfc3be905b2096206c302841b06ce10ec28b90228f07127420d450f943603140a080a901221aec387804707c2066c0a885c103ea28243dc8839102a1e0c3c08803096a10142019229011e126426f800900c60194050810d05be09643e587d52106229c2879235193632642978b4e94e3185c7994a1b82820314048871f0e46286c7fc804702a217041048f209437038c7638f2112cf01848a048f5808e037c07280a31ff217044758af682831aec36186c50152031421580ff0d2615442a3814120e218ec18a80a302d1239e2e085bf20451a9e2b084a70b5915ee0718e9086cf011c80c8ff301c62c3476c4337891243ca16ec05708250826030849b03b3488404440c58152024438f86c50d861aec0ec82dd0412031475085c101c60d9a062c0c5035e16fc2e08ee306ce15d43538ed91c2210bc01e806708a615442a3814b0a1602243be881b0836127474840c5818a3a848398ed084131aec36186c50e3e024405481d90b0a0b7434882090b7e170419b84bd0af63db4223840a8af7161483990110aea15ec0a58a708af71a9c73480370316451c2bd46a788aa058c2a8457ba00e39a401b806714ce02222bac43b0af50cde80690731ef5082605d871f01220b7419b82090b822c5c7bd4209866e076435d87230d8a1c7c04880a90b0a0b7410486910296062c924878d141216142ba83e10b7e07b40db84bd0d4e22562d7852f09811a9e7bf8f3d034a06ec7da44bd897a128425188950a8d1a3e033842f01110cde0ec86bb0e461b0c362871f0d8e024405482dd0e1e062c2c2820914e249243c589470f1e201c02185510d1e152c21583e10b7e17048118f7b0a2e0cdc22c90191fb639dc03380a101150cde50d82b917f508260c585bf0b823ff410484a311cd0b760ec85850152024438f86c50d861c8c35d82dd066e3d8c83981af1fd63b1c0c5924920b620d42a8842b08a611041048ff3092e12d219bc6bb0e461b0c362871f0d8e024405481d90b0a0b741f086a7066e259c15d82b9055e317c6468c8917fa315419788f492cf1aec39186c30d8a1c7c3638091015207642c282dd07c21a9c4b38336963b09c41174b1b805a006c0944a1b80b2427411a4967985230446208c3d056a0af41978c0917d623d611d821110df0964356c91b0dc91a3e2159166866f0cdc1f08b46866f0aec59a43318476259a16ec18b02960b7419881a9034a3a841f081f50f72416c9248f6d082600d4061433182960b740c5833706621a3c0d78f4d1efe0f840fa87b7117e3bda347c3370662052c16e83e103161a3c924878d141207d2347c18b1dc63abc0fa87b7117e3a4219bc14b018a06d48398ed103160b741f081f521861ee2062c0c5035e0cdc7b6433182960b740c583e103ea1ee43db87bb1412416c825894710724924198836701c603947578e111d2200f40dd8061205a022424e842b1db215ee28b854686630cc42158433085a15ec76c8e1107ee01dc435457b835e037c71b43679ef606bc76f4331896a126c77b81af1d210b760c58f6320e606bc0d28feb1d8e3e64924878d141207bc0dd8f2083b302a404886c70e3e1b1436187230d5a052c0ec85890ac2159c2bd907316360b747fe8f990b7e06fc47a818f1d8e014c06982bb0662073c5ef433181be038c72f8b3b04190b7636386c50d860b74198836707c2317c15d8c1086cf1a3c353837b06ea21bc63f8c8918da0ffc1b387ef18f22f7c647852f16863212437c2bb1e963072198c6c70d761a3c198886f143607a46314a1b85763052437c37b06ea21bc15d8f4b184121be638836703ba2f82198c6c70d1e1d6c3a0875706620dd44378c930fde31ba437c8591e960f2c6394331866221641e58c6a866331948b183d703ba2f6a16ec6c70d7623d416e8b930eae2e4216ec6c50d861aec16e83e10d761a9c1988ba30576))))) (q (q (q (ReplayFast.packedGroup 6 0x28de40c8785101e412c37a8ffb090e15c47f68f2300c248a4302842f1ffe3fd42e391e90c2d1bd62b88fed0866124437a85b90b7a3ffc2b088f71eca28dc7cd81a90b1213744b388190f0a41c49144a378ae23fb4219849114a21bd624885711fda43cc30588351022259c26e8a371eca36cc7cd86f511ee3ffa6d9c491035e03d42b39185244d1bd62b88fed21e6182c51b88351022259c219803d080a1ad4419882f07da36cc6db8559037e1fdc2cf85a10b9e133c37a91b2946f15c47f68433007a05441048f22884f063421349af80be28da469d0f3096915c646980570ae208344d784311aaa3fd24d7d0fb21a23e6c2b8820d11a63c8c03089af0efa251c82588370c0a12d47ff85b9035215b450949af91a63c8c03090fb21a23e6c4d7848d00ae0224914803b1eca3f140d0884c935f234c0a581511eca06844d750fb8ae20834879c49b1e45434686888332096478479150e982a2435e0c6918aa1a315c410688d3091a12d4528cf230b7a478c7ff88f71ec91fce07190508ae3234c02b844902761fcc2ff848d016e36e46da84a509820fd427a857114a1234e4698ff521832034533c0151aa9234e764803700ce234c1068431092e02fc3c3878b20b6206c4a38835249a022425a850b029611342dc90d091a7019c4698ec91e46299c7ff86050f2a111c82d899d133e3d92469c44d1e9640047648037218208348588fc5017e1e1c825878f0eda0a7432181fb11a60a1c1a88f230936018406c87f10ec206dc0b8855301d206247cd50c384e245ca860c481088e4142291c523084142ae223840ca153176c20550a7887204da84ec4ab16493d2e2fd8894961717ec5854609891618226aac48923bd299e764807f01ce128c24185c514ce128c7a5877f1022416c2b085c50906018401b80bd2282062c7b2858909ba141c6aa507180be019c8348ff4818b1244062506b83523e6a827c5bd0969410621792529ff3015c27c813a9e97120c2e28a670b8a120c2b0803700c20224914814b1eca13f42c481a51f3646347fa843b1bfb145c2a44dfb888e267a6aac8f51fd9354624f80d8993706a4013902a9933128c2634c93838a4302648c0e108ae121c8284679872e452a339c67908e219ca647c49301a5323607a8180991314642d747158de61c52643c59906cd3216366811f2399320e121886283a70cec0e94c8189fa0bf263fc53d02452226444867c98fb021412f46e38d521b8a63dc33f18f31b1c8504927868e249a63bc029002e31d6137823098e702e405b8e0306aa381a638cf23038e3ffa637c3cd0ced31b637986b30e2931ae13e876098d3126c373c6e720ed319605c83971699318e8379049050a0a0422f90aa98c31b8c38a8c5f90b6227262ac043017e23448fe47c58f8a0862629d20f017d1b4637b86d098a30d04365822505fd310621e827a987b0f241f44c1d8f0e412c3c7876d209d30561a282fc981312743fa4bfd874e163a5fbc8050f1921f643e865897d71c943344be191e223bc0194b8b81c22e2a5efc4fd0a91153e026854e97b701342fb914885d7013c175827304592eee0d9829697671c8c3524baf8352034a5d6c49f25590a5e02a829701a52ea61a182f88c3b18742124ba5800646e25d1d011094e440a5d0c5170d4d2e7e03b80ae973b03b43c087af100604345cdc1751733077c1c04b9788ee00ca034c069038203625c9c16301652e46360898e971f44740444a93802a2a4a046c08d0f4204325c6c49b00c212dc8ed808a9717012c8204b898eda0a1a06ec49123e1035e0dd81f10f721edc3d7904b01ba035c22d800902ed2e0e1a082f896cf0bc41164b4f84c6080c1164b47893212e25a2c49724612d0e233922c882301442084b3b859a0ef43fc4b35838640b2595c5db229e062c8b34a3b817215bc1b08a3a964b12744354b238c8e123c65f870508fd0a662fe8493053244a23fac06d2096206c8af80da85e708c4117820505e61a92230c64306aa11843fa87b30eda05ec006924e962f012483588170eda22042f281fb0c86419c927865b05b60d4438783b2961b171c595468388aa012c07084a1241a1a0a57bc19d0185286e43e865692cf00f4219840291eb010c2014895889a13e4585486b9036412c036925301b2142c92d47bd9aaa218a3ddc48321511e0e033841c8ef3137493646918bfa1992341c487087e0384261457b87ee10dc43544ed87ee21aa136c3e704da0b1a272d203050d12f6276868309c90d9e09c872c828301e48cd413b891a1032075c3d7031103160d4922a8147028c1a68168815312842518520814f0314048871f0d8a1b0c3918141014e02a409d8337007203fc7f580eb1e5605442e083e100c207d43de917a827702a419b900d01c63b444b38f2a815302a409d8e691cee111c585413b81ca264480640a98152037c4c88f2b093603fc76880eb007e354405e40a99cbe39a4244841305ba2c2c21b80351c2239c40cf80bd092e3542053c141018a02a404886c70e3e1b1436187230d761a4409d8367014e12f42bd849b1c4915ee71285c107c2066c25a8833107a206c3df81f503e2052c0e2854b1cf6142c28b92531ce112f605380df21f6052c25e84990936125c79e91fb1e6512f62e088eb07c21de40fa40a7895a011c72f80df11ea3b1c2a881990b82029c57b436786ce) (ReplayFast.packedGroup 6 0x10b425b4071a22e03541498d23033a03540388d31090a445c1478d1f0526348c16682cf0596010c06184cb0f1e176c3b68807050e0e1c31e913a80e3035488b828f1a3e0a4c6918651061a0c0c168830b06121a1434482cd059e0b2c02183ed017e3fd43c7878720b61db44038761106a0a1c140807108ba0a941ff84b5096e1f94446867d0ea21d741c151998bb6454a8cbc42d24d51f4e2e081e680e3010c05f878b10261e3c3e3926d12ce101c21680710fa621b412f82130bd1465692c80be97ef030c5fb8380a32317242c6518f81ea068c02c82f102552d1e2de8b468997010c265518b891e44a24b1c9630179461600e80310459457e36590a0a29f13bc2c7514b8dba051c194513d8db6485a486c90d080d44ae1f382c6a22f03548a7917b1a3d4356178822ea17b010489e50af893a47d2278c44d09e1287e0c68a1ea0a7127488b5041892247a2819c433251540060c9928c9b4b129c6d24fff88ae3ffa7fdc49d20811b8e3a586e28aeb171c2ba4af7806e2bda730c03923c9376619f922e8ba70a3c89543f387e6174a6d1c243215d363622b9000969f013c5a74591893a1642368c3bf0da135de24892569adf016c6d14cc5890e42f264fc3bf246515a62b4903291ef124447b4bbb89222eea63dc39d18f504ee02b813a85bb123416e4a79868649e252cc64d14b1035606a829314f2327a629c7250cc929e606a829318a611a423c872522f619942ed8a7900da3fd46c64a7980860fb416882cf0ec23fec407818b14f2101a629c0d517d70a4c21f498182f612da21fc48f17d50b2603b843f1cc105ee4c0840481ab05ec02183ed05a20b3c62980d5017e0b243c3876100c232bc65bc48f232d327e247914b193e17f48944c9f80860fb416882cf21aa32da164c04307da0b4416790d519890356629827922be0a3c06a82c908ae039482942c9a3ae374206acd6f02f6010c1f682d1059e02fc6c6878f0f0e416c7fa876d100e20bc3b088350bb60b242228c9f01a90b261f6804305a20b3c05f87870ec235bc6c68ff50bb6416c41a882f0f1e201c3b6817b0c6a1b6c8eb80d58936123c16482cd059e0b2c6bb8281050e035422f863d0cc646443878dd9070637942dd85a10e8e12e28afd15f22f7123c2fe9144a2bf314c8a78d8da3ae36328a7c48f22972cac7fac0431fe944761e388589adf05ec6b7848f0172159c629911ca29306948cc511da2de3672144c13f03a905ee0c783ed05a20b341678ffb24921e3c3c3876d209205d40bd80d508be0a2288cc5db0ccd44263928ec898a7010c1f682d1059e314a881c76d249d3fd605f878f0f8e3fd286ac0610ec21e1c4f250c3836e0622800c0e520c13ffe072905e9cc3013c7304ffb85a20b3c021920f24910f561ea867098eb013c63a44cb89963fd25b3c05916cd3fd616782cb00820862009c7a500253fb624683068b6b015c2da4fc580a606bc24880d29f37054408649fb834a27ea629c06d18a53d9603392889e47125c21887829e3b15848ea4ec98ace06ac2c74e6181ca41521b1c4a30f75079e0f38e6106c63fec6dcc45701ca36d62e484c897b7474c05848d382c62f6a1b1c0ad03ce39841b1911890d73fdc25c436383ce475c73040ad815a3b240f38e611b7236d41b180190036013c028804d1f8a3fb47b283ed112606644ce900111be459c82d848f09ba176c41a904f1ffe15848fd85c320663fd42c384970e321c7c25a86a522ca17643078f1d1e450d8e79181e71cc2442424d88d3200202b476481e71cc2224c7e283631eca06644ce91670f0e416c2ed883508b2413c25a90c31ffe16e47fa8561095621aa1b1c0ad1d92234c021849b03ce39848eb8ff5231a3e6c05f926d0ace069407a84dd24b2061c09586c706c53f9e7fb92749e3b010c0368591103a208482d879d017a077406c4b2b8bb644a2469cfe7106a234c0568ec91e3a3fb40218db91b6a16e459580ad1d92413c7ff91031fea43547cd918d1e4543562558561091e36e46da80b9231d3f9e0568ec91e3a43547f64f1d83ce42647304c718ca61fc2056c0ad03ce116473040ad9fce3c747cd911d015a3fec2438b0d18e2073c56940ad9e3a3e6c79181bb0159451e8279281084d02b60f38e61009644747f38ad3015a3c7424d91471fea01b406c8797103e107430781cf039a0aa43998672a28f47ec0e7511d83ce037c7304fe7a23a08340f38e611ff23fb42168fe71fe93c760d48f1ca23b079c6488e609e3b079c78e8e60a2333fd42169109a1323fb2881c1e71cc216f48fd8ffea1e710b43ef5071a20220d237ac119006515c602f861683cf079c2b88fed0dea3b2401e8ff683cf41c42b88fed1b6e083421986f51d9200f48278fff095643cc25a85b90ac23c8c87f8ff5168a2c9482d877d017a079c94450ff8a2e110459f504f8932413a87dc0610c09434622987baa0d717242634db788a61e4a513c3f9144d1e4e25287ba8deb1bd47fd87931eca29460718884946f129426047938dea3fec2e486f51ff615c47f68793085e3fd4250842b090e13023c9c6f51ff617243c98f2323c641aa3c9c6f51ff61e4c2438f2323c648ac7cd47938ae23fb401e84dd0f263e6c8f28f228f271bd47fd85711fda28dc791806114a212842518ff51ffe10bc30287932451294626e85711fda00f4201842b0f75)) (q (ReplayFast.packedGroup 6 0x1654797806722823bcc86a8bfa8b2b1d9c2ed92ef04e245ca0ffc04307da07fc449916d09361d9c05f8fe712fa1e1c3c886530b7220c42a985950b7216f472884ab21fe2c94726516d83fe010c05f905b106a22a625d8e2683ff010c0ff849b00c24bd44f2897d0f0e412c0f080d883ff010c05f905b259620d40ff835389763cd20ffc1ff04e24c2491e41ff808602fc82d88351126413c87f8f128387010c14f92ff06a6070c710916d1cd9070e14f930b00c2224c4f287870f16412c4a39057243637546e881c1038622a40ff8c1ca617010c9778f2f04e2019c8a08ef30ece49b405f85db09ba1e3c3c590d5100e251c5fdc20d17f60674962c2db1e762e7e38988af87c20e221a9d2ff053e010c1a98b9f1c3e4b1433d8e2686a74bfc14f8043115e224c91e80bf0bb61e3c3c592cb0eda251c7878d2d1a5209c4321911b050a002c0ff914101123bc40a790d511520d4c78d44bb8cf612ea97fc4410176039c985865107fa2b9415592fea61709c43b393098bb645ca983c13f02d122be021849b115e02fa982d305203610bc73c5305885a10cc73942bf84a60afa437c33b10dd4c0e2f2887e896716ec25952fb8c3241a42548b3f22e618e428a86010dda292c97d530185160b0297fcb3f0dba12a4834861922e618e437686e90c1a1a8432692fb87aa0502930cc1d13c948d6306863699b30084211451f8282147c2144b8f80c22e3a66bc6d90ce51ef61789260803700b400d812a8b3745cc6d38fd08b2b010c05f827120b620d43c387670bb649b41f6859b1cf2336466b849b1fce31c42a991731ce6165484e8e7c8b3709c405f87871036412c3c7876d0bb64bec32191731cda12748fc8591257a1fc43de81390b3621de91a8876a5fb11bc23384c4a4c349845b34da78086369a966c0431ee238cc24e92cca5f719ec7f35127832e449a97cd2c51e1d449e061878f100e4ba41aa829f224e0e128b9c44122e54bde33d84b29b4f12746d352f593ca421c8bc50d585164352979c5db22d14bc61458c3ea5df224c78848ab915602fa5cfc49b017e1e3c3c3876d20962e7a925d24b096d2e7e7df80da888b11145cf52758baa1b0c31d4c71893631c493a52ed8c021b1c11745d58c7618e42ea860ca597010c96552eb8bca196a974c355032e318c48344c788da1194263466f89f619ba468c0430b0e163426e818b11a14b9e2b381ab0b1947d617891f4a41f069490741138032044a87cc043080a23d42ed90f8876315dc1d849af804226ba972d1d71fa14b8e1a891c2a5c30d5463152df8362162a82ac45920a94b760b189a0a5b71d4c3a881f093ef13f4093434f8dda0d3a080c101011117362e686b50bd227dc436527b831e49ec8dc52d987f6081401952d785a604a296ac56703114b4e8568188a373063c8dc52d18d8618326d9c1631b654b3e0b184fd0aa1165602183ed0ece02fc936897d0bc6177432987870fe2206c26885570b2a218420d841910e201bc30852cd9b4e02fa965c4971b4d4b2619f8328a58f176c3b344bb8b8212ea82ac04f20a94b1602192c39fee49aa960c4dd23f94afe3768638a577140c17b812885df0bbc09345b18dba1b642d8529f80ce4a7a95cca4b07a94a7e01e929f01154ade2ac9100a53f493420e8f6502664a7a95acc8505fa1b1c2c54a45832205441708a4490ff101443f865aa54306fc95052b19f6246ce0db89fa86b306448dc830906b203c48d952af8336043a950c19103d949860169260a4e7214c1b34bfb8112022c0a5825317f513ce27992a09b6713f46d95089a4e61f7a445c88b047a055c8444bfd8c862ff2956c29f0ce54aae39688c10f794aa628986a48e131c241b4523f8116179c91f52a783224a8e1aa8308a54303dc2b4529f8e5a23044454da587ee369287cc4dd17f52e561aa81911729135626a90f8905b133c4168b209c6b43fc71a529d8e5e1c3294dc491035e163a6d2cda5197d04060808760a38306848e052998c02292a919d03110c6189443347d78fae48ba0b0c161246521762ac885d24014a4e1d282329343013c22c89a0a51b0b4c16b8232a3ff15648ff40f3809a056c0798124a51707c408381f284e709cc1318328a4f3292c33b525b88b2424292bc5090d49494e0d18186a46b214c396523385de4982918c5c10b7a3b925edc45917b548be321910a880313742005203809e09cc9014db385e24a5a1c0c2e107012ff63898658922b063448a47c98f92196a54dca9b034212442b38fc517fa36ca916c4fd1b6548ae09f80f920552ebe2488baea44f170c248856103661622910c0f90311485e0d4920f8ace163a906c61b20fd480e177822c8f5b0544213818d01da1eb2900c1bf0ab2167a897c559225e109a8ffc19108c11ff63fe8768a3eb03d40d19260a3e706a48f8c567030947a630086a49437286c5a351e5a3be162439190aca3bf16342c584fb215947560ce81f0a387159c8e151bb87c207c28cdc22b2375181e00c8606a2b7119c23c8668a22f065c0cf8e2891a3030c46884029feb125c24c8e6e9a470a4c6294d1f808622367fb84b68fcb16a42d5854a8d13123c8ad4685891e198c23c858682f705ec82744cb9c6639042138e7487071264186c5590fe10c2e004810c861315640df817886070b4c16a83b285970b6416a81868503050c09f926081ab) (ReplayFast.packedGroup 6 0x2b8414e878f0eda06c455d83a707324964162845d053e442a570cab705860b1c57083c71bb129c64a7823700be29c21cbcb43031601bc78a804301763ce405f8b93053a07ec0c78f0723861e3c3b68351072e0a1c22e9258972701bc78a8b93033a3c825c9c1fb00de010c05f878b1026101405d8b9304a60844073818f058e2b84783838b23852e4e0218e25017e1e2c4a3878f0f8e49b426e808f0426052c16d92969687062c3e64893893e2e3a37dd2670df51f3622984fd0ecf172487087ba8abf2d0c7c9426d8bb605ea0e1ce7f0b824aca056c1c523f101be0e1827900de039422b84c90166150c963863a80df157c0e18893009e09e41368043015a352410680c30f1e1e1c3c5878d0eda201c824881b1026282420284030bb64a3452c91d7227a01bc22c86350c76183c37686e90b220bf48568f71203608cc977871307c22e7c0168fa7070a04241a88357a18607b2037c1c323ae224c0278279008609b42af80ad1a920834061878b102610142ed85dd0bc6100c3c78807040e01fc1f68ef31a6a34c479784df08b218ec79d86ed0dd21c4c1f08b9f05fa0e140818233045e0d5c0fb9061057621843b28bf90f9a01bc12d40ad8abe070c449804f04f209b402183ed015a475c0ce80bf0ece49b43c7878720b6176c3b6904b2092206c41a928d227a413c25d8b93256631c42dc888d0aa6116431a863b0c361bb4374901f05fa4bbc1198fad00462f6c0e588909727224c02180bf20b620d425d904f038609e43b385db227a013c94687871036475c52c855f04da116431a863b0c1e186c37686e91e7e3cd417e90ad0956170c24b82330832008c2858bdb0e6616b2519c60f255922362c892bd23f2415c12188631182321a056c26d0159157e0e18279185628cc021826d0abe08340ce80c30f16204c20184dd080a178c2ed87871036412c3c78807112603fc0e1804f04f222345c9849d00da4af40348605235d2e4e0ce8f0306aa41640fb92c5046528ce021826d0abe08340ce80c30f16204c20184dd0f0e41243c7876d0386475c4498f2f25de3e9c446c04f146520fe1e586768e6311645c946fb8652194e4938677058a1ccc39890348abf070c449826d008602fc82d8835209e1e1c3c788070ece178c93680ff040e0fb4056819d111a125c96186530caa1fc426884e7107e21243b9925d0df60d542af488d808602fc82d8835097603fc10391d7111a126c79a488d8ece010c05f905b106a0674827878720921e3c403876d0bba178c93683ed111a194c32a87f109a2139c41f88490ee6497416686fb111e157c9778d2c815b010c05f905b106a12ec05652d7879e07526c6c07724b535260ce820c985703946c64c27808602fc82d883512fa4acc24b8f0e96e746b40944927854e4c2a2cac2d925ad0e4622a84c484db224c14581c304de013c103836d00fe010c13680bf0ece1e2c2ed87a3152608c4117860721aa3ffc0fb82db0b2a30ac0cc845913422f9c5b9814b07360ea41c8810d184e30b460b80ed06661bcc1da892704c130ae02180bf0f0e412c3c7876d051609bc88d924f053e0d448eb82c11ee20e6c8c691f91e9206dc0c04595838609bc14587670bb608bc02180bf20b620d43c3904b0bc649b48278fe70936195403485950332116461683a916e5165654991af08b2268431d8531185509b69638893038609bc145822f05b62a4c2ca826d008602fc3c5905b0f4620d498a81991a9211644d08b73029606ac08680ed1e0535260e1889304de0a2c027823103ee010c05f878f0eda416c41a820315264c4425d911b053e352498653159de612ec77c530d85820f945ed45958b2a224a583c1a320f5224e0e1889301ca19441fe845704f21324059930d160d4c4e1f290cca5571b6c36b8638960f1d9c5838b049127070c0218893017e1d9c936878f0f0e1db4825881b26263c4432192ab25c94c4e02180bf20b620d43c3881b20961e3c3b6926d0ece224c0e184bb1e2e3f9c32991d725563f5a988c2d305ae08b2987c1b723f1363622a8b9284db09bc02780e508ae36347ff82c704da1324059822d00ea01cc1f282d30652150c36d8638a61b150c93a4b0d88aa2c32985c2a9065116561388594a61305041eb85aca55712740368591257a01a430292aaa5ff114c2e48a36a5df06ec0ff4927924e1f2a966c4532597171c26449af8a2e13b42a4811b135d2c1e32a8b06a59304cc8d752a588a64a920e1cdb7038537f62e38dfca4f30b4c964523d887a13028b6c0bf20b620d43c3904b09364bd487cd02d1b4f07849594c83851606ac303902a97f707ec92742f585ea0bb41b3832890630a2c5b3459b8a82162a2cad2c721a90d9e39984f324f107fe1aa924f001a05d20e1c04303fe1654710876724da02fc3c3904b1036070c736806d20ae47e42c892bd0c0a0d9c42888751905070e0ff85950176039c0e188931c9e1d9c2ed8271106116560ff80430b2a018497a89e50ece052c3c7878b0bb6201c4a388130116094c2cd8bfb2282369c96690d521f2083416d819d173e406a5fdc1ff0176039c0e185950b36010c03089e50f16251c04582530ece176c418c61905860b14339863305160f2c1a583e88b37010c03089e50f16251c04582530ece176c449859a8b2b010c97782710ece49b405f85db09ba1e3c3c58807128e))) (q (q (ReplayFast.packedGroup 6 0x10c05f878b10262cac20247798aea070c1418e151dda067477c8043017e1e2c40984050bb6123c8c5828f1dd6191c331870f0ef20aac7784779808602fc3c58813080a251c3c78807092e4b0c11b897d0eba02822bac043017e1e2c40984050bb6348c0e144d38d6a02fc3c5894710861e1a0e1c1c31b720a0c0e184d304f201bc2ba8779033226748b387870f1a176c40d8a0908b2237c10686350c1e409c2c883e1203247ec81188e7038a07c246fc06f24da26743c3904b09ba010c46f90230c0a01b48eb90188ef301bc24d897d0f9a17042de877891bf15842e191fb203246345928fb1035643823bcd02923f640822bac06f00863dec7fb92b30b823e0a269c06f1dee134c6dc8f3889a701bc269899d20b620d425a85c11e81070e141806f07da26bc3bc8e370332267446f878720b613748258835038639dc95285751ce202b473d4779850626bc037804307da018453892f513ca49b43c3878b2096206c4a388130116101419c86b50ef213740a580611ace0f3c3028f751efe11046fe4a7180c20a0c0379141072e3dea4d7c06f1dee38948a0805f00ce2674799905b0c2e20d479e904f254a3ce2421d2f500c2499419c8779a47604020aac15524490cc6250923c85070cc4421828286630a0c2428330879f010c932833900c212747fd878323f2415c36a8133047a0f04188860524e50aae8b982ab13a90cc61e78283008602ec07392f30ef203fc02180bb06ca29c41068a89135e1e3c3c3878b0eda201c82590491036251c409840508060cc472083550376117445c81748663123c02192652472010c97a833900c21ad410680bb15121c3c5a6814f0c0a46bc95e8aa3152e07840f5921b01420cc41c44aa38afe170c55e8441202d2a5e57d8ae916022a5c147844107c202847e84a71808602fc24d87cd0f0e1e2c82d897d24da412c4a38813106a16e426e84050d0a1ad438787d31546094c932904f0b8201a473e8e73235e29c2551c49b12fa010c1cb85c1224e391a4d7c04313ca030c0cb8e408ef3123c14981b10e4a456c3bc858e879f0a0c42183ce88bb116c22e8aa2911b0134079812b05b20ca2421c043017e49b43c584dd102610142ed884304f2013422c816324b618ec0108023025246b41478c74908749b426e8043017e1e2c40984050bb609e41498665094f01340b1925b004204a41d48124879f0a0c24283ce8947114c25185c71fdd121624292fe879f0a0c02180bf0f0e1e2c82d9049102620d420285db1a46129c421888d033a26bc1b283cf209e2d1471143cf9e6e4a8c7814365891e470c4fd83cf06c926be797904f1e61223602180bf20b61e2c40984050bb6348c42180bb01ce123c93684dd0ac2170c34285890e1e1c640d28369111a26bc7108a7d9c4e125c2e0897c935f010c05f878b128e416c5a282371e06094c893488d9e5e3cd478085c114f9210e70d820d168a3c6a253c0bb01ce010c05f878b102610142ed8d2320b620d43c7876d094e1104572828f0c96123c0ce8abd034a073c5698843209e06fc78148439e0a3c4c1aa81fb15f20a1c5a6863d0cc5192e106904f1e3d129e1fb8043017e1e2c40984050bb649b426e848f0ac2129c22085c311c62b94342865f08fd0d9669183651086192c331450f9a5634bc35244e788f2163a141c28309ce09e4615850e9097176c869450f8a1e49b23e6c043017e1e2c409840520b620d43c3881b209649b444692b28a1f09e40378043017e1e1c82587cd0a1e496c03b90188f9b010c05f878b1026101435a905b106a1e1c40d904b01fe01bc24d92b3209e01a42e091af257a408413c8d8c8bd3412c40d888c8b9f0f14162450fa31a4ac48fc44e7850609e4615806f1e72134c13c8043017e1e1c3c5881b102610142ed845924b618d402f80770c1e107479944d3892e0d668eb8f3285070d643e682830a1e0a0c0378e77093625f42e08e7e850701bc02192f524da0fb44f2878700c2081c3c5894724ca204c20283390d6a48943b084d30f1e1db407f84e7067248944228865135617a412c85cf04760a0a3e6c35904e201bc0218e250f9a02fc3c3878b1036204c22984050bb618d430787bb092a12843c18f328f9b01bc712835904e2010c79c80bf24da1e2c82d84dd128e204c41a904f1e7a010c20285db00b2170c5a28f330882185c4d791a4872f010c8b6435986b20e5c55d850f80de010c05f850f0f0d15d62298cd319aa128c2e384c108ce2c9473885750c2e145c42586ed2611143e28787cd1cf6062c0d288bf1c89143e24184a30b8a1584592850f09812aee0378aba9097171c250884a9577010c97a926d13ca1e1c825881b0f16204c20286b500c203fc0a78605235e4af422987cd0f76069424a84a123c23eaa1cbc35901fe01bc02180bb01ce0e5c73b80bf093625f43c3878b24da16f4825881b102639ec03484050d6a46bc95e8e7114e3110428b8afe872f03fc037804325ea279403087870f1649b4825881b1026101435a860522da053c81191af257a43fc80c435980de010c78a839701861e2c40984050bce17841ac8a7086c7150c58f43598086030c3c588130806030c3c390491a7e350c07f87cd034a06c47838f2106b2114c1b18f3c94e3010c1cb80c30f16204c202905b106a251c0378f151c4a02ec79c80e7209e3cf453882530422) (ReplayFast.packedGroup 6 0x3bf603e8e3580ae3552553c2d705a62a9a45ec4330201210e1378842909f410c32d46f98cf63442186c43321710c262e08de681e3185c66840ef85a60b64902400f8ab206fc2de8499006e49ec0c7800f01e203bc83b87870f1a416c824882f061a282441a83092402168437c81f1209e2d1c1da87470e5610c445e884f0a212c4e01f8b129bfb0b5c16c83f7220936360d48d66813f13f404f480b835e44921f1c32b06de202c1f14d6b836e22362b6818887630c6c18c83130d360b5416981b1076222326b4c1ab1acd027e02681630b29025604a809f1349359e2b382ca860706cc392829b06051a46138828f0bfa1a44117863b25da0b4c37686a50e360bf2344c5f90d11309e138828f0bfa309c3484d49886601ba6a1c0f506c2494a69fd2af021a0ffc1be865a9a6b145414144018bb61002698c42d00dd333602c828b04e20bc4666440989160fd40d88725133e141c839840919b311bc2c74ccd825600b45b34c9584e24c42515c561091e13f42798f1d0e3e28aa643c067016a476c9144c71a3b239a2633c4dd0275316e2488306850703ec1414c5386864ad2615c271051e17f43488c53184f08bc31d871f1829303e30188948f13010c21687889617019c2168835106620dc408881b128e1014791808b0bb6183c12986328f131e245a2455f891e157a27fc4ff16152ffe07690bc97f300642b44be79e3a15a426d4bb386a20622585c44d16152e6e21891b6972710bc8db4b8595ee421c91448058926479a3eec7db0fba1e8c3d9880517362a5a009c013152d2c7e1aa8f9e870b1c4c1c24b018676096257fc18b01ea42fa57dc2e106aa2e12579c3f500a22692570c04101852b0e39283ae9577170425c4aa3936a08444e24a97808a066c170810c94e30b8410c49af852644aa4a7c94f1d320114759494f808200fc7a947c5833e0b843e280c29207427c0ba48e784f2423a46fcd6b1ad20ca2457cce719ca0ca2421c04f26211fd613c91828ef72ea4059477987920b1232fc13f22c1192e17090668a971b742a54575836245da2afc72525cd136e38e8bb2871b06240c1838d072a0b1a269c6d70db61a3434b9234895f13dc07b8124890b445c71d81931c5905e60ba8179001a117c1434457831e06747cc43df80c248a21c2c3e1070909fe13f8186879f0e94094430b833206747b1428389de136a0e1c4fd120505561c681888203010c080827902aa039422b84c901664bcc2a1863a82ab055408081c3050645ec13c8043017e1e1c3c5881b102610142ed8d230616083422c863b0c6a46b4307859125ca0b841558af305760f3c1f08c5a879f475c80d430b808602fc3c58813080a176c82d88350f461e1c825878f100e49b426e87cd09364acc2dc86850e1e066482785c103ce0f3c170838903c607ac18580d8879f3f848fd8fd68507070c08081550506010c05f878720960f3c32391d71ee2127403687f50c0a12ac7bc43cf808602fc82d88350f9a4acc82785c11f0247ec7bb42ab95862f9a11bc4972485055608081c30506010c979917b04f2010c69182ab0332030c3c7878b20b6201c40988350806137422c863b235a055411b85b90a8602cc32583cf1e223cec17083e1181e0aec62d43cf92fa126424b91d71e6108de69181990d0a0f3c38783df209e3cfc11b8f1282ab45ec691827905561164021819901861e2c409840309ba1e3c40391fb0b861a1438783cf02aa0f7e7888f3b05c222ba0aac0430332030c3c5881308061374342870f0c6a183c3d1878710361e3c40381550b823c5c79a82e1092e10741c4800903d604320aac155184d0f3e1068f0b046e079a155c0431de63bac05f905b106a413c77a84590b863be411bc5c102ab18ec5ff8c95235a08446334101838612140e180710506010c05f878f0f0e1e2c3e388072096206c40984050bb612bc08081551c6633342478d23041a067c3239129228a198c1558e4f0e1e39b417081fb1cf2164495e905723f20e1c1c48213047a218c09c83bb07be1dea0aac101095e010c05f878b102610142ed89470f0e206c825926d038601c4141806f07da4bd426983cf1ee2123c02180bf0c8e45144ea8f55053e07ec60e4101895e010c05f878b102610142ed87a3128e1e3c3e3926d09ba1e1c0e1828300de0fb47798e211a6e34cc691820d033e04047978155051e29c47884155891e44cc332871f0abd040635a8067046e040404481fb02a9157e33391650882145466c855e895f070c1418575095e1f341cb8043017e416c41a92b30b723f9c3c58813080a176c3c7880724da1374342870f0ef2462c147865f1086067c46f82e107121d741558e7291bf0aac7264843855639623bcce311c7216ec71a44af8ef215d402180bf0f16204c20285db0f1e1f1c0e1848f095e386c0cf918b051e386417081fb0426094c7138043017e1e2c40984050bb61e3c403864722e6198c70f870f092e4b0c1c4875d12f912be0e18843038649b402180bf0f16251c40984050bb615d43bc88df0f461e3c3e3878707da239c25782e1135e002c105894e895f070c323828f008602fc3c58813080a176c03782ab184e4be478784af22a929c60fd82e1135f0404040c2130012020408648e7851e3c2c32381fb055604040338f1a91bf123c0c9819f020e3bf47b280b90ace45bc78d4843891e)) (q (ReplayFast.packedGroup 6 0xe5e1468842861b07ec0b7c04514e10256186809506320c746c684911e8207346c08d4b02de1df43e083971962037c6bb83071ae235b40fd804505c208642ed85e5108235ca1cbcd8d00c20544914928908563fe46b9416f9b1a126c825816f038a35fc2b083971962170c8718d79086242721cbcd8d1b021a7c34983190626037c6bb8d711b0a1c9c1f4871307c22bf20b7c0b723f240b46bc816f19610c3604a849b06320c7416a82d91a16339445c8d670316470c2b381ab031233ac0ea839720960c321cbc4ad0f6e20cc1cb909923f633bc67b86f901a90e5e6708313063a0b5416980e7194605a40a88ab103da0dbc557416f809637f204ac319063a05ac0e681bb06360c4c16a809502de3d0446f839719a6037c56783551aee36ba1cbd1e31cc210ac21984dd02763712184c28d00aa32520b7c1bb02de35dc0d98bbb0522037c7e285b516a606346568d571a9e10cc58b416f892202dc0dd82d502de037c0258885159e0c1c6fe83551b0e367c6a981fb008a42ba0b7c6430376126c1848355197a018481687950f2e251c0b78397035e354c0a891e3251210ac7fc8d98872f32f403081bb06260c744968f5f1b5623dc6a9816902a22c420b7c355031a05bc6a9910110160fb42838d988613190c0dd82d512ea2b3c1848cbd00c240b47af87951b561ebc1cb8b57031a23dc6a94397831606bc0ba80ed1aa50c260c88b5701922f2204ac319063a05ac0e681bb095a0b54685809519d611741aa80e7159d025618c831d02d607340dd849b095a0b5404a830901ce328c4648acf205a05bc88087948613063404f8ce0812b0c2418c831d02d607340dd84ad12562acc49780e7012a2d6c5a98397057633845b083b109622d7a184c319063a05ac0e681bb095a0c4c0d88ce10612039c651816902a22ab2184c1b119c20e5c34d8308872f0a2c67481fb008a42bc2ca43098c8606ec24d896b179e44bc2bf857d0af23c7468340ef86320c7416a82d316560c240b581cd01de337c24d81bb072e1174149872507660ebc0c583d91a2217040f887b720961a4222ec16b05aa33ac1aa819116ae027c0da439781de337c0dd8319063a05ac0e684ad05aa039c5678355162633aa077c319063a05ac0e68ac3072e32a40078d3b0ac203bc2188d2b0b86438a077c18f072e32a483b905b0f16251c0078d3b0ac200dc350869f0d261a8c2e190e30a1e4a148db8b450112345c693805b8296016c0774397831e18246908041017a1e3c3c6905b106a1db43d98b31037e34ec1cb845d0b82351a22ec4b508ba0d543238beb1a490e5e5b783969663063c3048d21008202f43c687b316622f741aa8d25052625a44b68ac9012a2f2a5eec2d512e62b3c5ee897701292cc65b78b311a552dbe21690991a4d2cc604f91fb1a2e109c69d4ac3831e0c6418e816b039a126c0dd8b3115860a4c06087872096412445f91f901b200240ba83551b5647ec6cf4ac38376126c0c7816b05aa0b4c06087870f1a412c50480d900be25a44b68ac916a6269404a804d179606d456183d903e212c45e94b31831e06ec6348319063a05ac0e684ad05aa039c5678355197a2c4e1498ac8917306dc16a82d919be33940e281890ada341a186d02d23f20c3467b4691a05a47e46518595a3ae33da1cbd1fb1a550c26595839706320c7416a82d90b2a159c0c4830903a90c368fd8ca286130b6416a8567031206dc6b381ab031602e42478647239e12ac8319241004a007459883090d220c32184c3091172040466f48b98c8e30243c38833133a4acc34dc5c11a210c26350869f0d261a8c2878cf709360c2458946919662011c07f86a10d3e1a4c351869b085610b42878cf71b3e02f413c869109361e1c3c580b11b1e412c3d1814b11722a5a598cd2719de36ec598899c8b2b0e5c07f84ad06360c64189831d115e346c2ca864717d606d45b7831906360c7418988af033203fc0738169230232c25b7d0991ae610b48eb8d788c130a3c42145958936066458985c11b090e5e18d831906260c7416a8b6f238622bc68d8c27072e35cc02d85070c1216546b6814b00824bd46064397984e0b548e18d1b06320c6c18e8313115e027c1cb8cb0984f0b548e1842b133e35cc2198c0d813e32c25b7c48f05aa0b646708d171a9602e46b38567031606240db80c10f0e412c8fc916f1ab52cc672d878696570a543358d6b181a2dbc189831d05aa309c07f815102d22cac8f183031a4a0d545984b2b852a19ac5b781510926363468d8061165640ca613cc271f8a36346a54c2786320c740b581cd1f8a0b5468b81bb06063bf46a94b6f99520b5416983031f8a32f4656819b184e2dbc65c4c279f8a32b40238303197a066c16b82d300aa45c411a81a90bb632c420281bb01da0d5492a880e981b35ac335829505aa0b4c215843306063f146138cbd195a32e40cd8b6f85c22dbc60681a906aa32c277ec355179135ae3358d6b08563bf48ba8cc29dfb35ac2159175085619ac14a8313063a0b4c1818fc5184e36646ab81691b122cbe1708151165d35ae33582951dfa349c661849b00c222348168797128e3f149148d56911b0b5416c81b7037607146b9888d1b85334630280d91ad6334277ec66b06360c7402b80b707ea3bf44d24c138ca21a8434982d3040e0b842f2860d18253d0602981af251d) (q (ReplayFast.packedGroup 6 0x6dc0c14bcb979620d43d78b6f02023b1c06f888501ba3d8c2138f988a9f110c2a74bcba09e2dbe21691d71fe52d7e24d80612416182a5adcb5b0cc2397a5adc1510ace3c8424d8b8f041206dc0e285b921c613fa598c4ff11ee3d8c5988ff323f6397c2198b45a3c63c82598c0ed00923c840fd9052825b19dc338829f0c1e04b2595c4531b69295621385bd031a054452a4ae58e0e19da27fc4ff16562b9476284ff1b6e08348eb85951fe11f3621687cc965742647f44b29808610b49614b0b82962682572cae509fe2c1606f8c5a95cb3f045728fe9213213fa572cdb7041a2b947fe84ff1e3e126c8eb8ff121e6204c41b897501a92b9633584fe8d1317bc34444ff9e3e2b946db80e71cba36dc106849b160a3ff414a84ff16162ca47b0815123c62e3c7cb81b719352ca65828ffd16270a547e24b0b9cba2c147fe829500723f147b04b059b6e083478f849b16163f045828fe91b6e083472e803d086609c45898835106620dc408881b128e100c20285db253e45cc7f84b13960a3fa46db820d1cba10cc3e992b2961739745828fe9007a36dc10684330fbe203c40c881320961e1441b8b0b1e3d2c1658291d91d892c4625b91db22f12c166db820d12ea36dc1068e5d006e02fc82d88350f0e412c05a8ff11a923fa46db820d1cba36b46d58f1f0936018406d829f101a276400a89d50c9e13c2572ce5d15ca2c142478ffd162212447624b119b6e35241064b0589123fa227fcdb7041a36b46d5843309fe3fa2572cb051cba36dc1068ae51d8a2c4421884331fe21f047f44b1182023d2c7f44ae59cba2c1440280571fd236dc1068433052a2b942208136960b36dc1068ffd12ea2c12585c06101b2369c8bc4b059ffa39745858fe91b6e0834582843121823fc2582ce5d16163fa46db90a716092c2e6db820d086601bc76283071f821f7c4098837096e126c78f47c1901a00543e041d9892e10c40ec4b038ce20f543824afd885e3022579c27b0c32275403c82b3257e249a211c07901f2108c0a3902a95bf120c1fb84a1087a1bfc7f787268ff71fec95e4ac3a52608c2558c019004202ba553cecb00da3a222ebc043225a101a212c3f7016e06a42b385c91a6a11fc82091350bae109247ac797103e251c3ca8811085e3fec47a90bb22f129c62b381a50b1129ae2b78d4294cf06644ef899c8cc3037c06e45b585ba16d4330858e9483158427c91c4827702dc09d898794d625a23f4c1bb23f1097617287e904b90ba6197810905d1192632485d892eb19ec0f3496987ea122465f492d809e4694058492b890e3262426c0551099237e0308d50918f016c6df48b987960f14386405d80ba09c4553488d89362902421c28f04e217f411748418882186431c42d785ae0b4c02c82329017191c2478cbe8f83122c2fd91388103002c04046f999be06ec45c4691807a2c2a2bec48b0bf6198a287c1a71acd1176822922e81e310c464340ef886248a204ac377249d016e077809500b603c466f83971a42037c35086a30d261a7c8eb850f1a82116484c8d270c1a10b42f28b0281e3025435086a30d261a7c02d91d70a1e350422e883501e22dbc935445d812a1a8435186930d3e016c8eb850f092e0fbc6a0905b2432117202dc0951a8203c402d4177816e0fd402b89a480b702546a0805b19be0c246908ca902ee10ac2198ff91a4d05de65480b706360b5c18e82d902ee20d441b8811128e1f7c69383f500ae00cc02f807d245210e468b83af8a0204ea0bbd04f016a34ec87f8d2a80b732a402d928500be35244068d2680b700dc05f878b128e3524693805b0862430469540f18cf6351a02dc0372282022402d8d16813b20d49288832812b0c6418e83af02d6073404a818f0376126c060878720b6412c82488bf106a03648fc800902ee154c078809d096a04042dc90991b76438c6e1409d812a0ebc0c780c101e2126c0dd878720960364000805f001647e43c68a090f16204c45f879b0f8e0c6418e816b039a02ec2be80510afa013c026842b0d421a4c3068691013a2b245598ad9036a2b6c1d5880b0caa2b7a348c6a10d2615f4027860d08560b4c3488acd15b22b1c10887c08d2315f404d804f009a10ac34887c110161be48eb8dba8df31be48eb8d5a9017377c2768df88f83363c2768d948df317948fe810904311a460f784b1165115f621582d705b215f434882b90162052c0f784b1130e262401946919196231c4d2457d92da25a44d240f1875e06ec04a818f0f0e126c82580d900be47e445f8c6901e2331a1d7c095075e01b4348857d0d3700dc218916c8afb15f46584691875e01b404a849b08ba1e1c82580d9012a0ebc2ca90991119165621681008afb126c6b3818b01821e1c825857d01b10ebe04a83af0b2a36046588d791a9235cc03089e50f0e412c3028d7f0c13299c2bd4595875e025424d8319063a359c0c5917d0f0e412c2ca8cc70c12017c1d8861703a9182616a82d919a11656634857d836e0ec21d7c095075e1e1c22ec45d22fa359a22ec8691ada210c14589f31ae10ebe8eb83ae87630b5416c92d4875f412c04a80bb09360b5416c8d790172359c8e18567031606ac6ad8189007e26740db878f0f161e3406c88810f46282402f800915e636ec080842b1b76367c6ef8643075e052c8ce8d8f053a304a1d7cd3f03d9) (ReplayFast.packedGroup 6 0xf240e8424b878e092c93c4099813231ec34a8b00849b1d345e0421f8e962ee2051cf2d02023a4a04cc5450ca6028c36f820702321a5404c8c8504e20c7c12687670dea087c297424d856a093431988c52335151613880a30dbe081c34a8099190a151454982bb0b35151688e8343234e028c103869501323214297431f9266253418f86ab049a21bc11e89568a5f2d945ba863716d90c7e49d89330c6e2532051c6530d2a02640518c85068615145d5831f0d6a2ef48d38b7c863f1a5404c80a30a8a15045db852f17620c7c6958bc50b2e32145d580ff10b20f245a08b62863f0c7c42c476792962574498863712711a5634a80a302361d9c0da8ba90922029418347678686349234ac91b0ca6046c58c8c8c8ca7028c1a18ac48b370ab43294341840608c204cc34306822afc8af86cb01322ae434a85fd03163214393858a85fb119423a858881330d0c1a08abf0d960bf48af85f3044202643b3818b0146321416990ad0b360b0c1e3927904961bd423292368b370d0455f80a30c42062c64282b50a82438410d86748683062c0518c8504e20d042cd4abf81462afc2a28632957f0264051824d0586114c1a180a3014a350c0b44099957e119415b87670316028c64283431572162c6298c79044e087c37a80990a8a1104319824900f92afe55f818b1603028c642859a958b11640b44abf83160d0c63c8ab9051e1b1c64290cf0b112ae62a080a28ecf028c2a0847b08d632140c585888d5b08ec4374653956a2afc55c8ac50c6f08ec580833b0d561ab22cec6d709cf1b6c31b42f788d2139a051c91b190a0b4c329868d0d8e1b0436580a31752046c8e1898f05ee18ec15e82b7156d0bde2c5863b05ee0af415b83c9079619943b385c30a5634fc577859d17c632764ba805097c72bb41bc8ae28b3b16746238379183d167627f81e71a8e2f8c2ce8c9c9a8f1cdc6224d3f951208324c7c88505763f1217bd02f0c75028e32986cb0d820bdc4c780a30c75194e1a190a11a7e263c2a18652931f09c431d8639044e0934161465386864284642898f0436438413892ab05a6194c42c4d3f868632144c78d3f0ece0bf46a1c2bb1f8a039a6a0c05112ea083269fc34302c60bf269acb6516da2df411d86e097732f0c3ab8bb896af0d540dd8b569a4f0f246934d2b8db20f2c93c424d878e1b6c12692789a4f06040e64d25823605a213fd2d50369093e0378050830309fc0c042498492093c37a491b878a2162370cb010d52246c37043a386760e8a37ac11d0de9319e2158c66884b109487d43af875e123422390a69a4304dc7fc45b58ac20fd424880b7035e41cc28385b525361bfc8594d1b88662f72449c1c51125345e82686049a17010c872860499cb114c250412d80da127409640278c8e12440d48567052a009c4a186688d4f126c40788132096206c41b91f9257a166425a451784460d02276c5c30ac2145c27690e30d4e334e03c908a843711a491141438fde0f5c0e781d50e0a050c0c342158436001410a4cd18f5e1f640ff4cc786aa4a9c0fd909f249d32f67da81c51e0d288e32181fb0cb6288c1434cb980924c0a2e7cb4b079a173a656d1f923ee08da211c9fb2386069421192d69953063c45f878715e9326e0df818f13be2bd264cc2e103cd076603381d892d3292c4b44c95964a321e23c8c08990321542aa851098db10ac3c94c698dda497a059c0b3015e01d48e94341868231e262dc3451901309e16983410651304e1e481d4981b11bc238870c97bf37ec0b44bdda09e47dc3024bcb8c0a47dc5a34a55837e29525cec37718d91fce02c92ba84cb09949064487890e1fca35cc0f523dd0ba635c82e88507158c14146e386761b8a598c05b1be12b7e02290da93d302e48df49a98092445247ac047223d1eb60cd8b9c811b00e404642f3a51a0bca185c019238d0146028820d08a6014410684830615130e07292cc884b1e5482d886886170144106830b094213fa185c4251d8e3c8426187ad1fe6397c01b806100a20834302879520b6172447a8feb1bf60c2c05e47ad80a24a9410644c380a208342e48051041a039426444259e42014410684251fe6130c72f80e120a1130e26184ff00da1274028820d23b23fac01e842f038a18145c787970296054440f8f63257a142c2e48bde8987014410684a18b8e28da212c425232613fa212cf210f5a014410686831cbe018425089a9098618143ca87af016e36c46d784251f32109c7b181af0b16014410680a715bd1eb6028820d09421a0c72f91d91fd600f46d88daf09ba109427e8f990f5a3d8a4d4c0510b920832475c9a9249101464f48feb166223ac72f80511aa923ae7908b3113d23fac21b90e70c123fe47b184ff1d8e23ac0e28c68968b412c3f44b3193d23fac59891d91d8d2cc67f989e91fd62d1472f8431236e2cc25b7c4f9216d2d164f490991fd52cc62448d6f1ec527a65988e5f08662f744f48f991662397c5a28f2116b706ec5af4b4593d23e645988e5f086616f427f88f7168a3d8a4f4cb311cbe10cc01e89e90b7216f427f88f7018a3d8c26e815116b6100c7f988190f0a3d924f4c1a91662397c21989e925663c824f4cf21106e251c419904b1662397c219806116be181491481b709fe27a47b14b3197962dbc3308f9916622c147e14b6f96de2f760808ec6979f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a46af820d02a20b84557424d80b634cc18c831d1ace35ec0e68173831e06ec559407d86360c7419884c100fa05ca124c1fb24c105de02d817719fe111c02d817719fe120418d831906260c7466f84a1133e341c670824901ca328c0ea90fb0df20ec43ca88af0f5e156448a424980b605dc6da8cfe82ef015c24681771c6a092407180cd215615e418d831d0992112c03e42499c6a05dc18d831d00fa0e5c06f8d9120ea08e6148820d04573634110cd3306320c7416a82d31af607340dd835517b23d041708d5e843f478c6338e6082e303b40fd876f02321d943ca87db01b205c4927408381062b7a0e9c78f10d1074611e825c82e711cc4d2416b893216ec25c87ed0b3d051e6e990ff1bd9047e2d583d7028e1cd434e8520823b203400a8439167e11a4327840d081e136486f41198fb207ec880876302e6493a089c43308f902660309032812f025c08c809907360e741a1858b023e05a2052cf6d03323b4204bc099073608e45aa809902320e6c1ce80970b1613740e84097814a05ac072809907ca0d0c15a821f04720bc404b82210da204642ed839907360e2c1ce814b0226345408e92788227074c74e818d0b16426475584dd02263b320e9c5c10cf630fa0e8c099012e08e417880a503a217f475041d1814a02641f2821f04721b4408c80970bb60e641cd838b02960b4c0c6909903a217d42af8ce683a33b447578113808e101c0c0907d022505fe83e8406814b05ac04c83e504720d0c15a809704421b4405286d91a56047630d81d081fb010c48640a582d602641f2838b04720d0c15a8093014a087c178809704421b4408c839b073a03f40e68d2703aa05fc07d92ab04560924386852505ed03f611080fd0302074c08e40fd849a03f4277858a849b03ec0c2856f255608ae36582d30b6e074208ec22b04420474131909682d7026408c868707320e6c1c5839d06da05ac1e5858b0a4a0d020b5c34301320e6c1cc82390c6e087c178809704561b4408c838b073a0b4c0b58181004241520b5c58b0a7602bc059807503a605aa10fc09907320e6c55b809904721b4408c8687043d091e232858c843f0ad4103839b073a09341238bb7043e2ed2123c24717861d445df424d87320e6c1ce8d3516fd092660685ac823b08ac11086cb05a6466c17982630239091e3ab824c8473025c1a18163218d07461699279219a094208ec70d144d046608c82690232026404b822507ca31442a0811d0d9649e434b81d0823b02641ce839b073214dc08e41d3831e06646a641d1933e18320b5c8af031a338a08ec2f7087d0466343809907320e6c1c5839d02322df45bf8b7116ca1b3c19d8ab7056a2db45bd8695113622dc16683c3077608ec5c087cf0a5605ac5bb813916a5046604c8399073a046462381190d0e02641cc8c45023202641cc838b183e047408c809907322fb437986b101320db40e8835b0ffe227c19d86e483a302641cc836d03a2151462441d181320e640b58bd2823b14dc343809907320e2c5f48c3318320cec37981d1186e1cdc08e41d18a6e02641c5839918320b343438c330d9e0db4695852b02d608e46188bcd077a0d6c09c87fc823b14dc04c838b073230643438c330d520de40e988b2823314dc343809907320e2c08c811d17d230cc60c86e30d521d2c62f8378823b0d0c04c836d07160e6408c80970d620474695852b047205ac0e8874b048e1b8c19d88a3113a26ac452885b04b20de41038c1b218e03fc590424797ca11ac5e341d1823a34ac11c86b10d0e025c04c839907160db41a18bef184230e416686f30daa133c5ea835b0ffe20043648809105622d42e587170ca207448638169040e01fc12d41d18d9603fc17884eb07fa18320b5c5a918250476358868701320e641c5836d023a30846268739077e22ea08ec74b0aca22cc456889f068e22dc3718bf317ca1bbc0b5835b178d046629b868701320e641c5839d17e2312c61a8c2306761aac08c8c4f0e7e07441ed411981320e7429b8399186a1a1c62586ab0676274c4e883430db234ac295823918762544372807f113605a42a08625023a04641248c2d048e310c6d18c0a8da3025c0b18c5083a322dc0e8469596fa1b8c5bf41d1877e1bdc395416b993e1b440b5859303a115963588564849719ec5e54247878e092c123468781320e6c1ce853d0a86162a329d04b0f3d18de02a80ca8bd7126c2198b8e8b2f012c065456586f240f43778c248a8b1ac4379833b0e6e3182273c8a3113a219445285eb0d0e138a235c6f306b649bc1bc434195ce2bb45718ae908d60d0457788ad0b2e151223ec49b162111ae3a6873b18990d065768ae315d61aa438a42f388fa2e5a131c47b08ea00ca122c2790c7508760259294812f0b4c1a18099012e15042a1863b07ca0914318409781320e6c1ce83430b16047c0b4809907360e742c58a790732013c04b82630681025e04c839b073a162c53c804f023e0e64277853d0a76087423d84750ace159407e809705e5087604c839b073a162c08f853b0a7a13bc2928d2b14f20e2c2c6846308d216b4386821d1826061210ec04f01320e6407e821d05e7139c179421d88ca11ac04bc04f012e0872245c48b0825166e2198d1e86b70ef41ad437986f21c520e9c89f03a5151645b86d08a5f083472b84311fc90c7e2318cd883a3) (ReplayFast.packedGroup 6 0x42c08389108a771dc40cc818d1d4d14c60988b3a8a4b1fa432990d68a470edc11d83332345143e323867089ef15442a486e9255113ae79a82791bd6379c2368025003a00c423b909101623ddc0a5816702be299c49381c50cee261480f873317b511ce27b85091d2d070e24181c2842f012410b4409881239040cc8b431c5110260cc8e290316067471d840909d6391470b80431c8e19ec2e084ee881312b405d80e7196a32c439284091c7a143c27e848f1c2e32d4658858f08ea15840e78e43038a2b5456983ff08e62b62204c7250a0e4254204450f88561c9470b849b0086465227ac67b1c8d13be24d886a89d721ec71e436b87a20daa068c4dd01a113668ef91e509de136a264c42b146d130e36e86db0841123686f8894890f42b427a8a4b248111ee18b831503a90f3e1e7812488e7158c23d846f0d1111ae1489294887310e4334444b86fa27d2224c943169911162a180b088731c6c3908a2687b710cc01e92068237046c5d443c38b8613b48208616877f09e439843af852a323a063cf0b0922031c7c283af041a29440718f5107863924335868300a23ef432183ef093a2c3489784fe875f031c7c28f0b07b6037c72483c31ea2392403083af11ee3eec68d84fe818f3c2c2488445041a0f6c06f8e4908720efc7dd80c71aaa348221cc445041a10e49168f50888b06a42b3849101c6467c00c8943232110e60238f0b07b6037c72483bf0866054414a8c9d08f90f6e78588851ea210e47c280dd0352467c72490fd003200d40a883db1f7510e64428f511e16126c0dd83c31c9219ac028864308723eec1f6912f09fe47ec7de87d3195910e61e190991c910f0e785821f07863eea1dfc3bf1f763f147a8815100720f0c7c281a9175e331400c820d07b740ac0db85ea878706348f180ed068e10ac21984ff041a038c96543bf9f8a3d4402b8baf1e16087c7c243bd8ada060a0b8c04502e10ec6255880f190e0d021cbc4dd21510de60d2856713f61ae40ea435b873e0fa21a3d04717590d06216880f10262c9441b85b9046d03de07b805903620bc427b812a863700f4877926480f701ec30e4313a4663c8a184ca370c32148a179c45121610b963238bea85b30f2c38242d787d230f41e2818485ab1acc1be82e484c7133c08484e884731b0460a417d82fa2552114c6c1068a0bfa0acc13302b1060609984cf021214443d38158828f09e422240d18bb603f2055c42f020101f603e805b1b6e2cc411480d119fe0a546db807d00b608a459880d119fe02ac2498181053e44a42ed80d119fe34cc03082d3108636440fd82390f2a43ec82b8146847300f416982d9102226a420284071abe10ac21784dd00a6374c09488410a622cfa0c0c0d119fe124c699803d229a191c8948dd30bb610bc4858405038a203c6f684ab15f9034669982d3108636440fd8101085e279460e91571ba502ae1148db700fa016c699806116620b4c4218d9103f600f41f684930302201406880530316357c6c68d7b01da1d943cb87b1015506061298db700fa016c6998b3105a6210c6c88229013e0c64189831d05aa0b64159823904c635ec2878181034208346af8169165d08e624e823884c706ec01e9291085e08e68a68dd28457038c495422980b6027c6db8cca80fb08ac03e80e3165501f611592a5045201bc04f8ca300fa0b4c67b8cdf0df20bcc48585db163908a6636822a80fb08e4215805d0d421a4c32882630c1a08a4115809f09061724868846d00f908e602e86a10d261944131860d0516176c04f806f194633ac01e8643047221fa131c09f06260c74131827105160b5c0b4834106360c241154341813e08ac1848ca28637194434f869306320c4c6758ce102a234441f4872707c22d22131c22b013e098c179830998da01ba179cca319d233dc66f85e50df2242a131d2a5045509362f2898a8457027c02d8ccb049a016c115820d0ca201743508693061218346c885e50522027c7a08ccb06260c746af816902a22cda115c05b04c60c241158d9084c7027c02d8ccb049b00f467f806f017e10bc3c38dd3209643fc69990fb1bd908e63898d10844307ec2f286430fbe32e4833881706ee440a04fc09f1b72093204fc09f05aa0b64110805b1b722cc4699866b047233fa110c09f0986194404f805d0d421a4c18c831d00b634cc1318cff072e18346c885e51b1a07346bd8221037608341488bd084c7016c69982d505b208e602180bf0f0e412c11c856d031206dc8fc91fb1ba508e602d8d33008635ec8c68238849b0174463409f813e016c6dc8239a3ae374a04fc31d0632075402d805d05aa0b6404f8dc31bda34ec07282391a0e010c8c68d7f0312115497e4239872e19ac5c58a51090e36546fc82911aca10ac2f281fb0c9613fa04fc31d0632075402d805d0d421a4c04f824d038a098c6dc8cff072e19ac3068d911662179411c8bd084c701746778c91118d09366998c9119bd027e02d809f1b7234ca04fc06d0c0a1e5482d809f00b626746dc8d5e80bb426402e40a9838a2aca02ec05d01520c4c18e8bde8153017422486a3063a172486884f9015215220bbd04d11bd01760bb80bb00b6039c6658d33049a018402e818b1b22098c6bd82f30f0e41da179d04b20921fa450f8dd321ce357a131c0bb01ce016c6658313063a0b5416991c31ad2)) (q (ReplayFast.packedGroup 6 0x176c17341e387ee033c76d842b096213aa096c11b019e0fdc06a8f3509360fd48048edb22fe1e1c825806903ce06746f28de9003a0094865859b08564c1413c80af05760abc51889a70a46277206ac0cf023611d4236802f092e04b40f1842d16520354749883300da2f74825881b1dca1fa48fc92bd1d6206dc28591a883c704b408d8497019e079c1fa801d004a3b4c796819d21961a6c060842b1cd61e1c82d904b106a09e48fc84b9015e078c15d8a30825b046c24b80cf03ce0fd400e8025025a37246e68ed31e5a067434d80c11cd61e1c3c6904b141202b482b806920260a3c21584b104f202c40a585c303ea148c4d1428f88ee11b4604412d819e016c23b847508ca00c400e846d085a165468a8e9300da1a0c5ee8ee5051e3b9c8798ebd04e2302409688330e5e4acc51385b90c0213ec2c386c704650a3e21680cf0d06345402d847707f600ac236828f1d7a012434342b781821e2c40983f700864c14202806f0bb6016c173878919b60ada173c47707f600ac23683f71bd6454c81042b788ee0fec015846d22a639fa08dc02f019e3b841fa900f0086079c0ce80c30f0e412c1fb901b1e7647e40db8475231a3ecc0c4806d0c0a409423680e38b862662070c3f5201e033c770804307ee406c23a802f231a47e45e78fb2819f046c07180e1056e033c81383f7003a037c98282e7252a079c071811b056e409c32180e107ee033c06f930505ce39e401e8031003a26f41108fdd04e208c44c985db0c56188443f89cf138e08f437042e7851a0a447ee822103cd033e071811b056e409c1fb80e108ca007401280cf060e0a447ee81e7044210ac82f9304856f038c08d82951bea37dc23b846507f600ac23682b38d2a199a0f4c475005e25141bf84491471076e23687ba838740842178e7e81c7119423680e320d505f68e48a1c81c3046c1fa900f02fa0384232846d072105f61fa8f2d07ee0fd48048e6b02fa3dbc01c815103863e940c687e9037603b473087950f320d1c26e87810f5e282480992271f3605d40f6836f03cd070e0d483f50236403c232801d01c603320bec3f50236403c23a81af0385046e1fa801d07ee046c335829502fa40247358f2d08623f147b791e3175e3e920bec11b052a19ac25683f7260a076c79a8e27007a019c0be88190f0a48a47e28ef883b7046c33583f7095a4c1424d81db1ce600f40be880f1032204c8258785106e40b48bc81e10c15076e08d866b052a076c0be803d008e3f1471c41db87ee12b4982806d17ba11d4236880f1032204c1a0904b0f0a20dc73e91f9046e07847b2417d823619ac14a83f7095a4c1423b84652232101208dc46507ea0fdc08d8307109a037c0be90091cd63cb421881a9035e3e948f18f6e82fb119408d830701be0a344268031003a0fdc0d481af02fa3cd47138ef900ce0544876903282fb0fdc2569305006200740be8e731c8e38e43f480470f2a2044876840482fb0fdc256930500620074876803d013210140a8880f1e9e2d147bb411b803a11ac15b80df08ca0fd400e83f703b607a4069811b201239ac796843100ce2f744de901308ea11b4383817d0a4d046e1fb84ad056e037c9828465003a07a406981db137a11d4236870702fa25b408d8f17038a149c7f0411b937a11dc23686770ce20acc15a8621132626ec55181df0236243a0f4c1db056e11dc23682af15c9076e0f382b708ea0fd401782e70a6203240c381db03d225140c886531f723e941108f8e83d30dc41b9836f12c224fc63c8921068624bc0ef890883b700bc23a818707ea0fdc5018941032207a40ed8fad1f4a32b47844531936e119400e80d306ee046c487853112da1aa44dd837313a514c60ef89ba86ef26ec1b789b485cf079c06f8465003a0aec15a82bd01a6172c29883770afe06bc173896d13860784487453188ca00740698679136e14c44e946798afe31ec0d789ef12e20b9c0f089108a6326cc4e58993136a25b411d91ad0236273c298890e8b9700745d785ca86ef26dc1bb89d2856f119400e80cf0522079c15b86b111c2467c2e542b788ca0074067829103ce19e446b80cd0062009401788cb0da2237437288e1056e23e4467823b0d9e23641bb89010afe06bc5f084b103c22394461845905cd1b3e8d6811b18f623f446189010a631b3c19d86e30a62229a372c1df06de1bba368c8cb08ca0074067829103ce033437288e103be1b44377c8c302362362372c465003a033c14882b7233e173a368c8cb00620074012802f03c60df45f0857f120119e6232801d019e0a4406682ad11c21ac446581df1186046c46c836f06fa237433c89008d63119400e80cd02fa23741b9836f12022364354cc7903522482350c465003a033c1cf80cc8ca7079c1fb81910336194c350842d245a3eb2350c3f5245a3e9234ad1b10bf240da349c8e112020df446c4687a332101221cc47708ca0a4c21c468387ee3b6c23a846d0d4e0d04772465387ea0fdc7b7842d1eed192e1fd83f507f2372c6e784da8c6f067c570461d805e060c1ca81888c2f161c090858c8967126425945fd8cde15a22fac6d70a8d0f3e09483cf235917ae68b899c8b97248461e45b78dfa426a2d5c37106f631622cfd203005a05822b7d121017d13a635586e482b3133c0ac87a909d1159658482bb185d145e1d385168a8b) (ReplayFast.packedGroup 6 0x412c3b0821920ae47e409a832d05420a8c8d1412d88ee119409643cf87ea0b9c2368465118e0fec23b802b22a20f3a0e1c47708ca0fe433381c30dfa1f421e7c0bb07ea0b9c463847708ca174c05183f90cd2198c2fc87d1079e0c041f1844908aa039c34944c988ea119426443e3814611d4232801d004a09e41f180e10c5602c4264c53d09910f8e13c801d004a0aec84743cf804a0f8c051844908ea119400e802f09fa0f3c264c5430b0d115623b8475069622e41f440e181c22a6454a874f1461112607380cf11f10f8e13c925a872b0e5453b8a7b0e9629ca1cfc96112b61d2c4af4395872a2a643ab8aa0872b1d443a68a94872328fc524875114850a3e2dc897883c70fd4173846d08ca231c1fd8477005645420edc9ef0e9228020e1c9d713961cfc4e7412d87f600ac236915081cb03943a387591549046e08d87470ea62aa208dca9d0e7a2a62072ca3d0e7e28d2071c085124903860708a390e9628d2070c7590ea62a8206ac75914ed033e47e874b1201028e23b846507f60fd4015846d0146038c0678dcb1b9e0acc80a40cf819e035407180e107ee070c08040e1819e03842ca80a301c2039408d842f1379046e0728465019e038406a8e791c4e01b468584a11cf90396067804308ee028c23286670bb610ac8b440cf81c6028c067847708ca0fec015846d1a2234541598ee681c7035405180cf01c626f446a845301cd038e07080d507ea038c735846d0862434480740e381c6035423683f700de434498240e38146033c1fa8031003a3b4c07185db0bca43ac75e40e387ea033c76980e101aa384c217803d080a203c1478e9281c30fdc0678edb07ea402402180a308ee11948bf878b10260384037840522324082070c3f707ea40240678edb22fe1e1c82580d5260a046c79a40d587ee03540678edb07ea402408080e12036028c0f189ca81c3028c07288d481ab035422a81da81ab033c071812d1d46038474983f51da610b40368bdd1dca345406a81e700b600ac236802f229245dc5158eb103163b9c1bfc7e903760d1e6688794856f0d540bc412d819e038c0708e9307ea3b4c2168683014611dc2328031008e10142ed8c751d7a43cc3338ee681c703540f380e1092e11d41fa846d005e06740718f2d00da04b47b7803f0bd6463489b90131f4a06dc0c485c30e0e27fa096c3f52292038c7d280251e5a04b48c640d581c20fd406780d51da610b468a805b08ca0fec1fc802f0aea136c75182b70f2a20d411b85b925ce3ac43f48e92856f0fd40678ed3008e345402d846507f600bc3d78811080613745f3837f1dca109c75840d5805e15d406a412d80824b747e740d587ea038c7b7803f01aa028c1fa8f2d231a3e940d5893681c71654070c0cf1dc20fd480780431e7601b48c68fb322fe342c3c39025209603848fc802f08ea06dc0c4846d0356038a051c0cf056e3a4c1fb80cf056e3b6c09683911dc210b4051834703623a8c0238d151a2211941fd802f00da1a0c5ee84031dca13745f3439188ca1724264847501460fec1fc80cf056e345468884db068e11942e4858709ba04b40d88ea3008e06ac758839f07ee3b6c1c88e1308aa3a4c51f8a1903d614921c8c04702a2472c86b434781460fec1fc80cf056e345468884db08ea11942c6858f07ee3b6c09683471d6214cc2e484fd1dc23a8c216818d12910d1e05183fb07f2033c15b8d151a22136c23a84650b1e11dc236834686ff11941fd83f909b63b221a3ca3b0cdd0ade09680a308ea11941fd83f907ee0adc6f38deb1e6a0b9c80d849b09b60d1c4be85b911a10d1e1fb82b705ce406c09680a308564c141a381631eee0664149828b20423f5c2f281e321b10d1e00e802523550ade096801d004a0404215842f068e0adc7ff8e26856f04b48bf87872096010c051846500da342c8c691f9036e0adc2508fb6868f04b40518293020210ac2ca828b22fe1e2c409878f0f8e1e1c02183eb004a0fdc8138fdd260a3cec0fd85e523fa09e4848806d0ec208640818f7c85cf11b486842b788ea1872096c0a307ea033c76983f7201204b40db8f2d23f21e54145905b10d23f3a096c0a307ea04b41d583a5073e0e5479683f5005e11d40c48fa5019e3b4c1fb900903761fa44b8897b12ee26343ca86b323a20f8a096c0a301aa0fd423a802f030624bc7d281bb1e5903561fa80cf1da6373c6e5847508ca00ac236818f033203547d28f6f08e6192c76440d587ea033c769847708ca11b40c5818f14763e92051c347056e04b406a81e7019e11941fa801d004a11b47ff80a308561304173842f0b8e389c73e837380da342a173ce6b1e5a0b9c03387872096171c30290128147028c08085911cd6207482d8af6868f035423b846508da183c33a82af20d50ade06a846508da0adc0728390856f033c7098e93068e0adc09683f5019e3b4c217803d01aa11dc236828f0efa45e41b981df055e47e43cb881f22ba16421b9c46d08ca41aa1a3c0d508ca11b415d906a856f0fd40678ed3025a10bc15b8a1885cf2bdc8bf8e6a856f114c06a412d81aa0fdc0678edb07ea402402181e7033a030c3c3904b07ee0fd480480cf1db611942368f35020210ac08d80e50989046e21583f708ca39cc25090fb203d03560f380cf07ea0fdc08d805b01aa3b6c804819d025a0adc0f1916700de))) (q (q (ReplayFast.packedGroup 6 0x98c0518109073e076c11481e302421d543a9820713ea29cc54086b7051e15e429487eb14a6298c42390a283c700c400e81e3046908a61cf81090366076c067802508da0e9426490d1134209c407382c683b704240ed83a9235a06c411443a983b6098c08480cf026a028c07080a30afe0ea436389ed03c9076e06780a303b603840ed82630212028c2bf80d58722035453943918eba1d6c54a41e583ca29fc3a18a7683cb1d6c3a48aa483b70e440ed8135073e16dc084857f04c6028c23b846d03ca0f3a1f1ca9d0e9229ca1e7c9a70eba268a1cfc6d707f60fd41fc846d05d3136c108d0d1118d076e1c886bb021215fc17485db04c604d405183f503b61a7c6c4872707562a8a0edc6bb0dae0fec1fa83f909b6289c2db870303b608447dd836f14161d2450a439185d20e444fe86b704c60cac08480a307f60fe41cf857914b6046c2948a69099e138c42487730dd21324852892514220dbc266439f814607ae0f58a7a87230ba4357826301461d543a9810913ea29cc294857914c6294c26784e310921dcc9088543123d0ba61318109019e04d4051839101c2088c174439187f60fd42bf839125a229bc3ad8a848723088c537875d15010ba654387531501098e067813501460fec1fa839104c6183411186c301c1098e0678a2907220424067813501460fd41fb8a31073e28e40708655200e3f34174899b0422279c13189ba85d3033c17480a2873f15fc51287450eae28f451a85b7075626ea1c8c109006200741c8839f079e0ea41d58234873f0e7c1e7c0cf072228a451c86af040e04240518a3101c21d4432a8a250a5215e45108a1d099e17b43ba886c873f04240678135014615fc5128a310e8a1d5c51e85b714690e4608480cf026a028c1cf83910afe1b0c3938a250dfa0f1e51e874514610e4606780a307ea007401283f701c218b4264839113350e7e14580cf13750ba6313862f146228b450c875107c5098e1d291ac84470fec1fa839e8243028c1fd83f5003a0fe40128121044e18b435e89fd135a18ac08d8a99214a1d745088a7b06de150c07180b10516395a090c207150e04844fe86b7044629ec29a8a5b0a86249417487eb108e14a41318a688447028c0f5c75d153104861d2822304722e444d680ff024224941998a5b0d6a0f1c0f58a7a878f249429f852901c60564534439f8d7a18321cec3fb07ea183431691848213033c4a280a30212257c3ac895a8213033c4a280a30212254c3ae895a8213033c4a2839d0d761b5c1fd83f5003a0fe401785770a8604944a689090b92231c26d8a2704721c0c49f810912810e76051847508ca16344b0858f0e9e14d44af439b952a2a7439b8a988733187c33a424788ea091a116cd5709b5033e06789cb019e0f3a06bd0b30c65033e17380cf08ee0fec1fa83f908da231c93383c701ae0d2c26d83e881af033c1fa846d08ee499c46383fb07f2136c05183c708da11dc0678031003a009401780d705760ab433b91630b8623f43ab8be081af028c1e38859019e035c116857f072b270c3ab89ce845b11d41fa801d005e03344a181230a7624da06bc39d20d9033e067833f01ae0f1c1f4839911aa119419f83c707d20e6c00e839901a611b423b926705a600c401282b5057a26145ed80e681af033c19f82d308ea1194018802508da00bc29886d70d82289c22984c719ca115426082b5057a0f941c5839b0a8614a40c381cf029228ba067c0a301ae033c051852f01af0e540c583d9026a028c1fa834b05ce0e7c116900d0b82112414f82a907d23cac0d580d71f45112609a847708da19d4313861f09d508b6051867b04590e7e23b846d06b60ab441f422d88ee0fd4018801d08da235415a82bd0cea08b430f844b1f910e561ca84490a610e5606680a30b36007401785a9025614f41cf84fb072916a606680a307ea14c429d89610ea2150c4a9459b819a028c23a846507ea007401781230a62112429d89610ea2254c299c5350b1d11261a586d708ee11d4232846d05960b5c51d84488a63028c29780cf01450336232801d019a0aec06943c788ee11b41e3883e8a5f274c293c9cf0e96272a292c5a90fdd13ee1fa853b003a00bc09185370255131e232846d098e14fc26244eba30a0fd47e6844b9546264a224c6e9144d0e461c8862b122e0fac05880851cc50c1658f820c84c305b47c8425b84c20c1412d43eb9472028c0708a310c3e1d4451683e3944a105c2948a208723286431580e085ab03843158a4281c7038c524410986de04247ad412d8dae04b2159c6d90dfa289a147c32b05a9078e316822c819f0aec067413588ee2fac09a41c381ca2a7454a8743146104d623b846d24ce0fd417388c708ee11941fd802b08da04d40e18ecd052a0aca0e1c13505ce11dc23285d301460fd40e182951d7e078c331828f07220f3e15d88f887232a640708a31235a112a147c3f507ee3b2c23b801d004a11b414780e10c56187c3168675055e02bc704843111c90a3e23b846d055a0aec33a861f019d070e1fa88c708ee119433483f90cce1f4437e846d0a1e187c0e1413585ce028c1e783f508ee119446383fb005611b48a883f5041a0fdc7f2849708ee11942e98fbb0082198c2ed81350a5e04dc1478390826b07ec02083f507ee3f946cd8d9707d601fc78c806d017e40fc3c787870f8e) (ReplayFast.packedGroup 6 0x1ea064c70f0191078e16982f48027011400941db86460d9a040c0010101060695592fa82db158c8a74159862e147a095c0391f35038601d8a44819b2404064c0c90256028c07080cd019223f2095c0e1014603243a580a311f2033615d8526819305b429a80e106961b5c08d80cf019211541f483190796289c35e853f032503260b6853f02da14d4070811b019e03240ac85650326297c500862d0c3e14a42a189b1152229b4494832d030103260b6853501c21b5c06783cb00fa10e409580cd0d4203246ec81e3044607aa095c0e102da11dc232846d0256131415a82bb073214d40f580ce825703840b686d7019e01f421c81db042214d40738227055a07440b680e107961af41ce8dd90255089e36b807d08720b0c145822303a1084600e8025088907ae4df89c507fe26f20edc535019e18b415e81d191e623941ff88e882db03841a580a3023605b41e5824706b60742084c109149d03860ed80e10145076e07180cf014628c43a88a250a6a14a42a1853f143a288448b8a1907fe133c0998a290c5a187c1f5899b145a144411e885110ea184a095c535025507464e18751139505b654e875114fd046e051872902360e6c39f87391541046e39480a3023605b429a81d102b2076c4fe80cf0a5214fc2a18a69149224941ff832f150e18b430f89ad03022a3a0acc53505a605620edc0a30e7205b429a81d1019e27d4294853f0a86298c521891f020a0cbc316861f134e2a340c0c085082e06020e8ca5b0e72294a0b6c16d0e721cec539416d95321d1453d41598dae11dc23a801d005e150c3608a270e1a0f141c58dd9024a08e208dc0e3014628e439c8a3081c7028c07187290235048652d83ff150d038e05183d901c2056455480a307f60fe40b6862d0d7a187c4d690a5151e0484199823d14221b4c2948543059a0ed4534892502661f3c3e5825f0a7e038a0b6c159019e028c54381210a7e29241ff853514b50566051812102b214d40e880a30ea6033c082816c83a3028c3a983d907f60fe431686bd0c3e150c08d8a53134e247c5468529214a0ccc369823d14c628342678133059a0ed418888530a22105c16a4193949a2a2c1ff8a5e82db14fc521415981460f64070412b88ea11942c7410987fe29ba082ca8107fe294a072c54513d6041448c40cf8212062c072816d03a2033c051812b03d604d60ac83c68257039436b83fb07ea0fe423682e90aee03942a186bb0256064c084818b019e04d423a83f5005e1c9c3818187042225bc0ed42119eb606447a241eb83a2033c05181e982b228920edc18b005e11d40c183f50ae6076c11689e3020a244a095c19301ca04240c5801d005e04aa0c9c19301ca1b0416986d70212062c23a846507f600741fc802f09b608e462d812503cb150c2c4412b98fe04aa0e8c19301ca0fd423686bb04220aca0c9c109031603940b6c47508ca14cc2c6412183d61d4c3aa8a7281cb028c06780e501c1042e321806d1ebd041e23a802f030e14940c140e5819e028c083810b05a61b1c15980e5024205b43a18a9c82db0b4c36382b30212062c06780a308ca007451e8741144a05b40698517074e266c180833b0aee081c1138a1d145213a435584e682db00bc084818b08ea04d4114818707ea14ea090c1350452042406780a305a61b1c15980e514620b4c36382b3005e062c23a818708ca0fd400e874303ca28542bb8371024a0d0c0e882d30d8e0acc1d389d6821704240c5801d005e2a7c067816d13ce028c067810904ba062c1fa8193147a1d045128577143a042c0908f5b06ea07a4501425d831611d41fa82cb1aae06346b941938dfa1b640c5847508ca0fec1fa83f9005e136c51386c5143a162408590391eb6060c1ba8a61140505b6051875b0e861d640b6857714e505b6084818b014611d423283f50b1205b40c983e11eb5064e0c5847507ea00bc0c99039030629840ed822d13c6042c503422d86e209820edc9710216260a0b6c47508ca062c2c483fb07ea0fe401787230242064c36c9039214a136c0c18d73131205b4506419394be042c500412187f60fd41fc8d590459041e084818b019e028c1fd83f5003a0fe40178a3503b615dc52b810713f204ac1bd810b1ab2355c12e4107814604240678a3503b615dc52b818b026a11d41fd83f507f200bc1698229030e283c1b881210326248c0838d5904bb136c7ad41938d8e0b4c0c5846507f60fd41fc8343239a0bfc26d82971aea35640c98cf28243062c00e802f02420492114c6c70e060e4c393412186861b1c0c5847508ca0fd40178187141e0dc409081d1a1423e44426818f1d7d04861d389ce8213033c051810904c60484070857f03a2076e1c88a7683a3028c067810904c60484070857f0eb61d64539412183a2098c0848135014604842bf85b702b30f8c3ae874714fd048611481db040e098c08480cf014600c400e815903c608cc090861f0ea6132454689f5123e269c16a823d06560df4359808504b905660518263045207440ed810908ea119436082391722316c07f86170a5214fc147822702421d4c540891f14a6269c5318a430d5e0cd40428158851f274c3a989ca845309c40ed41d1851e098c0518109073e076c11481e302421d4c1b68207019e00c400e8ac30c3e132416a891f13ea269c5468085066a1acc0e8428f8c5a)) (q (ReplayFast.packedGroup 6 0x7440542e9803a1a22173c01d16450b5600e86fe85a7007465f42d1803a27a2167c01d20c50b2e00e847e8067007401942bd8b5e142c28982b5883e183c31c90f70ce90ace14f930107ca0f9c866826517b5025e1928097169d05562b6815507790ac60119202855b0074247880b231206d44ac429797061dea0f2c64303c90956823865c838710b487982270442070a128d0d508023332123c42d0c8601b424b83ef232e46d441a8833054224d4880881b0cae19642c892bd0bba178c431871109a9089e21683b121e5088e385836883d304541ff830c83cb1f2418641dfa21a101205ac67b0e2621f405a413b827613fa0e1c6a709fd064e36d8cd683074934044844d16dd05f62e18b24828b0abc2c4821b21c249f4856413f8762146c78e41359496144c2d6413180ce412c40d928714663c8a053c01d14b232fc327866f1e3a029c393412d83f6190c272922e812b190c0fd89350f861f6432d809504310366030849b00762e3423e84b7236a095412b8835106624d43ec904b01b204c41e0876903f6190c92786590cae1bcc35785df10c20fc43b184d72201036e030849b106620dc825894701b60364932917905460a8409887aa824b039c55b4123859e0b443b04121a1323ca2089c1af1f8a02dc2b38112823700f4203411783224bba089c01d01ea014c8e081830d72075423d813f028a45ac17d81228223045c0018110821300740d2856701ea250c35c89fb0922014c4f4858d0b4e11ec32f81d4820f007440587ee820b0ffc03740e5831e038e89f87e881ab01d412840cf88624202066c497164a4a0a012c6dd0be90076067801d004a038a051c497046e448c20e4031892e1a4425a402b807a044a012c2f5003b0b9c00e8025005604d4051402581460094015801d0a7e070a017c05b1abd00ae06681e9003b009421580cd08ca00c400e83f70db21bf415880d5021216e4015857f00fa034c08382d5046a0af422581011d6e3ad47428ea5037632b2015c1092072035436c86fd056200bc015836d020a29842bf902a8057042437e80d50db20ac4015811b020e039208dc57f021100ae051802b0dfa1b64158872700a2083436185b70cf62a0454a89f50bca2332084c1df014603541ca89ca820b0ddc4db40e586d60eb206ac02b004a03542db83ab0a7214fc17e40d5804a01f422c802f0db21bf415882ad003a028c06682bb01aa15040948a2708ca0fec1fc83f709b6029c2bf85c301ca041c3f78137020a19ec54141058b5628c2015c6d908ee11941fd802b08da01f48a840e592b6257c3ac89448193016c6c840258192009407289d2804b0424066847708da1aec01282b500fa0acc33b4025804a04240ef80a30afe04d2072c0cd0576038a058c0b1085a10cc73740b1852e405a012c07d0212046c35d86d707f60fe4352871d0212046c35d82b3019a11dc23690b5005e11d408d81090dae1aec1fd83f90d4a1c0c0c382b3025a028c09282cb003a009409a81210a8614d409180e5020a088c0be862d016105f623283f7109a34fc21684331c610416165817d020a1d1c0c9412d80fa0424096811a8243256c4a2874712c9046e08486d70242046c07183cb069601f421c83e88243049408482cb019a0fec1fc80c90236038c1e5834b07d20aec12383b302421afc8524125819a032409282e901c5049608482d30dae0fec00e83f9005e079426d8239044e04920f2c10908ea119429e81e48213042405180cd038607a623b846d216904260f481090c76033415e80e285ff0bfc217842d1ced0bfe738843320310746133863a82130bfc2bb80a3021207a416581050eb2074217fc10907b2035405141098db21bf415881e905960bfc08489f107fe27ac2bb830f01450ac61fd83f905610c3e4fa875713dd0bfe0f481d100fa0ab2084c6fd03d20b2c03e82ad020a05f41e580a30eae04242d280cd05b6153442c836d07420af422588cc83d307a407182f5819a0324174c2bb13a50b5636182b28597290c16582e9148e0334051875905a90ba61748a4d0192077c52442e98596290c06680a30e8e0b5615e8a1885970b2c0648a4885970b2c5238a43019a11dc23680a303be29343a390b51431077e35d81de85971b7c31d8a430146032439f8a49149a07a636181df80fa0aca0e8ca57148e0ffc54240cd814607a40e880cd11c223e41658759207223f4465854303be230a165c0a303a2238447c874712090ac616986c70d49098e36b854a83d307a405140d581aa289451a8757146107a613188f0826b04d40f4426383a223843ae88f883a30ac40e880a304c623c2158c0cf00fa033415886c5056624120e8c1d111d215dc06642b183a223a2156c6c505650a5e2178e74851f0f1413f4261861e420c39641d1819a0fec018801d07f2009401780a303a21b6437e826117c223e414787570d4a1aec47e4261819a074481c88cb248a23b409c83cb22c6164c37e86d904c20fec1fc828f0d4a1aec1d188fc851f01f406741d1819e028c26e847708da241414788f111f21cfc47e853f03a2187c338428f8146098e3a288f884c3233c26e847708da033c15886750c4618a40e840e381c6032451c411b8192046c554425d808a1f120acc31d02b104d62dc8134848f1af41ce422d807a1a3a113c6cd18b5084619e84e883d701f4463407b8952) (q (ReplayFast.packedGroup 6 0x3f2c10ec3951795070e6c58491016e158416985c30c9a193c33792270b1203147dd818b06fe3e1a045c0910062016c04581c30486016c018808b038647641308f29048a0a4410e8e1c848b476412286611c3909ae6638e3c84c300ec7948eef02a216f40ec4243a3b23f14794824305223c62121c4fd1536090a122cf190487331c77f41c38b86124405b82d30c9a12ac2b089db0c9e19bc06292271e3a23dc32891d902621c9c35d8e1d027f116413c927482630b4c31e8651095a019c09880f101de19ec6a0877f078e3e92098cf5b016a3dba045c03123b23c32018c491092e0fbc21680310116070487985b91026190c0e18827197206cc340408b885a00c40368bdd0922016c04581311eae0fac72880df01ba35dc5788f8d07e213fa098c1131f1a06ec1d18cac811710b424880b70ac20b4c25585c313b619343278b250cde20cc91380c50b1212ec0c580c706fe3e3a018c42d00b604fc01880490bca43cc1c0817b102619ec41b82370b7204c40458e7d01be35dc0a2c22109fd022e21680490bca05ec87988190f0a203c40d88170eda125c033924d1e463d9404580ef0daa04cc11e81571ac604b2098c491016e158416984ab13b618f4326864f0cde3c743878cb8806310b40188f130b7a413c41a8833106e204440d89470696386402580df233e04c2018c651092202dc02d856105a612ac2e189db0c9a193c33792271e3a1c9c36186bb0062386422c8244806310b401885c11e2d04fe21684fd11ee2a6c09880490bca0e040bd867b1e7d04c624b83ef1e263bec827855920e1024602d826d028a024409883cf04864764036813f202202b43ca87970f5e251c21380ef07c61984638413f9b8e011424880b705a6170c326864f0cde07ec06290af1f4504c605b82f5027e04c432391d904c202b43ca87af0cd62fac0138e2f084e38f2130d1d9016e0bd43358e66826300ec218806d17ba476421880b705ea01b424b8f6b23c605440778fa1171e1df40db81310fde47ca09fc06d23b23f2c7a980ad0f2e251c077866b1c950246036805b085a2f74130826b038201242dc85c1205210b424880b705a60db409f864d0c9e024433792270e4d09ae036842d17ba3f7c2b084ab0b862c9441982370b823f8a130c06d085a2f7405b826104d607042e080b705ea19ac73e426b816e0bd4036842d17ba19ac728426185ea01b42168bdd07d609840e085c11f01051613684fd00a606bc7e288f7028a0c4c5898c712132058c8bb80f31b8e27dc257802108b2496c290826b0a2e309c2a682f7063e189c1ea431391ee06bc02984fd00da10b45ee8b131cf63f7c0b180f30382116425785b90a4215220a2c8f709fa2a6c0e78fc5035e221407f898f052a0a44028814507c606ec0c88b6116ba2d6425e83e1111221120a2c295086201b40a28bdd1fbd09b6136831307520ed2189c26d06260ed405b864705ea0a5421f83a5004e443c7948a551dfd0c4e0d78053075e0ed2136c313085a0f041d6804904da3894025845901be09e48cf8d770b9e3c1c028835515f109b624880b705ea0a54335912904da388a1d6c32b0b8216f41d680b705ea3cfa1d6c3ad1ded0f0627e8885035e3f140a288f71f8a06bc02984fd0922016c1fa845902c645dc07983c113ee12bc01685210a2e15342c782f70dae1ba431686270bb242b21fac3af1c49051619585b90b82162c04884910b1249a402d81448627476478680b707ea098470c866b1e290986216849700ce0e842de83f7245205443bf877d2066204440d8967083a106c27090310626098443343f79eb20bd47ab43f59f8a0a5478a43f183160dfa1f5c04700da10b491481510efe1df48198209102217a493843e3a3b23e8a1e7d1d91ed9090e8ec8fcc838310b40368bdd009232b411b80a3038220d441988112096206c201840520ae4af42f082430e5a230430843c78f0203821e0c1af11a50ed68ec8f2a875b01242168067245205443bf81d90f0220442dc85bd12ce3cf426e9227018a01440708f06875319ac8878e1c874f1e0408843a5a21e3bba195c03b00ce10c424b81d9014608dc0a88835106620dc19588111036251c0bd8967247e49321d1c5c10b7a3f821d0c0670862125c01e82370146076441a883302a2204440d8967080a173420d439f8cf63af21cec45d20ad0e6e33d8e928733190c897433f8cf6384a17cc33f05f105265ed91d304ce146407c8148872b19ec7e74391930a2f6a1c5c63b0a8622420d3c0df0522069c2cb4381892e10b4844437b801a05ba1bbc6d30daa10621bac67b1cd506860d0837181ea1ae4168436d895649a44ed436b886201b45ee803b092e0fbc41988372096206c091894720ae01a459a8f23249a4994369824304ae1fe443c88550a190d9e0a8889286b719143fb434b885a019c01e81d91e46022c44584048687242c0f08098867b207c7fd432f803217da18bc459062e017c036925b1d010c5e41a88331022206c202884b08390b5625582d5062d0cae01e8067085a125c41a8833106e204440d894712ce10149268f652452179c964431d8c2a192218bc4ab24ce4194165431186a20e02187c2bb22510bf6742806d17ba30242558eb883a3191c25584f3114219d439787330c2a1f4435286e903a10bee2558497017e25e43c385b91929007600e918885eb) (ReplayFast.packedGroup 6 0x13ba053c267065d00c625683230922029c0f582fd00aa0a34183884d175e037c0c58031085610c4216826b1c7a38bc61580ed1cd2095409b40a7a2220bf2018c323092200c405380b505fa0c1c06f8ee91c2e03c433d8f08816b029c17e80ef177600c419180b501e20fac33d91d91f4902d67a18643016a3d3a077c2fd00da029c0188491060e037c5ee8e431776124418380df1c76015402d80b7196a03bc1d08e3c81df32cc65784f5048d029e01880a705fa0a6478340a781de00c417e8123007205444498491060e2eec02d80b70532360c0538fb482470c8c1d18f4c81df00c424882fd060e037c14c8e448063070401882fd1776048c09d80f101de25d209dc32317763bb432180b51df1048e0e082fd17761fa48258833097604fc0f340ef8322019c24b83ef01da03bc0d380390efe1df409187630f02206c095924d1e460b8c36a84cf04821744308887110c215742304031882a00c424881c102760bf418380df0646385470d8ca7195606e44544031977600c20dcc3550c86063441a88330fb233446318287037a06e411f80050fc60b7c3d6413b80b607042488323017612b420a806d0fd206ec5ee87950f5e00d45dd884d060e062c06f826d01da05d416681df026f124418380df1776105409f8e57026e330409d41df83761fa43ca87af122a156c2ae8797103e16443698811008e101485785dd0482077a1cac64d0cdd0e06169864d09b1070624880bb082a00d402a81c11fda037c86e8381072a38940d38603220d0e568f183948383105405d80351776016c2488323016e0c1c06f81c107463bdc6a28e2514aa029c79e41c18922105405d8035060e037c426818b17761fa40dd87950f2e1ebc40889470746014459c8415017600d410383231eda070471b43a3882a02ec14c80348743180c4c38412873f19bc78e439587fa31c21c0c3fd06460f3a1bfc76b08be2e221bac045067d0dae02291ec86871894841850c867f065407681fb06aa1d943d88a6484ab01b412a432b851a3f12191c1af092202ec20a884d00690c7e0458794862f18f4169431383760d540c8817885fb105401842ef85de48220a2c1451e25073625581cc84db09b470a41a780ce00e40a881a701dd09b6714837f1c5909ae21684311c39098636c8021219a1ccc1e892d31d5907061d0803d12ce0d0c35a81c081f71c041de836101f647a43034251885a125c01e80db096a0ec41a189670bc617a412840b388b202ca051c04700da2f7424b91b5096e492c4c082a1106617a42ee904b1036028c308806910ee4af2128c77d0381090e8668bda83b307dc01941cd8ad6193c16541a78f42435a098c27104a1028601e817a81230c9c19181cd13c100d60188091014204c401880a1034e070c24484f9213211346b7840d006a07647078dff00da0cfc5e541d9a46210c424b81d9096a05441b58e8083873b3c5538e8904d62f2a0d3c0310142016c2b084ab0b86276c0d381c3091213e42268895081a17fc00c8017044d070e5538e0903863a242e1849700b6090c2348261106612e4135c67b1da5098674484ab0ac20916825881b23f2415c0db829f21e1090e2b084ab0b86276c328849704f23b4c33d812f097230fc1698833053a193482584d903561fa475341a78ac212ac2e189db00b612b403f843101ce069c24484f9089a225420688e30bfe0064113c56912d1069e2188e8906d612ec7694131873e069a048c0a10122125c02d81311a1a3b44748848909f242642268d6f112a38442068ea10be217fc218803b003205445c78893036e3b8c2e18f1d17ce2262098c131044e191c7a58ed31d9e17040e280ad0f3228241218e09048a2fac75f424587c207c40c8819b1d4e452474c424380da10c45ee422785ea123c7a585c31da61704097813d11de0ae48d8409181223aea050c0a1048616f42e08ebd1dca089c7494243885a08dc41a88331022206c8798e8500da2f7465692bd1d7206dc2858561095607862e185ae814310b41218049014216e42e085bd1dca15842558e9306822c9420284030efa176c2f384dd0382384c773848f05ea0074342912918ca3ac4392845903ce0d5450241c18b7a10b41f5917903c2053c8fc91af0ff502861218049085a125c11b81c1065620d44018811080a176c6ff8e91091e191c22c86631d261c3c3928e8707c209e431d8317235a066c17080a117e9090e2168ebb0c8e3af42e0823705fa20ca0e1c5c11da5069e7598489213235bc70280f11d2904c67a58e8881233d2c759408b8f5e1f640bc403180b60244018808b038604c403691d9048609141358261179619ec0d38e6a84c306a48ec849104c2399a135c06d08620dac5ee84bb20250916045805b012200c40e181310486044c2b381a923b201b4248824504c2399c1ba8bca84c3037c578424580da125c218836b17ba12d47b584ff0b720f7c0a8819b05c216243bf84dd074d090e8ec824300da125c1f78245015a2f2c3ca867b256e3e92122cf6b02e23e82121cfc5052206bc02991d904860914733826b1cad091627e845902c603cc4fb84af0a4246b42a6424380da10c45ee8fa109fe04fe0c8837e8263124405b82d30c9a12ac2b085c313b6193c3378f1d018a489c47b806d0ca2125c1f791d902621c9c35d813f1c5e05c471e41c380da00c402d91d90386))))) (q (q (q (ReplayFast.packedGroup 6 0xacc0a4c035092e22ac82b8005222504fe01282f3029102b6012826f015a11441458603152627040a58b1d05b6013c11881f718ee181c96c84110d9a13742ce8155013e029401a849720b2030407183510f0e1e2c82d904b0f4620d48fc8111034e06dc9698f4e815b0554012828b006a02946988651092e030407187870f1a416c8258a09106a415c8fc80ad034e0a7c0db8f6f1f4a0c8c01f8459027e0bec25881ab16f50556012828b04de029401a849702921144301841115262c7426e89c105b6052c060878b20b61e8c41a8111034e3be20a4c035014a34c4777899d0263416c41a8035014a34c424b82de81e306740c7818b02c603c46d991491f2103c62278501137204c44c88225065d029601a8025006209642ca8149014a03c413785070036067402840f184de016c0ce8051051603c41028b66814b052401a82590b2a00c484c80a4829342640a4401b8516006a0a4c259006a165479581490fce06dc0dd89fb1f45052684c8025006a016c12c859504de013c24b8f2b1b8e3db403685eb007e26748089137231a1e1c3c68561095606dc7d1904b1412415c80a829f0b82170c22c89ff112204fc3838189004200b41c8413f84de4c041ec815503ea052c19741318a02058c09340f19b8e02940c782bd1f45033e6d98024819b123c88440a3855e0aec62b8523191500d610e8259006210540668035085a070c7684035819a096401880cf00da09b45ee8d091a0a3b3c0518e9f006a009424b84b7048e20d427f88110261028e0368bdd006200d405140cf80623a2411e80cf0cf60702067c497047a12dc41a8811126a009401880cf02623a4c5fe8e86819f00c40669231004a09c411e8497096e20cc40d8377106e251c41a8811004a081c01883ef0696033c22c8cdd1d1e3a04600826b2202011c923825b0aaa05ec27087cb0bba223a067c4b7106a383c7008ca1008e491c135817b09c2137c2ee888f0f96226c12d8c031802150429f8b2d0422301a066c259004a00c42b084ab01e20334218842d019e3b446788ced04ea170c769867b004a081c24b81a70b8220ec4198c0310ae412c12d905723f201a43e582a30542148c0db87cf0b660cec394875e819b03c4255856104b2016c0128207006212b40be8149019a19ec7698d131a2a343c1a0813104a23504709813f1d6227ec07a81a5039607240b08927057d052612c84ab01e205f42b0859300b6009401880cd0cf63a8c7698d151a1e0fac02381df068229641388e13080a3ac42e18459009e176c31d86350dd21bb4307861b0b2220843ce91f9036e16cc44882610291033625580cd01e105f62b080311da23b9c2e0823702fa20ca078c03101e210b474440f1847a00c40788e89073600c40128643092e12dc41a8935102204c474386590e263a4a098c1b1026103c611e80311d02170c1cd803101e237fc22c8c970b823a4a15fc161219a099419442bd81ee463c5359256847b096411e426d97ba3b8a066c5610b86033200dcb6703620bc400d426b8aae0d6a12cd17b004908f60188e90819f12b420a80ce843b303c012415785ea04f478e413387b20afa044c253025d00d633d8ee4804b105401a8595004a08741358b9b011221ec7a58f58811309ac01b80670862009424b89e50f0e1e2c136881b128e164c3c1924d011227340998157047a09641a187ca84db10c424b905b106a069c8278fe084d7009410e826b1e964264729426b892e426443d8e2b133a416c41a81a71ca9087610e869b1e19087672582791e1a08747e6826b1f9608fc7e7426b80da02b42f587951ea61ebc8a48f87031e2e948c6421d9c9609e410e8fcb0ac2170c13589f3133a3eec7a989c909fa129a135c49720b620d40d38fce843b3c34036821c830738ac4ca8f5882432a5c0284025808202fc3c3904b004a123c7a581210d36463405691f9036e060c733801d1c79060e7a5848f04f211643238beb0306007417a812f1f49060e02080bf0f1a28248098fa109fe17042b389fb033a0f847b581f505c2052c5fb832f176504860128f4b0082125c090826b060d04867a582790306048411f8f2c8307116413c8f4b008202fc3c68a090f1e201c2de864717d63cb478c819d07c207c40fa81b7037e052c77f832f0ace27ec0c483111ddd009602080bf20b620d43c3904b00b600c424b826d0912426444a84f910f611342f8840d0032009434d80ad23f206dc17e85610b863c742b485b11426123426d870304fd0096226848909f2103400b8019112a17fc84c8041017e416c41a805b092e0af44bc904f0b7200940c182271c45060e3c589470f0e206c0338182857b10c415e42fd9cf6069c73e42bd808202fc84c905b106a125c71381a71c4909b602080bf0f0e412c02d82fd00da1a6c056905723f20a7c0db83a304da116415e43a3808202fc3c3904b23f206dc82b829f015a1a6c036905b106a125c21582bd1cd20e860d38e6a857b416c41a87871036125c13c84d3064615842e184ab05790c8e80881a720250c1e09d897885fb010405f905b106a125c79582df834e3cb2166c2e1033e0442136c041092e21a44bc87872096206c17d91f9257a16647334241a5d23bfa11fc12f05e907060188e92837b14642a441a78cf62aea09dc5c11e5904de07490bc8247183c33840ef8ea607d205ac67b0b76) (ReplayFast.packedGroup 6 0x153a01ac003006a3f4433589950006400c76a8f2f0092191c05f878f0f0e1db482480cf202e123c1678fa706262fac10640cf800602fc3c68a09038a0b94106819d0062406a01ac66b000600d478780030c8e2fac75a89951f8e3ef48bf878f0f0e1e343b6904914120c4c7c480b9033a033c17a8fd2819f07140188fd6806b000c067864717d609e401a8f31047e3cd201ace8b1e362654792917f0f0e41249538f0122923a2c4ca8f2522fe1e1c8248f1b254e3c040ce810104f21e2c3d1878f0f8e0104697845900b6191c77882e1061a176c1ff863b022a123c2b380351e6a46b40748663061e0f844a1858318b9033e3238beb04f21164001899501e2033c0c5819d0332234c7ae40cf932a116413c865101e2123c3238107059e0bd48469093025e2ea40da80cf1279041e24d8041017e1e1c82580690f1a2824417878f0f8e09e422c8139029213bc4bc8137020e36846ce8fe509fe3d740e28d0b14ce054c93b81f100d60edc3a387f90b4632042d041498b8216f480f4139a4b6452402f91eb0c0a3ea209bc49b008225e405f878d14121e3c3e3810707c247540fa81b7037607140a58fa91ee60cbc2b382e103120d445fb4107808213bc804867d203e3ddc06781fb110e07146858a6702a6084c364806b18f903c67658ec11db604bc17a8ed701e2062c0cd88d31d3503c60e285c10092126c01887b90f6e28243c087c3209622fc41c86051d5212d400491491d360b840f440cf99323dda061c49909363cc2052c48f02ad011602281fb06aa0cfc076837e806b159c13c84590fea2ac40b3815f124e0b1416b8c3d051e0fa2001c0030532009432380351e222fac012820d000619ac0f58e2100ce443c793804909260a548d880b722521b0c32385ef05aa3cdc1f78fc5004e3bcc7818559067d00d63238beb004a0834036800309260a548d880b722521b0c0f586470bde0b54887866b1f8a009c01a87950f2e1e043d7894709960294914842f01e203847cf40a59ef24a9c7a44003a2f6000a00ec2ed069d000e3238beb004a123c001801d1d1a01b432380b905a63b741068605038a1e645048ee10b7e0f8401881f30316066c0a58e9d06ca27ec23d915f13ed00c62df91ba803b000c012820d003a3c447a5819d0082030c3c788070f8e123c01286471e4e04042178e211e7645241f08ef305c2070c186401d804a08340ce806d000602e4323848f0ace0b2c24a8651003a484c2fd857d00621e1c825881b23f2415c0db829f00e210ac20e860f0ce6041c8f881890b06006424540718ace103c20580190b06250a00ec06d091e000c32380b905a6009410680cf0f1e1e1c3e388072096206c8fc9057029206dc0218071020210bc4fd8179014a06dc14f80b90c8e123c2b382cb092a00941f7801d026e0b840c48351020e2fdc1c386730e1e183c331841f0bb61b5409c8523042905e63028f78819f1944018921302f9000e012820d00063aac7c580410c8e2a2406187871e06206c825849d00da00d48fc9057095615840db829f0cea183c20f850b03c1000e0678003004a08340bc8e8d06aa2a240dd831f0fd105e690986470ac212ac9338025041a07ac0cb817d0f1e1e1c3b69049168a3c9c1aa92e102f2040421785c3053e06dc2158e21191207420bed17f018601047e440cf8c8e123c00182d30ac200941068651151206d415688c5044a19fc073893d110e01fc13c86c91262096c170820f1d3a46347794031a2fe030c83b894f008200fc0c1400382fa00941068a892426000c76e8e8d00624a9a001c025041a000c79b81db1e4d000e0128003019e3f620f5c05d03d505f6012820d02fa009410683ef00da08c40368025041a0fbc0cb80031fb22ffc7bc400384aa22fc001890682fb3a3479b8ef30ab205f2118ceb71dba3a742ac8374844b123c18086cd0e3e163a10ec0e9243d084614d843e83bf11bc16c867681a3123c33180d10b0d00762478f1100da46347c59149003a3d542f58fd883b72bd447d92a683870e242ed913a82fb0d5480041498c0a402a09dc4df09c22182098c26717b5029e91080a7031103c6012910f1f91033e020918c815b06ec94840a58bd639d201ac06d004a18143f48fae80631ecc3cc87e8804b0094607803500621a6c0188431092e02b482d8835096a029409d40ad8062279401a40a5806a1e24018c0a5015a096473480311cae03c424b83a0806302b405282591cd2033c0128031095a190c0a4829f051609c407382c281e3033c05680a5006a20d4419905b2096267450b91f91c5e46cc71e40e3a0b620d41d040cf814a3874056c0350f9a00d42168a7d014b00940569215015a00d40528d31004a03c40568035014a34c424b9149019e05f40718fa4819f033c01a80a51a623c6409889f2838312ac0ed417da18a069a067c0cf015904fe26d86a506520d7c1d940ad804a0bcc09f8035015a267424b80a520b620d40d3819900da00fc89b81b7231a17ac04f8d31004a09bc32883ef08b207042ce8fa50ace29640be86e90c75070613785f30c0211644ce905b106a1e1c04f86510c861fc42a992ab02fb0c8c2e1817b895616bc2d9851314e902b60568035014a34c424b8f5b13e6416c41a81a71edd02b601282f3015905563ca91f8815b00d40528d31015a06646ac813f004a027c137804f0c86)) (q (ReplayFast.packedGroup 6 0x221402981af1f8a11ac15c82af13aa064c33984790c9e11cc17b85b701ad088e1118709097d089e0308213832206ec1a391ea83db3e1c7a98a551f9505d647b8f6702a206ec8f08e61031a03b43ca879909ba1e043d78a09244e04ac0ba81ed06de3f9201dc03b00723d4a099c1cd13b6005e27c848909e22fe4246400f82660094256800303d6005c0078f25200e279424d811da0b620d40d39008801f0474256800304b243fc0078fa2823b12b4073811d04b243fc796867b0425047625680e7006e018412c90ff015a084c118867b031e3e9200bc133095a07ac08e82a3004a34bc25680031e6613e4244889510f611342ff8ef1081a267400c801720b6089c41a82ad8186069c79a42a3804a12b400180610546378c27c8489112a21ec22685ff1eea10342f58019002e089c80e42a3893613e42448025112a11342ff840d13ca006400b878720b6412c41a888d21f6069c14f8193203e089e27c822682d706ec65e413382663a2425681eb004a3b2c25484ad00063b4412c861921fe110475384211d9e3b4c2ac850b038e19ec0b54133895a000c131825701ce0094745806102663b5c5e5829b8cf63b6a099c4f90936009424485610b863c74509870f031621ec74d829b007205441d58edb0b8204cc0d3429b804a3a6c7608895181e176c0f28eb48533170c5d04257804a3b62096c25702590236076819505c2023214ac67b1ce508460e28210851f017c2bd4281895a000a13ac28b0f7909b60d38eda826701844198837107a412c4a387bf250e021c0fa829f0265098e25681eb023b12a421b84c30c3204741ea807684c3000c79941a18ada068212cd0ff095203ac22084c284a30a444b540eb8c3212a4834807700420aa406483d50ce611e407540cb895241a422080150986034c12880ca84ab19ec804425188d20522007c00f202109261388138848f0bc42cf8b070d722d3c1408328814f1c1c053424185c2067c086423f804a3ad211ec49b09323a3a11bc025200d083e8eb820e8463126c89b4225804a3b6a079c1a501e5087e0ce8fe483d306ac2b381e8843b3f940c88f9c8427073c0568ada842306fc70b420f804a3a2a0f4c9fb0d720a248fa40f3a0f61ae407981d483c7009476541e1833614b20efc7d903f60dac10e924e805319d401490c882fb110430c88410c62094c2ed817c83b70dec54b41158d161f5408a41d7838a43ec761803082db02dc24782110e4a06cc14d847102da0ba433240d181a2067447541d1906612ca0bbc17713c9070e28a842081131c24044418388f2077a050c433014105063518140830311041e1417d88660c6a01ac64f0069030e24b80c282f313f496f41598956078a0abc26309ed054e36a882c8293110457941418d3217f209cc441030104de321856e822b0ce463e41078186405c24f8f2e819f01846854003a2f6000a064c7ef079a19ca04bc09723a502b60568f2903763e82056c1c5037e3bfa00fc07b003d02263838c6f169500d62b5929c80530f5c1e98676803f452c0a08a5c8007191c00f8211006a083400180291e5e007c05b82f5202e124c14a91b1004e07145a68fa700e3073c77e4035803e00a401a800300e2387c05b82f51cde191c1088493004e0a5404491b080e3000c014801f0c8e084405b82f5004e0a548878fc5029201c405681c516be3d9c52a8f9c815b3bc452a8f0080e301c47b98fa9043e3cc2014c01f016e0bd401440a5a09e4a049534089839e071471f8e59169a3bf2038cf311f522d6c8024029892645bc25486470c322c0a00fc01f0052364c0018fd1019245341548076803f000c014801f1daa00d40388f4b200501c60018e6d1e5e45fc3c3901b209602b487d9016803f007c0148cff0952191c30c83d524ce01da00fc01f005200d48a6829f0f8201c421581011cca0924793407183d612a4323861907aa499c13d9263028240bc57989ae803f12a430c850f196e298432383d50f82453401481eb05ce01c400f82af04f6236c2158101060900a601a8003005204dc75a8e4d117a3d2c7e340718c3212a4287864707aa0b9c00f842924ce123c89491b10e32033c8b14029806a000c04480291c16000c01a848f0c8e0b9472c88690f1a2824052842b020e398c2be85fb24261c7c38c8071081638c418083691c7e12142c18afa820f000c01a82e51cb2387c73980ad1cde03460e2819d006102b632382f50ac2170c09e80d0814b04047a58e628053022402d8035014a37fc25486470c3219c41ea82e7003e10a40eb80290eee32dc70182e5022a31cc70781c712e502962548089006a191c02086190a1e0f54173801f04f610ac8a6829f0f8232dc1728101020e38f2044c003014a04dc0448433027102260018e8b011202b209ccf4b1d9502b676b806117b90226001848f0c8e0bd41678ea91db63a2c01d8089093602b209bc6190952143c32383d505ce007c83440a5826e02947a58003117a109479240a5826e22f47a5914300b6000c32390051b7a3c94255888d053e402433a88a1014a1854397866e826f32dc01d82e5117a45343e0829f13ca1e1c825888d04823c6208ac4a90c8e499c8a686190552143c0ac84290e5e40bc493851d0fa218cc18e86ea820f4ba472b40f1a1fe3ca2067c51d0fa101de8348079028240bc3768840806b475c01a404980ee) (q (ReplayFast.packedGroup 6 0x35c1cc8e2c801312b4001802507da002471f8e711fea47fc7374009895a000c0048e431c2e3914834805f0496391a004c1cf095a000c24880b70322023c24d81bb0446035c04c83550c86002204cc4ad00060fb466a8e7b1c6e0d548978acf0c7a0522047c4ad00060fb47128e23093247fa005c0070076124405b8025001603c472c400b816e1244169863d095a000c0058e171c8a126c72381a70cf604b2005c0b709220b4c31e80250322002c70f808b893601c61aa8008801702dc24880f0801306ec045879523d6002c0048903050d00ee0038001007601c471d8e071c3632a427f4071895a000c1f680711c06383c708823d23fd01c603892490f1e1e1c3b6808f1c86385c0688e46811f412495383131c4500ee2568003004a001c0478e3f1c16387c72c803b032e126c0dd809d0195023e2568003000e0004050808f0131028625680030142380c7088dff093615c410940a1811e040204cc24f1c0d023e21584ec80e3065c204406596f212c45bd4063838e23d2015c6db0d1a1a5c36b860d0c65003e0ce8f5c800f0a0400780db000e000401e8433095a07ac012806305220a3403880a1209e20d441b87811022251c20184dd0d6a0264015815114aa48a4047800900ca031a04cc02501ae0262031c001000e036c0078025092200f421983ed1f8a02d402a8bbb109a2ebc0c580a502a2036424c80a1209e16f452a8835106e20f47838d1d1a32204413589470f7e17742019229011e07d40f7813b00ca018c19983b90ed103662198f3109fe3c141aa84411666305c5a58321062a05a2052c4331dea3bb40528ee8816b3f140128491007a10cc05a815101b202848278a55106a20dc3c08811128e100c914808f09ba1ad4004806504a6031c23581b30032038c7998f151e0e159c764818708820e4c15540e3895a07ac2f28efb04b23c3a06ccd391a7a3cf40718f12818f031c2f28120818f031c77d8f0f10de066c0d480c508820d8c5d340b59dee3bd406c8eea80e3051479e402b816a3bda007c281004a018406d8007000210cc25681eb17ba00ac146817d0226003c06b901c801f00ac146817d05220184012849b095a07ac00780d702e900ae030843317ba3f140be8055175e01c40a891e300563ed433d8fb680e301842198bdd004a12b40f580711ee505f6030843317ba00f40be815107be478c104877f0b72204420184dd018a3ed40078f8c82fb01842198bdd1efe003c7ab40db895a000c06d8001000e10cc0be8291051a00940c0809981323cca0bec0db095a07ac00080070ac2124405b84331f8a170c01284ab0596276c0e6864d0cde489c08c80f102fa09846968d291e023c6c0dc835282fb03c477840db895a000c01284ad03d600040038561092202dc219817d0522170c47b84ab13b6046406d417d8002001c01284ad03d6158424880b708663f142e184ab039a0b4c4ed864d023219bc91380db81e205f406d8f7482fb0094030849b02fa3d1c1098f5c82fb0094219815123c600ac33d8fac82eb3ef41098f8881e3170c2b090e31b4a334c14c40dba3c63eaa003c0010866040406d8001095a07ac003817501e23a3a096c71310f903c621983ed004a3a2c32182591d063a4c1c1867b03a1001e140802501b6000401e843301e2095c67c8cf51dae3b6c33d80070965036e00084330202036c096817585023a42096c0db000212b40f5800300e2095a06dc0011a92009406d90ff1d15038e21985e50fbe1f5c819881707b608ec031876d0259036e000803d004a352421980e3040e03c467c8cf501b612ec76d40f1895a07ac038800081c700946a484ad03d6003c0388eb481b3179405040b59dd6088477640999e1e088478d408983d60922038c619095211040be84c303861ba495c8076801f126c21985e50fbe02644078813209620dc87c400781b2036a002c1fb226245fa000c00f01e2387400084ad03d6009473184a9000a399c0e280071c9601541468bbb175e395c04480711c79001e70e8005095a000c73480251cc6035c717849b04b2387473381c50c8638f40e78cc7225e094472b4005804a43fc7314001801e03c400080251cc50006078800f1c12387424d84ad000639a40008e2f01c62672000c0f1001e12b40018e690c86387424d90ff1cce07143cd876d016a00140008007050e3d7c1a891c31c7902d625680031cd202d473540f1a3b2003c13184ad000600ec0128e0b1c3e126c012887b1c62267482d88350197069c739403b804a39c2007c4ad03d6003c001803b23b208dc06580251e4a3d9c0308dbd01e23e7408c900504aa2f2a08cc491016e0b4c0e685c30c9a19bc06240f1893629540ba90048197014c248846b035e21340128f2502123f9424d806104263e7201dc4ad001e07ac131803b095a000c795861901ae3db406582591f45032e8f18a5508562e8a01dc00f095a07ac131800301ae00ec12c8eef1dfe2954078403b895a07ac007826304b200ec056c2910366032a01dc4ad0006035c01d8f911e8a066c0c08fa103ae3e9201dc4ad0006035c30c84a9046210ac2618181038601dc05681cf07aa292c37488410c62180424d902d0f2a018401d81ed023225ac15c88c8846312b400180d7049208c48f18f52846300ec030849b0882060405681cf205a25fc08c879481af186424884a9016e) (ReplayFast.packedGroup 6 0x378c6ee806f0086016c2e18561204217044b184ab00e206dc0dd8c8911223eac0d5902b013201945608019005a04c4157898480e3170424d8069000201fc93b81f1053e0f64291875305822da41d58c0480df0004012800f06b200048eb849b0012003c028819d24921e1c8258001020210ac012827900de3dd4848805f23d645247d5406f801e0024028802500de4074068902080df003c0128fd500a20b8407f80bb0b86408414e85c107c230a417c8c10807700ec00080b5011d01260378256807701c400080250076023c06f8049011501c60078051000200241f680711e2a3a4402580df233e3c1c022805f11cd01c60078051011e01c400080df009600948cf8147085600241f6800f00023f547d58279008a017c0574071801e014400080df009602dc0078491233e01c48fd8443039e05ac5694071804a126c0cd800f1f56451c03883172039023e000800f23ae095a045c00f00023a8402580df028d00ee000800f04ae46f47ba402785c2010c088810d07fe003412e40098012003c000802523ae401a007c02700760004007808b23ae009402180bf0f1e416c4408835055a009479a867b0b8242143898f1b0b864bc2045c00123ae009c012803b001e3c3c2f28f3510d2416c41a878f110219ec0a681a6807700ec037d1d7000100ee007802500123c92007c00123ae022c000809f004e009424d826f0076023c037842b22fe1e1c82d904b106a069c007828b203e0714685927700be0a7c4d092ab26020f9404b400f804a126c8bf905b106a069c000878d1412407c0e285bd1a16017c96e89a1029607bc533800e811f00041378027004a126c00490051b7a07143cd876d01420a7c22c809d011d028609b80a50f0d023e2de81c5004a002400080a1043e27cc3c3878d2096282430281ef00be052c8ce403b8002022c137809f004e126c01d804300de10ac955864311560a7c047809da602001c1f2919d04ca474a047c49b22fe416c41a81a7004a0004021864311560a843c383ed2076079c0ce80711f5a154c6f48de500de10ac13792ab0b26013c8a48f77011e176c31a863b0c3608e459e892d17b6072c1c5408f8c8645fc3c788810f1603f432d84d109c21bc441488731056184c06b403b804e009400490090cf6170401d84ef210a00fc38787130b863d9c0bc8fe48117009c012849b011645fc82d8835034e3f5c8bf85e50f1e1db43e388810086000403f86430cb60014150808e8117009c012849b00123f1c08e8868804f000404e8b0500020274025846b0146027404580270002037c025814701ba009478d8f0f198e3c02013c00101be012c0a380c300123ca47898f3121e610b44098837004e3cfa045c09d01162c14000408b8146000404e80df009609e404585bd08b21fd4057814b00be3e54649408b81160fb400080df0096051c061809f04f200947e98ddb08b20efc05980af15623dcc154805f058a05c41e483c5030606247d4408b8002037c02581470c86009400080df0096002423580dd043a022a04ec00101b60274063820e8197001c16340c78002031c8eb802519f60a6c0e285bd0002027c13c8bcb168e017c41e89a10f7e052c0af816703e6249c1ec9300818f00048eb80c70cf60892063c025038a16f40008bcb168e017c41e92dd13421efc0a581ef23ae031a04ec00123ae032c04e40db8146000401291d71dad03660d1824680c71564031409d8002475c04e40d784020fca063cec103363a6a051c4ab00b6158400080a30096037c06e80910002158413c85c301ad022e01280091fca3c940458f9c814700048fd8001018e09bc03f85c3004a33d467c8e8b09363b6c33d81a70b8220cc6018b0f209601a40518c3e81af02cc15487791121031e00091fb018e032e11f85e5004a032c14d905c81970094745849b110220ec13640c7800247ec04e40b5809611aa056c05f16150296825906f1f7e4a1a050c009004a3f9204ec00903c5023e0fd898b249e08641968cbb173900ee24d888311021e4441d879b0182077425c4009a1320002003c3e7262500060008009000e0284012803b013a39bc0478bbb1c9a179432182951435027600380250076332425681eb0012170c04780b7092206cc1c0408f807612b4003809d00120284012808f0936382c02180bf20b64c1441a81a6811f04047058291177606cc047403b895a07ac01d8008814312b40f58009000e0a040128e71007702b401d409d800e0a04004809d05222eec23581b31c3200540128e251c3e36a458b409d800e00ec0128e1e8133008402f9187077900ee004800700020fb425681eb21fe0a0401d8ca51c22383c6ff864320d203ac02f8f5f1c0500ee14084ad01ce00ec080842b013216f425484c307da09ec30c80eb167e017c0e7821100ee142c56d8ad707ca0f542948ad10c7a2b7442e87591a163c2204cc42b0952130c73d8e2301d6390c0e78e7d037619ec56d408f962e393201dc49b0932388a013c5c125ed00260038001004a002404c84910352213401d8e591c9a04240138e311ce2179404781e50f8e1c3c40b92c1242d02660128007095a000c01d8e0b1cb239c44f9905b106a387c24d80ca811f1794186403b895a00240f582588017159c0d2837080130094003800107da12b40f5803b0006002c0048e3b1c36396427f80510936)))) (q (q (ReplayFast.packedGroup 6 0x75407e403183d600c409d8137016e037c582849101ba35dc04e811d041a17941aa8251144606540e6870f0c9a0e7a018c063006209e4015804a8113186c06a404b88b209e401881eb011215842e180a1016e012c248819508d604d40e6864d21660e7a050c5c30ac212ac0f583ed013202bc2f2849d00da0e740b8829f03ca078c05081b70b5e142c28980b3103a0ad2059c1fb0bca011c1f687c310220dac10c810323f90286321806d23f2050c3ca818b03bd022622c8279006207ac04480a10096037c23580dd0166083414b81cf05520b141e582310ce62b1c5668ad91596187c17082e30d5a2b72050c08907da08241078099015e067c0368605038a1e543cc89350f021f0c4088a090fbe47f427084df01260834170816f03b6032c10a81fd03f2190408a4093833e1ebc21381e50356077a044c5e50132030c05180a10096037c036860508d603743fa8799041a03ec0a58a0907c24a82018c04703d6013c1378b05011e02bc24e806d14b2022401884ab0ac2170c09a85db0c0205ec0db91f90f2a1e5c408881f080e1374049850b0a26047c20f8a4b0245024e027826f026a12ac22c85470b5a1524376861f0e66057c04991d3124e41fa0bdc5c30ac205ea0a1d1f90f2a1e6449a8a090cae4b6c32d41358956116431a863b0c361bb4374824305521ccc09a867680632c1422c8a5900da1274321808f04de07ac1f6819f0c0a3d7c3cb81e5103e159c12585db0c6a18ec0f1860f0dd2107c28582830d4a292c018818b0336083464184db06c2050c38640318b7e01b4302879914120714018820d05160922125cb0500da18143cc8a090f2a204449a81c50c86011c0658406849301b430287991412071413781eb049607c40a583d9233a4c04011807305d6249a065c6570cb6078c2df8753251502265828459011e09bc02781eb0166415455882a901960b1410683c9078a066c13f902b16ae0792031d2a50112475c09f809f0442087c0c181cb21fe03ac0c380e3093e018a044c0890592064c1244195816e1244169401186aa156424f80ed032a247423087b50022440a123cb2508f22bf20eac0450419049e05c85670595002e0938483094a002a054c173081202a47214127894a159c6b4812703aa091a0d0c491016e470c0898a9b034215b41b0847281cb0484072817484af0d5410642298462073c55641d58b8a276a0adc187013e331c07141278906129405c8567034a03d44fd91c30d720b440ea836105120c9c23981270452483a024c2130419006e0d8801b05e20a2c3de85090b3e2d3c0ad804881970a2c0654255894a10f41844251834e027408e8cc70289091e2e28483094a02e4123424f86a22fec04c424ba0f247e20d0c4ab0341091e0e68567017211cc538424191fe116c89b423f93be0302118c1bb0461064e03e8cc28053064c01440eba1fe03aa08ccd8d023105b6181816c82831a740a041598326056211ec505090d070618c81c0847318dc3c7878b0f8e1e8c166839706f6010412041e1835208340f0823789220c0436386cd242d08c60e280f6844f03ec04f8227038d03ce2b380f2844b06dc0dd89fb03c900060008d3e8447000426542218002332a10fc001199d08760008d7c842300046f9420d80020832107c00119f908260008d008403000476f41f3800237520f6c0011ba1079e0008e0c83cb000475541e380023b820eec0011bdd07460008d368397000473b41c780023f6a0dcc001203106ce0009022834f00047bd41a3800210d20cfc0011db9065e0009024830f000473a4183800239920bec001201905d6000900282d70004805414d80023c9a0a4c0011ed1051e0008dc0828b00047bc413f800238ca09dc0011d3904de0008d60825b00046ae412180023e7a08ec0011e9104260008f0281fb00047d840fb80023e2a07bc0011f5d03c60008fb281c7000472040db80023e9a06bc001202d03460008f70818f000473640c380023f42057c0011da902b60008dd6814f000480d40a580023f22051c0011fb102860008fdc813f0004727409d80023d5204cc0011d6d025e0008ecc811f0004681407180023bca037c0011e6d01960008f1080b70004699405180023cba01dc0011c41009e0008e8c804b000479c400f9e76000614080008013067c013400180020024007803b0b2a0d6400091d700a2126c000800900760404215859500860094137800f1eea058c96e832f00be45242ba84571f5606ec89b40518002475c0078009000200ec2ca802500ca40746f08de31bba26743c68a090f0e412c0cc849b008609bc02d85c300a20a2c81085c112c601c452c81b703763eac0d580fa80cb00042de81c50bd602b45334051801e0024000803b0b2a01440328fab0ace378c4ce878d14120664080842b00b6170c25590210b820f840f881f5036e052c44880a713fd019601d899d0f0e41243c7876d033206ec15b404985e203dc0d8813e80770004012800f160a0122012c03b0002475c0378001001204042158025001e09e40328f750117058c197857480cb0004007800904f20094799849b1bc23774037807f133a06643c3878d20b6412c504883500d2019480e85bd195207145a38fab24ee07c40d5852316a240840a1874716d501960008009004a003c799899d0f1a28243c3904b0332040413c849b1bc2) (ReplayFast.packedGroup 6 0x263c5ac83e1032d01e6528820d21f61e543d7811300f24a9c07e407994a2083408990fb0f2a127c528803d00fe3f1414682270bca0252034c00500a611aa031c045000a018c0348db7033d01a60348db721f61e540e28201041a000466881e480d343ec3ca800b102201f4100808f09fa06942b3837901d61ae4192815d015e0bbc21787df0131018e02280051b6e13f4030807f07da03fc073819f0402083c0f18225093e237c2df87950f321f6442f8063039e079456a8ad71ebe480431f86410a16054c35585e315ba242c29f8b3f015d018e0f4824f238501160088db7000a13f40228063110a06bc029849101be213423581cb02b60832031c00509fa01140f3819f03ca080403183ed0215018e8eb80ae808b044c07981e6805f128c0014005800a00466db8002800b00440028db702f900160318005008a00bc0088db700d21e1c0a388c721fe012c0ba4069807202fa025c56120964c3c03440358f0e231c87f803502e901160178079008a171c1154045800a0044017806121fe05d424e88c7028e02dc25585c30922012c0ca81cd024219340224079802236dc04b402f805e018e0088db7029100be00280111b6e01840b590fb0f2a416c3d78427024200bc4ce8096805f06a424888c7028e03ac4268175014a0fbc0ef40119b6e0044002802f034e01fc87f82ff00c604041004063a1fe01fc17f821123c6046407e402f800a00440d381b3166200f403f90fb06ce1e5417f87af084e096407e4029895610bc12340119b6e004487f8029005e04ec00280ab01a100be01480050022018487f80d1093a00bc09b81950232193c3268045023900a66db800500c6004487f8061020210ac2178151033226743c787870f1a220482590491412287c06d80a700d60ffc014406b8332190c86c865b0ea203ba014c03d00c21e2c4a3808704a61e8c87f80ad00fa12ac62a85d7021e030c2ed80e9001a296431d81410dda1ba460e817b14960a7c0e4802880c736dc008800500c606543268491016e073403e84ab0b8643fc1b6804b0cde489c106806102a200c405380db07c206ec44b8212806312ac01840638956170c87f8151015e00c6217822d048e1df2008cdb7000a004403080311a160512018c005002201f405580bb00fe039c01880d703ba12a430c844101d601dc0a89263062a05a4114403180c217aa008cdb7006201f4002801101a2051424f80630f2a43ea031c13707da03ac95b811c802300c403e80050022067c06b81dd00fe0544834861901d601dc00a807901ee08c40e78315019211ac0b48257164d0046031849f07da190c035808920d20054235820d033600440eb80f0811344bc06d406b8922018412c81a9109a43ec06180b30f29018e057808f00c218143ca87af084e03ac0f240319b6e00140188145025a10bc24e803d07da071487d890b0f2a1e5c2f185dd1022207c2018ffb04d6054a018c005006210bc031849123c60f7c07b877f0352204442687df0145018e217803d06cd00c6002803d085e0d9c0cf4005800a00c46db8182806300c40028db70395012e09380c50c9e0e52018cdb7000a064c02580310086018c063821f027e1274036899d231a066489b878701c606dc2b680698956170c01a8891191240ba025c031000a018c6db80c7027e061c03685ea806336dc00281e7000a018c063806d093a02dc110821f092200c40ca8119039a193407180458cde489c024403180da0fb40c381c502aa124409f87af044606a442681df013d001603180051b7205d40188149012e00fc036849d118e051c0cc899d0bd644dc3c3816b036e12ac2b085c3191222441338035895615842e18b250856012a018c14902ea0fbc03680df160a35dc06e80a5041a011409040059b7200c4031800501a200bc0218101085609e41b980bf028a012c3c340058062040421581eb00c609e400281b900da26742f58787009606ca002c03100c604042158279255607ac4ce81990f0e1e348258a09006a068c41180050fea41840a5816702be249c162808907b2474c0fa80a707920f2c2dc88b100d10016080842b006a068c411899d0f1a28243c3904b0f1e220400280a704f24aac0f5812f00d20b4c0e685610b8618f4326866f0b0e055c387809b0cb6176c09a4035933a1e1c825878f100e09e495581eb00860fb4036905723f217ac01a804ba09647e40db92ab095615842e185b3009616bc397864d0cda144c35286e90c7100d60db829f033209e40f581970462159c01a81ab041a0e141a8818901d231aa01ac5672056061400c8021005a03e41a8808902620e141ae820c800b04044ce878d14121e1c825878f100e1db44408199085609e495581eb00860fb405081a3014e208c41287d500d2170c321809d053e0a9c15482af000a0a148e9806b01860d442c0858514b200d40ab409d8b8611a423186750cee1854399872f0cde0272035cb7916ca2dec3a892eb04b501a60f681f30332041c06b80690bd607142df806b03e207bc1ee83350f9d0286234846708c6412c0cc806d20ae47e42f5829f036e19dc05082310fde47c40c481ab01d208343b0827d070a065a050c46908ce118c2e1804a806336e4018409da4ce19d433b861b0c2a1cbc8e98156809701b424e824480630fb403180310402069c0dc80df160a03746bb806d038e)) (q (ReplayFast.packedGroup 6 0x26440a6401d8002007c032801b000e176c00b802700e226743c587a30f0e412401f88070eda0084027826f18ea08cc14582db041a007401980b9021203b41aa81ff1732043200ec001002e009c00d8071133a1e2c3d180070bb600fc00f8065004209bc00a830a800f000400d80711102007c03286430042005c01381d100b626744cb865b0f1a282400787130ea61d441068007002a07d2003c28b04de008c039800705d6249c98040158002007c0328017004e052c8ce842b0202005200dc0010eda00a40848807003e01941378017004e190c00d8831041a0d5400e800e8037000413781d100b607dc10282870036095a014c001003e019402781d100b602e42b381a5238603d435c835102c2433432181d9050d00860008017004e074402d8199031e06740388109041a159c14580d8803f00843b6801e8043000400b81d3004d007e0008017004e010484c814d00fe00043e385e503f6085c88d924f04320cb41dd823b04be1f2c3f082a4802f000406f8017110a01c200bc001160a01943358025016a083406f82e10336037408480ed06aa07ec3ee924e802b42640a640118b8613f42b0848920e6284c78e85db03161c3c42780bc8017157c29b80cc800b00343c588130f1e1f1c8ee811a8003005c05d80050016007c00a8011041a0004002801f01821e3c3c3876d20920084189802e8043001400f904b00ba1fa410e804a8023005400b800b0056001400f802900221f9c01780210b8615843048a1303620342010c03f11fe116c010402f8c12036a015c005003e017425581b70376087424485c30ac213e478e85af0e4603c4289813d12d100a60c58489148100863739137051e031a00bc0050016005c00fc481088e128200bc00500ba005484c80170006002c00288f70b861584304820103ca49fc0578a13093a06c402440178006002c25580050912170c2b084f91e3a276c00b80b7244e0b740e690b2802f15842e18a13091213e478e81b50e3a005a00ac00500ba002c2b680b90956001424485c30265002e0058005088e1e4a005c00510f6002c00880150462007c0a2818701ee00fc0cc80610481007e24f801f023a04fc0c786e6803f06644ce86e70f0e41241114015802200540a280050006002c0cc818702a201848a0842b0176122427c90b1081a028c00c8239041a06ac7648723243a0e3c09240158016004400a801f027d00560e2849f000a06642f586e700da43040634011a1320012005c00510f6001486080050006476427c8489213204ec057927f03ce067c100803902a20fbc87d83670f2a10ac3c087c32162102c04c85db0126076c1064005802243fc0058011000a0054952816b003f450c87d40158052001400892a50305001600f8011000a01f4254843b0986310430c8b3f00ee008400a81c305520f544ec8a4b06620954374852b0c621b2c094401f8022110403e800b0052007c00884ed039e02ec073823115a6001427e8ad507fe2b64001802b159212a4261861900ee070c1ea9299053900ae0d88173015205dc07b401f800a004422081a50ace1ae46b389fb09fa12a4261807b0846007c8d082990fca0d144fb4029a3ae004200ec19d070900460088db7005207ac005801d028e02940ba886900da1e1c8258605009605aa00ec02900160014080842b005e007417f917f0f0e00ac12981eb0b860db4025824d018500ae0058101000a02ec014842b005e007401880e703d600ac27985610b8613f401a815d02ca249c1628859187a224201ac4ab0aa2152437686e90a32292c49390f50df500c60058101000a10ac01781eb006a09dc13484f3095615842e184fd036205e44ed821b09b6185433a83d5006100d60058101000a00a4215802f03d600ac27984ab0b8613f40d88179043649d426d86ed0c2a19d41ea82a70063249c8d081bc803b07ac0b18279065e00740b1804d0b8613f45b992ce803b09e492d80730056058c0038031003a249a018d25b00e601d40158163065e01340ac81290a06070463485d4805f002c08080590062002c021800504f2496c02f803d020210ac045402984e207ac0058005008a00bc0148183006a2792014c459005100be022827103d6002c002810108564aac017820d00520bfc8bf878f0f0e1db4403904900c610bc0ce811701b64c14971838480c707ac02580c6805309c495584f3095629640b183bf25ba0cbc03987f30d4a292c397867705520abc014404580160014018804502fa05ac0ba81c507de47e407287e715fe1e52022c101008a016605880cf06e6031a022c271020210ac955802f008600c496e805f007b452405d8231000244da018c49d020d00be13881eb01760bc414590d516ce176c011820325ba039c16182a9234209d458d818b09ba175a005c0111b6e002c002809711ee00140be816b005e0294089812100a611ac663820c805f0cac002400b808a00bc005402982c6016413990910562497a005c045001623dc002400b801601140028db701fe080411285c3007a164c87f80af005210bc018890b23f2203c0a785e30f2e100c8d7833c8017011403e8005001612ac2b085c309fa36dc04881e702c6116413c85510a92424437686e90a32433449381c0801700148a4800b03cd01160088063008a00140348a51041a01e40898231039e03dc0c88a51035e) (q (ReplayFast.packedGroup 5 0x21ec1388027015600b2004c0190046003c01080090006005400980370bca040401580250b7e49ec64d800d010a40fa00cc0bb001e0084009803b03f600d42b3802b004e122444a844d09f2176c20680071316097400c85bf02a20664129820d047e06dc1c6403b8042007c01a802b181e009a015c1eb0002004c055802a806b00942ac81bf11fd00ce2488033000a015c235402f80aa0a345dd8baf1f8a00ba019c053035a0a44069402d82720072003c00701cd00a68ec80048037014c23588f7041a48b40108cc70049005e6db80168027001c00d400b847a12243268126801321ec0134005804e001c011801b02a200a4009801701ce06645c99249003a1e3c3c3878b0f8e41243d18441005a001410682e1001202045c24005a4921e2c3d187870046011c003801b07da06ac5558abd2456002c0b48015069a179455a80050105004e013802900460004009818b033606341068025006605b400a4033800e006c00081eb05222c5c217802b81d60072009c0270052081c003801b0046054400981a9005608340f0823705c248ac0b48349170e00c61f0800e805706a4003801b004605440158015052603342af8537162900ae0d48029000e006c011815108d60a4400c8b17162a40ac2179307003a060423d4013804e00a4003801b00460544023802500261ec482487a30f6e43a407084dd041a489c01081bf03de16fc0074013804600a42138021002608340158047000e006c91384dd02fe43a2015c5db0bca348c00a4013884e008407680070036054402383ed01c21e9440a8181003a10bc03384050026082c0464029803e001c00d802302a2011c1f6802b177600a41068025033603b40178181003a10bc033822d0efe1e044088763025607dc16d8055008e0a348ac8234805f008c01280ed041a066c003801b02a200840e78427037e1ec482487a30f6e04ac950837d06de0a345eb8b4d179100ae0158016805b009427680ed23720082015c19924921e2c4a3800700362e4c00e8151008e07ac834805f010e094c09c402980aa0a345d7400180020742013c001029900960008108804700040384021800201ba00fc00100c9007600080508037000401d40178002009a00ac0010049003e000800e800f000400380030049001e000801f00ca001c3c78021002e030401340078002007c032802104de201c00385db002a2a4c59e828b05b608345cf800e802b0004011801f00ca006c00385db002e009c038899d0f1a28243c587a3007e1db4321802104de007401681f7050e0d4400a90d70222042416d822f051608341b7856706ad008e00080070bb6005c01384dd020a) (ReplayFast.packedGroup 3 0x1b6e000c0028001002e000c0064001801212ac0f58001032a00cc0d08709041a00c40084003801212ac0058003006616d2001c00b000e000a005c009095607ac000802323b2005c00980b90016003a009c01323b2005c4f2878b0f46008c01c802521d21374007c019001d00460048033041a12ac0f58001035e263c0d08b95004900360068026800700240018015110a005c00980370c86004200cc003002a26743c68a090f1e22040098151001a009c03585db066d00360048013015643fc00e40098012005c0148009002e00bc00f800300360052004c0190046004c0f58009003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35078 : (runProg 6 (evenMask 217) (s35078,get4 s35078 0) p35078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h46 h52 h71 h80 h85 h88 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u119 (R u116 (R u88 Z2892 88) 116) 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7731 u128 128),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4468,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1733 u38 38),(R Z5378 u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u116 Z2582 116),Z6714,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z149,Z3816,Z149,Z149⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4680 u120 120),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1932 101),(R Z5721 u120 120),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2916 57),(R Z6884 u71 71),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z463,(R Z4044 u8 8),Z463,Z463⟩,⟨Z1358,(R Z4861 u8 8),Z1358,Z1358⟩,⟨(R u108 Z2158 108),Z6071,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3137 121),(R Z7059 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z665,Z4218,Z665,Z665⟩,⟨(R Z1521 u22 22),(R Z5101 u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u110 Z2373 110),Z6282,(R u110 Z2373 110),(R u110 Z2373 110)⟩,⟨Z3353,(R Z7286 u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7795 u128 128),(R u65 Z25 65)⟩,⟨Z918,Z4524,Z918,Z918⟩,⟨Z1812,(R Z5451 u22 22),Z1812,Z1812⟩,⟨(R u116 Z2676 116),(R Z6740 u71 71),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z181,Z3861,Z181,Z181⟩,⟨(R u21 Z1160 21),Z4724,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1985 101),Z5953,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2943 121),Z6914,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z504,Z4110,Z504,Z504⟩,⟨(R u91 Z1388 91),Z4912,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,(R Z6114 u71 71),Z2222,Z2222⟩,⟨Z3202,(R Z7125 u71 71),Z3202,Z3202⟩⟩,⟨⟨Z702,Z4286,Z702,Z702⟩,⟨Z1541,(R Z5144 u120 120),Z1541,Z1541⟩,⟨Z2406,Z6499,Z2406,Z2406⟩,⟨Z3413,Z7357,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z951 27),(R Z4574 u120 120),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5491 u22 22),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u37 Z2708 37),Z6771,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z3974 u8 8),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z4761 u8 8),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R Z2058 u120 120),Z5988,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2976 121),Z6983,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4144,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),Z4985,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2267 108),(R Z6158 u71 71),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3270,(R (R Z7171 u71 71) u128 128),Z3270,Z3270⟩⟩,⟨⟨(R u16 Z729 16),(R Z4342 u22 22),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1570 27),(R Z5188 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u16 Z2455 16),Z6540,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3488,Z7517,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1015 u24 24) u52 52),(R Z4634 u120 120),(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5604 u120 120),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2797,(R Z6838 u128 128),Z2797,Z2797⟩⟩,⟨⟨Z392,(R Z4008 u8 8),Z392,Z392⟩,⟨Z1324,(R (R Z4800 u8 8) u22 22),Z1324,Z1324⟩,⟨Z2137,Z6034,Z2137,Z2137⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7015 u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z605,Z4184,Z605,Z605⟩,⟨Z1483,(R Z5069 u120 120),Z1483,Z1483⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6204,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3317,Z7243,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z784 16),Z4414,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1622 16),Z5265,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2551,Z6591,Z2551,Z2551⟩,⟨Z3536,(R Z7560 u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z7740 u128 128),(R u1 Z9 1)⟩,⟨Z885,Z4486,Z885,Z885⟩,⟨Z1752,(R Z5424 u22 22),Z1752,Z1752⟩,⟨Z2586,Z6721,Z2586,Z2586⟩⟩,⟨⟨(R Z163 u8 8),Z3829,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4690,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z5732,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 Z2927 57),(R Z6891 u71 71),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z475,Z4052,Z475,Z475⟩,⟨(R u27 Z1367 27),(R Z4867 u8 8),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u110 Z2162 110),Z6083,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z3149 121),(R (R Z7067 u71 71) u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z670,(R Z4240 u120 120),Z670,Z670⟩,⟨(R Z1526 u22 22),Z5117,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u110 Z2377 110),Z6362,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3373,Z7311,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R Z7847 u128 128),(R u65 Z29 65)⟩,⟨Z928,Z4532,Z928,Z928⟩,⟨Z1817,(R Z5457 u22 22),Z1817,Z1817⟩,⟨(R u116 Z2683 116),Z6748,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z187,Z3866,Z187,Z187⟩,⟨(R u119 (R u88 Z1183 88) 119),Z4732,(R u119 (R u88 Z1183 88) 119),(R u119 (R u88 Z1183 88) 119)⟩,⟨(R u119 (R u101 Z1996 101) 119),(R Z5958 u71 71),(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u57 Z2947 57),Z6923,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z509,Z4120,Z509,Z509⟩,⟨(R u91 Z1393 91),(R Z4933 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2255 108),(R Z6133 u71 71),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3211,(R Z7132 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u110 Z706 110),Z4302,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1545,Z5158,Z1545,Z1545⟩,⟨Z2418,Z6504,Z2418,Z2418⟩,⟨Z3433,Z7365,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z977 91),Z4584,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u116 Z1856 116),(R (R Z5505 u22 22) u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u101 Z2732 101),Z6795,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z287,(R Z3983 u8 8),Z287,Z287⟩,⟨Z1254,(R (R Z4769 u8 8) u22 22),Z1254,Z1254⟩,⟨(R Z2062 u120 120),Z5996,(R Z2062 u120 120),(R Z2062 u120 120)⟩,⟨(R u121 Z2980 121),(R Z6991 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z560,Z4152,Z560,Z560⟩,⟨(R u91 Z1426 91),Z5006,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2271 108),(R (R Z6168 u71 71) u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3274,Z7180,Z3274,Z3274⟩⟩,⟨⟨Z763,(R (R Z4354 u22 22) u120 120),Z763,Z763⟩,⟨(R u91 Z1585 91),(R Z5210 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u110 (R u108 Z2472 108) 110),(R Z6565 u128 128),(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3496,Z7523,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3776,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 (R u88 Z1022 88) 116),Z4644,(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R u101 Z1892 101),Z5635,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2803 u120 120),Z6845,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z406,(R Z4016 u8 8),Z406,Z406⟩,⟨Z1331,(R (R Z4806 u8 8) u22 22),Z1331,Z1331⟩,⟨(R Z2141 u44 44),Z6046,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7037 u71 71),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4194 u22 22),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1498 u85 85),Z5081,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2313 101),Z6222,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3323,Z7249,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z793 16),Z4434,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5318 u22 22),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2563 u52 52),(R Z6599 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3568,Z7692,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,Z7760,(R u1 Z17 1)⟩,⟨Z898,Z4508,Z898,Z898⟩,⟨Z1762,(R Z5436 u22 22),Z1762,Z1762⟩,⟨(R (R Z2616 u52 52) u55 55),Z6728,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨(R Z167 u8 8),Z3835,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1135 88),Z4708,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z5747 u120 120),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2933 121),(R Z6898 u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z482,Z4072,Z482,Z482⟩,⟨(R u27 Z1377 27),Z4904,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2194 u44 44),(R Z6098 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3167,(R Z7087 u71 71),Z3167,Z3167⟩⟩,⟨⟨(R u16 Z674 16),(R Z4254 u22 22),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1532,(R Z5123 u120 120),Z1532,Z1532⟩,⟨(R u110 Z2381 110),Z6370,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3380,Z7343,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z932,(R Z4540 u120 120),Z932,Z932⟩,⟨Z1825,(R Z5473 u22 22),Z1825,Z1825⟩,⟨(R (R u116 Z2694 116) u120 120),Z6755,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨Z191,Z3875,Z191,Z191⟩,⟨(R u88 Z1232 88),(R Z4739 u8 8),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2028,Z5966,Z2028,Z2028⟩,⟨(R u57 Z2952 57),(R Z6931 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4126,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),(R Z4954 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2259 108),(R Z6137 u71 71),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u119 Z3252 119),(R Z7140 u71 71),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u110 Z716 110),Z4312,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1549,Z5169,Z1549,Z1549⟩,⟨Z2431,Z6524,Z2431,Z2431⟩,⟨Z3445,Z7374,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,(R Z4606 u120 120),Z985,Z985⟩,⟨(R u116 Z1860 116),Z5514,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2753,Z6801,Z2753,Z2753⟩⟩,⟨⟨Z297,(R (R Z3990 u8 8) u22 22),Z297,Z297⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4773 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2070 57),Z6010,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6998,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z576 16),Z4162,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1447,Z5057,Z1447,Z1447⟩,⟨(R u108 Z2275 108),Z6189,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3278,Z7204,Z3278,Z3278⟩⟩,⟨⟨(R Z773 u80 80),(R Z4362 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1592 91),(R Z5216 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2503 57),Z6569,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3512,Z7531,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z113,Z3786,Z113,Z113⟩,⟨(R u116 (R u88 Z1028 88) 116),(R Z4658 u120 120),(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,⟨(R u101 Z1896 101),Z5660,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R u119 Z2853 119) u120 120),Z6853,(R (R u119 Z2853 119) u120 120),(R (R u119 Z2853 119) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4024 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1350,(R Z4827 u8 8),Z1350,Z1350⟩,⟨(R u108 Z2145 108),Z6063,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3111 57),(R Z7044 u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z634,Z4204,Z634,Z634⟩,⟨Z1503,(R Z5090 u22 22),Z1503,Z1503⟩,⟨(R u110 Z2356 110),Z6250,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨Z3331,Z7257,Z3331,Z3331⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4448,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5325 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2570 116),Z6618,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3574,Z7700,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7773,(R u65 Z21 65)⟩,⟨(R Z908 u22 22),Z4516,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1786,(R Z5445 u22 22),Z1786,Z1786⟩,⟨(R u119 (R u116 Z2626 116) 119),(R Z6734 u71 71),(R u119 (R u116 Z2626 116) 119),(R u119 (R u116 Z2626 116) 119)⟩⟩,⟨⟨Z176,Z3854,Z176,Z176⟩,⟨Z1140,(R Z4716 u120 120),Z1140,Z1140⟩,⟨(R u37 Z1960 37),Z5771,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2937 121),Z6907,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z488,Z4088,Z488,Z488⟩,⟨(R u91 Z1383 91),Z4908,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2203 108),(R Z6105 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u110 Z3192 110),(R Z7118 u71 71),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R u16 Z682 16),Z4270,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1537,Z5138,Z1537,Z1537⟩,⟨Z2389,Z6494,Z2389,Z2389⟩,⟨Z3386,Z7350,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z4548,Z936,Z936⟩,⟨(R u116 Z1847 116),(R Z5485 u22 22),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z6763 u128 128),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3881,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1239 88),(R Z4754 u8 8),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5974,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2956 57),Z6954,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4134,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1402 27),Z4966,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2263 108),(R Z6149 u71 71),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3266,(R Z7149 u71 71),Z3266,Z3266⟩⟩,⟨⟨(R u16 Z725 16),(R Z4326 u22 22),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1559 27),Z5176,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,(R Z6532 u128 128),Z2435,Z2435⟩,⟨Z3470,(R Z7396 u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4614,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5594 u120 120),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6830,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4000 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4778 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2093 121),(R Z6027 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7006,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4174 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1457,Z5062,Z1457,Z1457⟩,⟨(R u37 Z2291 37),Z6196,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3282,Z7212,Z3282,Z3282⟩⟩,⟨⟨(R u16 Z778 16),Z4390,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1606,Z5235,Z1606,Z1606⟩,⟨Z2537,Z6581,Z2537,Z2537⟩,⟨Z3519,Z7541,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3792,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 (R u88 Z1034 88) 116),Z4666,(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,⟨(R u101 Z1901 101),Z5710,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R u119 Z2857 119) u120 120),(R Z6862 u128 128),(R (R u119 Z2857 119) u120 120),(R (R u119 Z2857 119) u120 120)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4036 u8 8) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1354,(R Z4839 u8 8),Z1354,Z1354⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6067,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 Z3123 57),(R (R Z7052 u71 71) u128 128),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4210,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1510,(R Z5095 u22 22),Z1510,Z1510⟩,⟨(R u110 Z2368 110),Z6258,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3341,Z7267,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z833 1),Z4460,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5363,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2578 116),Z6678,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3579,Z7709,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3599,Z7733,(R u1 Z5 1)⟩,⟨(R u65 Z859 65),Z4472,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1734 u38 38),(R Z5399 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2583 116),Z6715,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z151,Z3817,Z151,Z151⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4682,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z5722,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u57 Z2917 57),(R Z6885 u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z469,(R Z4046 u8 8),Z469,Z469⟩,⟨(R u27 Z1362 27),(R Z4862 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2159 108),Z6072,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z3138 121),(R Z7060 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z666,Z4220,Z666,Z666⟩,⟨(R Z1522 u22 22),Z5102,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u110 Z2374 110),Z6284,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3355,(R Z7291 u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3652,Z7809,(R u65 Z26 65)⟩,⟨Z920,Z4526,Z920,Z920⟩,⟨Z1813,(R Z5452 u22 22),Z1813,Z1813⟩,⟨(R u116 Z2677 116),(R Z6743 u71 71),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z184,Z3862,Z184,Z184⟩,⟨(R u21 Z1162 21),Z4726,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1986 101),Z5954,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2944 121),(R Z6916 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z506,Z4112,Z506,Z506⟩,⟨(R u91 Z1389 91),Z4915,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),(R Z6125 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u110 Z3203 110),(R (R Z7127 u71 71) u128 128),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z703,Z4288,Z703,Z703⟩,⟨Z1542,Z5145,Z1542,Z1542⟩,⟨Z2407,Z6501,Z2407,Z2407⟩,⟨Z3415,Z7359,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z954 27),(R Z4576 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1853 108),(R Z5501 u22 22),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6774,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z3976 u8 8),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R (R u88 Z1250 88) u120 120),(R Z4762 u8 8),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2059,Z5990,Z2059,Z2059⟩,⟨(R u121 Z2977 121),Z6984,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4146,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),Z4988,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2268 108),(R Z6159 u71 71),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3271,Z7177,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z732 16),(R Z4344 u22 22),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1571 27),Z5190,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u110 (R u108 Z2462 108) 110),Z6550,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3489,Z7519,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,(R Z4636 u120 120),Z1018,Z1018⟩,⟨(R u101 Z1889 101),Z5605,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2800 u120 120),Z6839,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u88 Z395 88),(R Z4010 u8 8),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1326,(R (R Z4801 u8 8) u22 22),Z1326,Z1326⟩,⟨(R (R Z2138 u44 44) u46 46),Z6036,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R Z3074 u52 52),Z7028,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u108 Z606 108),Z4186,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1494 u85 85),Z5070,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6213,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3319,Z7245,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z787 16),Z4424,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1628 u24 24),(R Z5308 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2558,Z6592,Z2558,Z2558⟩,⟨Z3539,(R Z7565 u128 128),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,Z7743,(R u1 Z10 1)⟩,⟨Z887,Z4488,Z887,Z887⟩,⟨Z1759,(R Z5429 u22 22),Z1759,Z1759⟩,⟨Z2587,Z6722,Z2587,Z2587⟩⟩,⟨⟨(R Z164 u8 8),Z3830,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1132 88),Z4692,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1937 101),(R Z5734 u120 120),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2929 57),(R Z6892 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z478,Z4054,Z478,Z478⟩,⟨(R u27 Z1368 27),(R Z4869 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2170,Z6090,Z2170,Z2170⟩,⟨(R u121 Z3150 121),(R Z7084 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z671,Z4242,Z671,Z671⟩,⟨Z1527,Z5118,Z1527,Z1527⟩,⟨(R u110 Z2378 110),Z6364,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3375,Z7312,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z929,Z4534,Z929,Z929⟩,⟨Z1818,(R Z5465 u22 22),Z1818,Z1818⟩,⟨(R u116 Z2687 116),Z6750,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z188,Z3868,Z188,Z188⟩,⟨(R u88 Z1228 88),(R Z4733 u8 8),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u119 (R u101 Z1998 101) 119),(R Z5959 u71 71),(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u57 Z2949 57),Z6924,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z510,Z4122,Z510,Z510⟩,⟨(R u27 Z1395 27),Z4939,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2256 108),(R Z6134 u71 71),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3233 u55 55),(R Z7134 u71 71),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u110 Z707 110),Z4306,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1546,Z5162,Z1546,Z1546⟩,⟨Z2427,Z6514,Z2427,Z2427⟩,⟨Z3437,Z7367,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z979 91),Z4586,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1857,(R Z5506 u22 22),Z1857,Z1857⟩,⟨(R u101 Z2734 101),Z6796,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z294,(R Z3984 u8 8),Z294,Z294⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4770 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2063 u120 120),Z5998,(R Z2063 u120 120),(R Z2063 u120 120)⟩,⟨(R u121 Z2981 121),Z6992,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,⟨(R u91 Z1427 91),(R Z5008 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2272 108),Z6170,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3275,Z7183,Z3275,Z3275⟩⟩,⟨⟨Z766,(R (R Z4356 u22 22) u120 120),Z766,Z766⟩,⟨(R u91 Z1586 91),(R Z5212 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2488,(R Z6566 u128 128),Z2488,Z2488⟩,⟨Z3508,Z7526,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3780,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1025 116),Z4646,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1893 101),(R Z5649 u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2805 u120 120),(R Z6847 u128 128),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4018 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,(R (R Z4810 u8 8) u22 22),Z1344,Z1344⟩,⟨(R Z2142 u46 46),Z6058,(R Z2142 u46 46),(R Z2142 u46 46)⟩,⟨(R u116 Z3093 116),(R Z7039 u71 71),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z618,(R Z4195 u22 22),Z618,Z618⟩,⟨(R Z1499 u85 85),Z5087,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2316 101),Z6224,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3325,Z7252,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z796 16),Z4436,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1659,(R Z5320 u22 22),Z1659,Z1659⟩,⟨(R Z2565 u52 52),(R Z6600 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3569,Z7694,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3635,(R Z7762 u128 128),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z904 u22 22),Z4510,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1763,(R Z5437 u22 22),Z1763,Z1763⟩,⟨(R (R Z2619 u52 52) u55 55),(R Z6730 u128 128),(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩⟩,⟨⟨Z172,Z3837,Z172,Z172⟩,⟨(R u88 Z1136 88),(R Z4710 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1941 101),(R Z5749 u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2934 121),(R (R Z6900 u71 71) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z483,Z4076,Z483,Z483⟩,⟨(R u91 Z1378 91),Z4905,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2197 108),(R Z6099 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3173,(R Z7090 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z676,(R Z4256 u22 22),Z676,Z676⟩,⟨Z1533,Z5124,Z1533,Z1533⟩,⟨Z2382,Z6372,Z2382,Z2382⟩,⟨Z3382,Z7344,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,Z4542,Z933,Z933⟩,⟨Z1831,(R Z5478 u22 22),Z1831,Z1831⟩,⟨(R (R u116 Z2695 116) u120 120),Z6756,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z192,Z3876,Z192,Z192⟩,⟨(R u88 Z1233 88),(R Z4751 u8 8),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R Z2032 u38 38),Z5967,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2953 57),Z6949,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4128,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1399 27),(R Z4956 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2260 108),(R Z6138 u71 71),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u119 Z3257 119),(R Z7142 u71 71),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4316 u22 22),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1551,Z5172,Z1551,Z1551⟩,⟨Z2432,(R Z6529 u128 128),Z2432,Z2432⟩,⟨Z3446,(R Z7376 u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R Z4608 u120 120),Z989,Z989⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5533,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2754,Z6803,Z2754,Z2754⟩⟩,⟨⟨Z298,(R (R Z3991 u8 8) u22 22),Z298,Z298⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4774 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2074 57),Z6018,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7000 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z577 16),Z4164,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u21 Z1449 21),(R Z5058 u22 22),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2276,Z6190,Z2276,Z2276⟩,⟨Z3279,Z7205,Z3279,Z3279⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z4364 u22 22),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u91 Z1596 91),(R (R Z5218 u22 22) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2511,Z6570,Z2511,Z2511⟩,⟨Z3514,Z7534,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3787,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,(R Z4660 u120 120),Z1029,Z1029⟩,⟨(R u101 Z1897 101),(R Z5704 u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R u119 Z2854 119) u120 120),(R Z6855 u128 128),(R (R u119 Z2854 119) u120 120),(R (R u119 Z2854 119) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4028 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R Z4828 u8 8),Z1351,Z1351⟩,⟨(R u108 Z2147 108),Z6064,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3112 57),(R Z7045 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z637,Z4206,Z637,Z637⟩,⟨Z1504,(R Z5092 u22 22),Z1504,Z1504⟩,⟨(R u110 Z2358 110),Z6254,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3335,Z7260,Z3335,Z3335⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4454 u120 120),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5326 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2571 116),Z6620,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3575,Z7702,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7775 u128 128),(R u65 Z22 65)⟩,⟨(R Z909 u22 22),Z4518,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1787,(R Z5446 u22 22),Z1787,Z1787⟩,⟨(R u119 (R u116 Z2627 116) 119),(R Z6737 u71 71),(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩⟩,⟨⟨Z178,Z3858,Z178,Z178⟩,⟨Z1141,(R Z4718 u120 120),Z1141,Z1141⟩,⟨(R u37 Z1962 37),Z5820,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2938 121),Z6908,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,⟨(R u91 Z1384 91),Z4909,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2205 108),(R Z6106 u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3193,(R Z7119 u71 71),Z3193,Z3193⟩⟩,⟨⟨(R u16 Z683 16),Z4272,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1538,Z5139,Z1538,Z1538⟩,⟨Z2395,Z6495,Z2395,Z2395⟩,⟨Z3388,(R Z7352 u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z941 27),Z4550,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1849 108),(R Z5486 u22 22),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R u116 Z2699 116) u120 120),Z6768,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨(R u88 Z1241 88),(R Z4755 u8 8),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5985,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2973 121),Z6956,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z532 27),Z4136,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u27 Z1403 27),Z4980,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2264 108),(R Z6150 u71 71),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3267,(R (R Z7151 u71 71) u128 128),Z3267,Z3267⟩⟩,⟨⟨(R u16 Z726 16),(R Z4328 u22 22),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1564 27),(R Z5179 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2443,Z6534,Z2443,Z2443⟩,⟨Z3471,Z7512,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3750,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z4616,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u37 Z1879 37),Z5598,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6831,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4002 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1307,(R (R Z4780 u8 8) u120 120),Z1307,Z1307⟩,⟨Z2112,(R Z6028 u128 128),Z2112,Z2112⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7008 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z593,(R Z4176 u120 120),Z593,Z593⟩,⟨Z1470,Z5063,Z1470,Z1470⟩,⟨(R u37 Z2294 37),Z6198,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3283,Z7238,Z3283,Z3283⟩⟩,⟨⟨(R u16 Z780 16),(R Z4406 u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1609 16),Z5236,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2541,Z6584,Z2541,Z2541⟩,⟨Z3521,Z7543,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1035 116),Z4668,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1902 101),(R Z5713 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2873,Z6875,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z450 65),(R Z4038 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,(R Z4842 u8 8),Z1355,Z1355⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6068,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 Z3124 57),(R Z7054 u71 71),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4212,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1512,(R (R Z5098 u22 22) u120 120),Z1512,Z1512⟩,⟨(R u110 Z2369 110),Z6262,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨Z3347,Z7269,Z3347,Z3347⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4462,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5364,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2579 116),(R Z6705 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3589,(R Z7711 u128 128),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3602,Z7736,(R u1 Z6 1)⟩,⟨(R u65 Z866 65),Z4474,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1735 u38 38),Z5401,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2584,Z6717,Z2584,Z2584⟩⟩,⟨⟨Z161,Z3823,Z161,Z161⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4684,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1934 101),Z5725,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2918 57),(R Z6887 u71 71),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z471,(R Z4048 u8 8),Z471,Z471⟩,⟨(R u27 Z1364 27),(R (R Z4864 u8 8) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u110 Z2160 110),Z6081,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z3143 121),(R Z7063 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z668,Z4222,Z668,Z668⟩,⟨(R Z1524 u22 22),Z5115,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u110 Z2375 110),(R Z6290 u128 128),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3359,Z7309,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3660,(R Z7811 u128 128),(R u65 Z27 65)⟩,⟨Z924,Z4528,Z924,Z924⟩,⟨Z1814,(R Z5453 u22 22),Z1814,Z1814⟩,⟨(R u116 Z2681 116),(R Z6745 u71 71),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z185,Z3863,Z185,Z185⟩,⟨(R (R Z1173 u24 24) u55 55),Z4728,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z5956,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u121 Z2945 121),Z6918,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z507,Z4116,Z507,Z507⟩,⟨(R u91 Z1390 91),Z4918,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2253 108),(R Z6126 u71 71),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u110 Z3204 110),(R Z7128 u71 71),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4298 u120 120),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1543,Z5150,Z1543,Z1543⟩,⟨Z2414,Z6502,Z2414,Z2414⟩,⟨Z3417,(R Z7361 u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z971 91),Z4578,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u116 Z1854 116),(R (R Z5503 u22 22) u120 120),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6776,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z284,(R Z3978 u8 8),Z284,Z284⟩,⟨(R (R u88 Z1252 88) u120 120),(R Z4765 u8 8),(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨(R Z2060 u120 120),Z5993,(R Z2060 u120 120),(R Z2060 u120 120)⟩,⟨(R u121 Z2978 121),Z6987,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4148,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),Z5003,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2269 108),(R Z6160 u71 71),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3272,Z7178,Z3272,Z3272⟩⟩,⟨⟨(R u16 Z733 16),(R Z4348 u22 22),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1580 91),Z5191,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u110 Z2463 110),Z6558,(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3491,(R Z7521 u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1019 116),Z4638,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1890 101),Z5607,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2801 u120 120),Z6840,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4012 u8 8),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1329,(R (R Z4803 u8 8) u22 22),Z1329,Z1329⟩,⟨(R (R Z2139 u44 44) u46 46),Z6038,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7030 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z607 108),Z4188,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1495 u85 85),(R Z5073 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6214,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3321,(R Z7247 u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u16 Z789 16),Z4426,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u88 Z1634 88),(R Z5315 u22 22),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2560,(R Z6597 u128 128),Z2560,Z2560⟩,⟨Z3543,Z7688,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,Z7745,(R u1 Z15 1)⟩,⟨Z892,(R Z4500 u120 120),Z892,Z892⟩,⟨Z1760,(R Z5431 u22 22),Z1760,Z1760⟩,⟨Z2592,Z6723,Z2592,Z2592⟩⟩,⟨⟨Z165,Z3832,Z165,Z165⟩,⟨(R u88 Z1133 88),(R Z4696 u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u101 Z1938 101),Z5735,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2930 121),(R Z6893 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z480,(R Z4062 u22 22),Z480,Z480⟩,⟨(R u27 Z1369 27),(R Z4883 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2191 u44 44),Z6092,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3155,(R Z7085 u71 71),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z672 16),Z4248,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1529,Z5120,Z1529,Z1529⟩,⟨(R u110 Z2379 110),Z6365,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3376,Z7315,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,Z4536,Z930,Z930⟩,⟨Z1819,(R Z5471 u22 22),Z1819,Z1819⟩,⟨(R u116 Z2688 116),Z6753,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z189,Z3873,Z189,Z189⟩,⟨(R u88 Z1229 88),(R Z4734 u8 8),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2011,Z5962,Z2011,Z2011⟩,⟨(R u57 Z2950 57),Z6927,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z511,Z4123,Z511,Z511⟩,⟨(R u27 Z1396 27),(R Z4948 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2257 108),(R Z6135 u71 71),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3234,(R (R Z7136 u71 71) u128 128),Z3234,Z3234⟩⟩,⟨⟨Z714,Z4308,Z714,Z714⟩,⟨Z1547,Z5165,Z1547,Z1547⟩,⟨Z2429,Z6516,Z2429,Z2429⟩,⟨Z3441,(R Z7369 u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),Z4588,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5507 u22 22),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u119 (R u101 Z2738 101) 119),Z6797,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨Z295,(R Z3986 u8 8),Z295,Z295⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4771 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2064,Z5999,Z2064,Z2064⟩,⟨(R u121 Z2982 121),Z6993,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z566 16),Z4156,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1428 91),Z5010,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2273 108),Z6172,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3276,Z7185,Z3276,Z3276⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z4358 u22 22),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1590 91),(R Z5213 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),(R Z6567 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3509,Z7528,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3782,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1026 88),Z4648,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1894 101),Z5656,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u119 Z2843 119),Z6848,(R u119 Z2843 119),(R u119 Z2843 119)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4020 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1345,(R (R Z4811 u8 8) u22 22),Z1345,Z1345⟩,⟨(R (R Z2143 u44 44) u46 46),Z6061,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7042 u71 71),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z621,(R Z4196 u22 22),Z621,Z621⟩,⟨Z1500,(R Z5088 u22 22),Z1500,Z1500⟩,⟨(R u101 Z2317 101),Z6238,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3326,Z7254,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4442,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5323 u22 22) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2567 u52 52),Z6610,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3570,(R Z7696 u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z7767 u128 128),(R u65 Z19 65)⟩,⟨(R Z905 u22 22),Z4512,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1765,(R Z5440 u22 22),Z1765,Z1765⟩,⟨(R u119 (R u116 Z2621 116) 119),(R Z6731 u71 71),(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩⟩,⟨⟨Z174,Z3840,Z174,Z174⟩,⟨(R u88 Z1137 88),(R Z4712 u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1958,Z5768,Z1958,Z1958⟩,⟨(R u121 Z2935 121),Z6903,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z484,Z4078,Z484,Z484⟩,⟨(R u91 Z1379 91),(R Z4906 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2198 108),(R Z6100 u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3181 u46 46),(R Z7092 u71 71),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z677,Z4262,Z677,Z677⟩,⟨Z1534,Z5127,Z1534,Z1534⟩,⟨Z2383,Z6382,Z2383,Z2383⟩,⟨Z3384,Z7345,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨Z934,Z4544,Z934,Z934⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5479 u22 22),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R u116 Z2696 116) u120 120),Z6759,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨Z193,Z3879,Z193,Z193⟩,⟨(R u88 Z1235 88),(R Z4752 u8 8),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5968,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2954 57),Z6950,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4130 u22 22),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1400 27),(R Z4959 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2261 108),(R Z6139 u71 71),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3260 u128 128),(R (R Z7144 u71 71) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4320 u22 22),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1554 27),(R Z5174 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,(R Z6530 u128 128),Z2433,Z2433⟩,⟨Z3447,Z7389,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z4610,Z992,Z992⟩,⟨(R u108 Z1862 108),Z5535,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2764,(R Z6805 u128 128),Z2764,Z2764⟩⟩,⟨⟨Z317,(R (R Z3992 u8 8) u22 22),Z317,Z317⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4775 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2076 57),Z6020,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7001,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z579,Z4170,Z579,Z579⟩,⟨(R u21 Z1455 21),Z5059,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2287 37),Z6191,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3280,Z7207,Z3280,Z3280⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4366 u22 22),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u91 Z1597 91),(R Z5219 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),Z6571,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3515,Z7536,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3789,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1031 116),Z4662,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1898 101),Z5708,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R u119 Z2855 119) u120 120),Z6858,(R (R u119 Z2855 119) u120 120),(R (R u119 Z2855 119) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4030 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1352,(R Z4829 u8 8),Z1352,Z1352⟩,⟨(R u110 Z2148 110),Z6065,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 Z3116 57),(R Z7048 u71 71),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4207,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1506,(R Z5093 u22 22),Z1506,Z1506⟩,⟨(R u110 Z2365 110),Z6256,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3337,Z7262,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4456 u120 120),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5342,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2573,(R Z6626 u128 128),Z2573,Z2573⟩,⟨Z3577,(R Z7704 u128 128),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z7788,(R u65 Z23 65)⟩,⟨Z911,Z4520,Z911,Z911⟩,⟨Z1788,(R Z5447 u22 22),Z1788,Z1788⟩,⟨(R u116 Z2630 116),(R Z6738 u71 71),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z179,Z3859,Z179,Z179⟩,⟨(R Z1146 u85 85),(R Z4720 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1971 37),(R Z5833 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2940 121),Z6909,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z499,(R Z4106 u120 120),Z499,Z499⟩,⟨(R u91 Z1385 91),Z4910,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,(R Z6107 u71 71),Z2207,Z2207⟩,⟨(R u110 Z3194 110),(R Z7120 u71 71),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R u16 Z685 16),Z4274,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1539,Z5141,Z1539,Z1539⟩,⟨Z2401,Z6497,Z2401,Z2401⟩,⟨Z3390,Z7353,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z945 27),Z4552,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 Z1850 116),(R Z5488 u22 22),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2700,Z6769,Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3883,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1244 88),(R Z4758 u8 8),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2044,Z5986,Z2044,Z2044⟩,⟨(R u121 Z2974 121),(R Z6958 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4138,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),Z4981,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2265 108),(R Z6151 u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3268,(R Z7164 u71 71),Z3268,Z3268⟩⟩,⟨⟨(R u16 Z727 16),(R Z4332 u22 22),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1565 27),Z5180,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u16 Z2444 16),Z6536,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3472,Z7513,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1013 u52 52),Z4618,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1880 37),Z5599,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2784,Z6834,Z2784,Z2784⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4004 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1318,(R Z4781 u8 8),Z1318,Z1318⟩,⟨Z2117,(R Z6029 u71 71),Z2117,Z2117⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7011,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4178,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1476,Z5064,Z1476,Z1476⟩,⟨(R u37 Z2296 37),Z6201,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3284,Z7239,Z3284,Z3284⟩⟩,⟨⟨(R u16 Z781 16),(R Z4408 u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1616 16),Z5248,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2547,Z6589,Z2547,Z2547⟩,⟨Z3522,(R Z7545 u128 128),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3811,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u21 Z1053 21),Z4670,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1903 101),Z5714,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R (R Z2881 u24 24) u52 52) u55 55),(R Z6877 u128 128),(R (R (R Z2881 u24 24) u52 52) u55 55),(R (R (R Z2881 u24 24) u52 52) u55 55)⟩⟩,⟨⟨Z455,(R Z4040 u8 8),Z455,Z455⟩,⟨Z1356,(R Z4857 u8 8),Z1356,Z1356⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6069,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z3132 121),(R Z7057 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z647,Z4214,Z647,Z647⟩,⟨Z1513,(R Z5099 u22 22),Z1513,Z1513⟩,⟨(R u110 Z2370 110),Z6264,(R u110 Z2370 110),(R u110 Z2370 110)⟩,⟨Z3351,(R Z7271 u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z840 1),Z4464,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1712,Z5366,Z1712,Z1712⟩,⟨(R u116 Z2580 116),(R Z6707 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3591,Z7724,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3603,Z7738,(R u1 Z7 1)⟩,⟨Z883,Z4480,Z883,Z883⟩,⟨(R Z1737 u38 38),(R Z5412 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2585,Z6720,Z2585,Z2585⟩⟩,⟨⟨(R Z162 u8 8),Z3828,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4688,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1935 101),(R Z5728 u120 120),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2926 57),(R Z6890 u71 71),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z472,Z4050,Z472,Z472⟩,⟨(R u27 Z1365 27),(R Z4866 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u110 Z2161 110),Z6082,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z3144 121),(R Z7065 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z669,(R Z4238 u120 120),Z669,Z669⟩,⟨(R Z1525 u22 22),Z5116,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u110 Z2376 110),Z6358,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3372,Z7310,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7816 u128 128),(R u65 Z28 65)⟩,⟨Z927,Z4530,Z927,Z927⟩,⟨Z1815,(R Z5454 u22 22),Z1815,Z1815⟩,⟨(R u116 Z2682 116),(R (R Z6747 u71 71) u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z186,Z3864,Z186,Z186⟩,⟨(R u119 (R u88 Z1181 88) 119),Z4730,(R u119 (R u88 Z1181 88) 119),(R u119 (R u88 Z1181 88) 119)⟩,⟨(R u101 Z1995 101),(R Z5957 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2946,Z6922,Z2946,Z2946⟩⟩,⟨⟨Z508,Z4118,Z508,Z508⟩,⟨(R u91 Z1392 91),Z4925,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2254 108),(R Z6130 u71 71),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z3206 u128 128),(R Z7129 u71 71),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z705,(R Z4300 u120 120),Z705,Z705⟩,⟨Z1544,Z5154,Z1544,Z1544⟩,⟨Z2417,Z6503,Z2417,Z2417⟩,⟨Z3432,Z7362,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z973 91),Z4580,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1855 108),(R (R Z5504 u22 22) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u119 (R u101 Z2729 101) 119),(R Z6778 u128 128),(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨Z285,(R Z3982 u8 8),Z285,Z285⟩,⟨(R (R u88 Z1253 88) u120 120),(R Z4768 u8 8),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨(R Z2061 u120 120),Z5994,(R Z2061 u120 120),(R Z2061 u120 120)⟩,⟨(R u121 Z2979 121),Z6989,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4150,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),Z5005,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2270 108),(R (R Z6166 u71 71) u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3273,Z7179,Z3273,Z3273⟩⟩,⟨⟨Z739,(R Z4352 u22 22),Z739,Z739⟩,⟨(R u91 Z1584 91),(R Z5193 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2466 108),Z6560,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3495,Z7522,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3775,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1021 88),Z4642,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1891 101),Z5610,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2802 u120 120),Z6843,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R Z4014 u8 8),(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,⟨Z1330,(R (R Z4805 u8 8) u22 22),Z1330,Z1330⟩,⟨(R (R Z2140 u44 44) u46 46),Z6040,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7035 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u108 Z611 108),Z4190,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1496,Z5075,Z1496,Z1496⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6221,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3322,Z7248,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z790 16),Z4428,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u88 Z1643 88),(R Z5317 u22 22),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2561,(R Z6598 u128 128),Z2561,Z2561⟩,⟨Z3564,Z7689,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R Z7747 u128 128),(R u1 Z16 1)⟩,⟨Z897,Z4504,Z897,Z897⟩,⟨Z1761,(R Z5433 u22 22),Z1761,Z1761⟩,⟨Z2594,Z6726,Z2594,Z2594⟩⟩,⟨⟨(R Z166 u8 8),Z3833,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1134 88),Z4704,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z5737,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2931 121),(R Z6896 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z481,(R Z4064 u22 22),Z481,Z481⟩,⟨(R u27 Z1374 27),(R (R Z4885 u8 8) u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2193 u44 44),(R Z6097 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3158,(R Z7086 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z673 16),Z4250,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1531,Z5121,Z1531,Z1531⟩,⟨(R u110 Z2380 110),Z6366,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3378,(R Z7319 u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,(R Z4538 u120 120),Z931,Z931⟩,⟨Z1822,(R Z5472 u22 22),Z1822,Z1822⟩,⟨(R u116 Z2693 116),Z6754,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z190,Z3874,Z190,Z190⟩,⟨(R u88 Z1230 88),(R Z4738 u8 8),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2019,Z5965,Z2019,Z2019⟩,⟨(R u57 Z2951 57),Z6929,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,⟨(R u27 Z1397 27),(R Z4953 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),(R Z6136 u71 71),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u119 Z3251 119),(R Z7137 u71 71),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u110 Z715 110),Z4310,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1548,(R Z5168 u120 120),Z1548,Z1548⟩,⟨Z2430,Z6522,Z2430,Z2430⟩,⟨Z3443,Z7372,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z982 91),Z4596,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z1859 108),(R Z5508 u22 22),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u119 (R u101 Z2740 101) 119),Z6798,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨Z296,(R Z3988 u8 8),Z296,Z296⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4772 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2067 57),Z6000,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6996,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4158,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1446,Z5039,Z1446,Z1446⟩,⟨(R u108 Z2274 108),Z6178,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3277,(R Z7187 u128 128),Z3277,Z3277⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z4360 u22 22),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1591 91),(R Z5215 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2493 57),(R Z6568 u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3510,(R Z7530 u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3784,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1027 88),Z4652,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1895 101),(R Z5659 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u119 Z2850 119),Z6851,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4022 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1347,(R (R Z4812 u8 8) u22 22),Z1347,Z1347⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6062,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 Z3106 57),(R Z7043 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z628,Z4202,Z628,Z628⟩,⟨Z1501,(R Z5089 u22 22),Z1501,Z1501⟩,⟨(R u101 Z2322 101),Z6249,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3327,(R Z7256 u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4444,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5324 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2568 116),Z6612,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3572,Z7697,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7771,(R u65 Z20 65)⟩,⟨(R Z906 u22 22),Z4514,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1773,(R Z5444 u22 22),Z1773,Z1773⟩,⟨(R u116 Z2623 116),(R Z6732 u71 71),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z175,Z3841,Z175,Z175⟩,⟨Z1138,(R Z4714 u120 120),Z1138,Z1138⟩,⟨(R u37 Z1959 37),(R Z5770 u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2936 121),Z6906,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z485,Z4080,Z485,Z485⟩,⟨(R u91 Z1381 91),Z4907,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2201 108),(R Z6102 u71 71),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R Z3183 u46 46),(R (R Z7094 u71 71) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z679,Z4266,Z679,Z679⟩,⟨Z1535,Z5129,Z1535,Z1535⟩,⟨Z2388,Z6493,Z2388,Z2388⟩,⟨Z3385,Z7348,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,Z4546,Z935,Z935⟩,⟨(R u108 Z1846 108),(R Z5480 u22 22),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2697 116),Z6761,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3880,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u88 Z1238 88),(R (R Z4753 u8 8) u22 22),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5973,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2955 57),Z6951,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4132 u22 22),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1401 27),(R Z4960 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2262 108),(R Z6140 u71 71),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3265,(R Z7147 u71 71),Z3265,Z3265⟩⟩,⟨⟨Z724,(R Z4324 u22 22),Z724,Z724⟩,⟨(R u27 Z1558 27),Z5175,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,(R Z6531 u128 128),Z2434,Z2434⟩,⟨Z3469,(R Z7391 u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,Z4612,Z1003,Z1003⟩,⟨(R u116 Z1863 116),(R Z5568 u120 120),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6829,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z3996 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4777 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2083 57),(R Z6025 u128 128),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7004,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4172,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u21 Z1456 21),Z5061,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z2290 37),Z6194,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3281,Z7210,Z3281,Z3281⟩⟩,⟨⟨(R Z776 u71 71),(R Z4368 u22 22),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1598 91),(R Z5220 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),Z6572,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3517,(R Z7538 u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3791,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 (R u88 Z1033 88) 116),Z4664,(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u101 Z1899 101),Z5709,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R u119 Z2856 119) u120 120),Z6860,(R (R u119 Z2856 119) u120 120),(R (R u119 Z2856 119) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4034 u8 8) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,(R Z4831 u8 8),Z1353,Z1353⟩,⟨(R u110 Z2150 110),Z6066,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u57 Z3118 57),(R Z7050 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4208,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1507,(R Z5094 u22 22),Z1507,Z1507⟩,⟨(R u110 Z2367 110),Z6257,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3339,(R Z7264 u128 128),Z3339,Z3339⟩⟩,⟨⟨Z830,Z4458,Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5345,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2574,(R Z6628 u128 128),Z2574,Z2574⟩,⟨Z3578,Z7707,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R Z7790 u128 128),(R u65 Z24 65)⟩,⟨Z914,Z4522,Z914,Z914⟩,⟨Z1791,(R (R Z5450 u22 22) u120 120),Z1791,Z1791⟩,⟨(R u116 Z2675 116),(R Z6739 u71 71),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z180,Z3860,Z180,Z180⟩,⟨Z1148,Z4722,Z1148,Z1148⟩,⟨(R u37 Z1973 37),Z5918,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2941 121),Z6912,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z501,(R Z4108 u120 120),Z501,Z501⟩,⟨(R u91 Z1387 91),Z4911,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2214,(R Z6113 u71 71),Z2214,Z2214⟩,⟨(R u110 Z3201 110),(R Z7123 u71 71),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z688,Z4282,Z688,Z688⟩,⟨Z1540,Z5142,Z1540,Z1540⟩,⟨Z2404,Z6498,Z2404,Z2404⟩,⟨Z3412,Z7354,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z947 27),Z4564,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1851,(R (R Z5490 u22 22) u120 120),Z1851,Z1851⟩,⟨(R u37 Z2706 37),Z6770,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3891,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u88 Z1248 88),(R Z4759 u8 8),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2055,Z5987,Z2055,Z2055⟩,⟨(R u121 Z2975 121),Z6982,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4140,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z4982,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2266 108),(R Z6157 u71 71),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3269,(R (R Z7166 u71 71) u128 128),Z3269,Z3269⟩⟩,⟨⟨(R u16 Z728 16),(R Z4336 u22 22),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1566 27),(R Z5187 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u16 Z2445 16),Z6538,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3475,Z7514,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,⟨(R (R Z1014 u24 24) u52 52),Z4620,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u37 Z1885 37),Z5601,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,Z6836,Z2788,Z2788⟩⟩,⟨⟨(R u88 Z391 88),(R Z4006 u8 8),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1319,(R Z4782 u8 8),Z1319,Z1319⟩,⟨Z2126,(R Z6030 u71 71),Z2126,Z2126⟩,⟨Z3052,Z7013,Z3052,Z3052⟩⟩,⟨⟨(R u108 Z600 108),Z4180,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1477,Z5066,Z1477,Z1477⟩,⟨(R Z2299 u46 46),Z6202,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3289,Z7240,Z3289,Z3289⟩⟩,⟨⟨(R u16 Z783 16),Z4410,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1619,Z5261,Z1619,Z1619⟩,⟨Z2548,Z6590,Z2548,Z2548⟩,⟨Z3524,Z7558,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨(R u21 Z1057 21),Z4672,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1904 101),Z5718,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R (R Z2882 u24 24) u52 52) u55 55),(R Z6882 u128 128),(R (R (R Z2882 u24 24) u52 52) u55 55),(R (R (R Z2882 u24 24) u52 52) u55 55)⟩⟩,⟨⟨Z459,(R Z4042 u8 8),Z459,Z459⟩,⟨Z1357,(R Z4860 u8 8),Z1357,Z1357⟩,⟨(R u108 Z2157 108),Z6070,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3136 121),(R Z7058 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z657,Z4215,Z657,Z657⟩,⟨Z1519,(R Z5100 u22 22),Z1519,Z1519⟩,⟨(R u110 Z2371 110),Z6274,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3352,Z7284,Z3352,Z3352⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4466,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1726,Z5375,Z1726,Z1726⟩,⟨(R u116 Z2581 116),(R Z6713 u71 71),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3593,(R Z7726 u128 128),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35078 ok35078)
