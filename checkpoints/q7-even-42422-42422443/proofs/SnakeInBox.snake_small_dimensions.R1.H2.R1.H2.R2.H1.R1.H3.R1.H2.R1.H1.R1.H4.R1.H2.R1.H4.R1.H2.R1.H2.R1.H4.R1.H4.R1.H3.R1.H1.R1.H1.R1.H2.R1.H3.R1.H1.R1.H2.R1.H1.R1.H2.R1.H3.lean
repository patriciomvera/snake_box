import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s22600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116994971498381370) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 1062947929356861476) (lf 3154452519) (lf 3154452519)) (node (lf 12544308438262509879316) (lf 8707601874500905631764) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8389615675)) (node (node (lf 1155211) (lf 136350985551916) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 8707493781512778776584) (lf 1450033) (lf 1450033)) (node (lf 139103053717661) (lf 8707863086577828479002) (lf 139103053717661) (lf 139103053717661)) (lf 141304359002337)) (node (node (lf 10671546515) (lf 8265105201110486532124) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 6493893502061884063756) (lf 12416622745) (lf 12416622745)) (node (lf 129757741858980) (lf 140753461313646) (lf 129757741858980) (lf 129757741858980)) (lf 3359035)) (node (node (lf 34636696870927) (lf 1112467182413004808) (lf 34636696870927) (lf 34636696870927)) (node (lf 141300197695665) (lf 9445723834631716569100) (lf 141300197695665) (lf 141300197695665)) (lf 7449976881) (lf 3383707))) (node (node (node (lf 1335443) (lf 139651399639166) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 16577822828) (lf 3288670245) (lf 3288670245)) (node (lf 14430150809) (lf 1062930883168141332) (lf 14430150809) (lf 14430150809)) (lf 70926889361469)) (node (node (lf 9961448981879698046982) (lf 139650460008506) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466419) (lf 7674512142180183867400) (lf 1466419) (lf 1466419)) (node (lf 140202833862815) (lf 8781442902787499622436) (lf 140202833862815) (lf 140202833862815)) (lf 3416479)) (node (node (lf 10268893333) (lf 7822257249148155150376) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026781) (lf 8781316788803793485836) (lf 35738222026781) (lf 35738222026781)) (node (lf 843817) (lf 8781713125362212110384) (lf 843817) (lf 843817)) (lf 3227975)) (node (node (lf 122606218043535) (lf 806225706555179020) (lf 122606218043535) (lf 122606218043535)) (node (lf 13960290440) (lf 6493947546356924235790) (lf 13960290440) (lf 13960290440)) (lf 958515) (lf 15033524320))) (node (node (node (lf 10000343173) (lf 1135043454868357240) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350181) (lf 120952453644339) (lf 33538393350181) (lf 33538393350181)) (node (lf 1117015867253129368) (lf 8707863083279293595668) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 1153060609204256988)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (node (lf 828761849185206420) (lf 8191093033839028895752) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 141302345490653) (lf 8781713118765142343716) (lf 141302345490653) (lf 141302345490653)) (lf 3211535)) (node (node (lf 85232590957988797898440714) (lf 1117002670294368300) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570745373) (lf 96766418878476) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943843) (lf 8191345275000580702288) (lf 16040943843) (lf 16040943843)) (lf 3408215)) (node (node (lf 123158188490904) (lf 936847138313863182) (lf 123158188490904) (lf 123158188490904)) (node (lf 15906611405) (lf 114358739402766) (lf 15906611405) (lf 15906611405)) (lf 9224480056518695862450) (lf 1134990678310223896))) (node (node (node (lf 1188963496369373188) (lf 117658348077086) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129754184655012) (lf 1062971569863491678) (lf 129754184655012) (lf 129754184655012)) (node (lf 1810525) (lf 8117360110635189665818) (lf 1810525) (lf 1810525)) (lf 70927023841377)) (node (node (lf 99516071190661) (lf 7084324429206577840156) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466535) (lf 8707655911099364409352) (lf 1466535) (lf 1466535)) (node (lf 2105569) (lf 17180917820) (lf 2105569) (lf 2105569)) (lf 3522847)) (node (node (lf 51129237020685) (lf 1035953272043389028) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325103) (lf 990868890009960460) (lf 12819325103) (lf 12819325103)) (lf 9298226494919463764140) (lf 3359091)) (node (node (lf 125906229436579) (lf 10335182874) (lf 125906229436579) (lf 125906229436579)) (node (lf 123159329734856) (lf 8707854072781503954958) (lf 123159329734856) (lf 123159329734856)) (lf 16443416757) (lf 1116999921515298860)))) (node (node (node (node (lf 1106053) (lf 1008911878976176192) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 12013928496) (lf 11342766243) (lf 11342766243)) (node (lf 16443482325) (lf 9932603412) (lf 16443482325) (lf 16443482325)) (lf 16980599019)) (node (node (lf 24740957888517) (lf 13423247412) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362477613) (lf 5682236760618164142088) (lf 4362477613) (lf 4362477613)) (node (lf 9298167940976811278492) (lf 96768029491236) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224751841)) (node (node (lf 14429642887) (lf 9298167905236374257692) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 8707502790911056789516) (lf 12416524441) (lf 12416524441)) (node (lf 1892455) (lf 999895880608301104) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 10671579287) (lf 806234502379896840) (lf 10671579287) (lf 10671579287)) (node (lf 1728707) (lf 8781713105571002810380) (lf 1728707) (lf 1728707)) (lf 8657952849) (lf 13087604776))) (node (node (node (lf 1089541) (lf 1135023663659057236) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 16577839214) (lf 92919941079177) (lf 92919941079177)) (node (lf 16711868569) (lf 1062930883168223252) (lf 16711868569) (lf 16711868569)) (lf 114852675792889672658288700)) (node (node (lf 81605370723245044522893318) (lf 138551351017536) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 417811) (lf 8781316786604770230280) (lf 417811) (lf 417811)) (node (lf 1144037465621479582) (lf 990882084149575716) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178761)) (node (node (lf 12416393365) (lf 1035937876733116456) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 693631312455745548) (lf 68723570860085) (lf 68723570860085)) (node (lf 8120999977) (lf 1071977664975962172) (lf 8120999977) (lf 8120999977)) (lf 3195211)) (node (node (lf 12953313437) (lf 1112503466565697548) (lf 12953313437) (lf 12953313437)) (node (lf 1794253) (lf 8707556835206096961550) (lf 1794253) (lf 1794253)) (lf 2056437) (lf 15436636262))) (node (node (node (lf 11074183301) (lf 92369446043676) (lf 11074183301) (lf 11074183301)) (node (lf 59927477755949) (lf 135805524607046) (lf 59927477755949) (lf 59927477755949)) (node (lf 6241869851) (lf 9445804903823055896596) (lf 6241869851) (lf 6241869851)) (lf 141304358985951)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 96766150443016) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843423) (lf 114361021104176) (lf 1843423) (lf 1843423)) (lf 3227925)) (node (node (lf 8043492070650799079562) (lf 9297996781644673400884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 95509714816837451367415836) (lf 120955675049996) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315693613) (lf 8781650092559614853200) (lf 7315693613) (lf 7315693613)) (lf 3162463)) (node (node (lf 1351717) (lf 806234503185203220) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 7674638246268285353998) (lf 5436465223) (lf 5436465223)) (lf 8121131061) (lf 109964250284060))) (node (node (node (lf 92919001325703) (lf 94569274638376) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026184060943) (lf 1153052358504087662) (lf 61026184060943) (lf 61026184060943)) (node (lf 68725987057693) (lf 990876586591354906) (lf 68725987057693) (lf 68725987057693)) (lf 8658083905)) (node (node (lf 7822230220957885309074) (lf 9297933718055750565916) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1368215) (lf 8117504215927661133832) (lf 1368215) (lf 1368215)) (node (lf 15504007331) (lf 15838576710) (lf 15504007331) (lf 15504007331)) (lf 3375405)) (node (node (lf 10537361549) (lf 9298185950421209350228) (lf 10537361549) (lf 10537361549)) (node (lf 17114325167) (lf 999876089399001100) (lf 17114325167) (lf 17114325167)) (lf 7449960495) (lf 3252619)) (node (node (lf 99517145063557) (lf 84667093377050) (lf 99517145063557) (lf 99517145063557)) (node (lf 15034097864) (lf 9445804900524521013262) (lf 15034097864) (lf 15034097864)) (lf 974935) (lf 963869285632622644)))) (node (node (node (node (lf 1597573) (lf 1144019867797536832) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 573491) (lf 11745419427) (lf 11745419427)) (node (lf 52232641470535) (lf 129752305074196) (lf 52232641470535) (lf 52232641470535)) (lf 17114816731)) (node (node (lf 9887652997285959254020) (lf 138550545711156) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751783081) (lf 7674485120582419595272) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825498701911) (lf 120957285662756) (lf 69825498701911) (lf 69825498701911)) (lf 1157564759124213952)) (node (node (lf 31337759285257) (lf 9298275991627431346204) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 6051198665889813790732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135255904018658) (lf 8191291214212866113584) (lf 135255904018658) (lf 135255904018658)) (lf 3178821)) (node (node (lf 10671546511) (lf 74771488727048) (lf 10671546511) (lf 10671546511)) (node (lf 21744091140) (lf 6051198666989325418510) (lf 21744091140) (lf 21744091140)) (lf 893009) (lf 13087703092))) (node (node (node (lf 73733) (lf 1144031962425442390) (lf 73733) (lf 73733)) (node (lf 101716168319113) (lf 1112510066051481648) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295834777) (lf 8191291198819703324692) (lf 14295834777) (lf 14295834777)) (lf 141304224719085)) (node (node (lf 95668115988618) (lf 16644636792) (lf 95668115988618) (lf 95668115988618)) (node (lf 1466515) (lf 8191047997842755108872) (lf 1466515) (lf 1466515)) (node (lf 53332690051153) (lf 8707800041680603316260) (lf 53332690051153) (lf 53332690051153)) (lf 3326217)) (node (node (lf 12416393365) (lf 9150620980841263448104) (lf 12416393365) (lf 12416393365)) (node (lf 35738221977645) (lf 8781343810401557757964) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315742819) (lf 1062963868517138502) (lf 7315742819) (lf 7315742819)) (lf 3342667)) (node (node (lf 12953297049) (lf 1112518859728715788) (lf 12953297049) (lf 12953297049)) (node (lf 1925315) (lf 8117306060842591354894) (lf 1925315) (lf 1925315)) (lf 2056439) (lf 17046790270))) (node (node (node (lf 4764852231) (lf 13423050780) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 999913472794427443) (lf 59926403915789) (lf 59926403915789)) (node (lf 16846135515) (lf 9445471640749164757018) (lf 16846135515) (lf 16846135515)) (lf 140204578824415)) (node (node (lf 46732801155093) (lf 900818891721572376) (lf 46732801155093) (lf 46732801155093)) (node (lf 417815) (lf 120955406614536) (lf 417815) (lf 417815)) (node (lf 15101305041) (lf 130853695766576) (lf 15101305041) (lf 15101305041)) (lf 3490073)) (node (node (lf 1286173) (lf 9298023806540972556346) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 140746884644876) (lf 8523358271) (lf 8523358271)) (node (lf 139104127590605) (lf 8707863122861712195676) (lf 139104127590605) (lf 139104127590605)) (lf 3440993)) (node (node (lf 55528894341157) (lf 81367887405076) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 8781442890692871716878) (lf 6375989319) (lf 6375989319)) (lf 16980582645) (lf 1134993976845107230))) (node (node (node (lf 756688309476966532) (lf 125355600674856) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015240155279) (lf 5682227753418909384712) (lf 105015240155279) (lf 105015240155279)) (node (lf 12839492374438441861148) (lf 1062934181703106586) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658067553)) (node (node (lf 2080579607) (lf 900818891990007836) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 8707854069482969071624) (lf 4362543157) (lf 4362543157)) (node (lf 893029) (lf 122059750096976) (lf 893029) (lf 893029)) (lf 3375413)) (node (node (lf 121506572230797) (lf 135798813253640) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268288241712) (lf 8117504218126684389388) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139654017663206) (lf 3539321)) (node (node (lf 125906229502117) (lf 999883785980239898) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430134419) (lf 7674539170375017906196) (lf 14430134419) (lf 14430134419)) (lf 2023639) (lf 1116999922052169780)))) (node (node (node (node (lf 1597575) (lf 125357748478052) (lf 1597575) (lf 1597575)) (node (lf 15503515783) (lf 16577593424) (lf 15503515783) (lf 15503515783)) (node (lf 122609976631447) (lf 8191147083631627206676) (lf 122609976631447) (lf 122609976631447)) (lf 70926889607261)) (node (node (lf 918828892453707914) (lf 125356808634426) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318457409704) (lf 9445372551661757775880) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232909938719) (lf 7674638258362913259556) (lf 52232909938719) (lf 52232909938719)) (lf 3195139)) (node (node (lf 1261038683667218440) (lf 7822176178857304195102) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 137451504287898) (lf 666609715362562060) (lf 137451504287898) (lf 137451504287898)) (node (lf 843877) (lf 8707854091473201627184) (lf 843877) (lf 843877)) (lf 3293509)) (node (node (lf 14966841503) (lf 999873890375589896) (lf 14966841503) (lf 14966841503)) (node (lf 1468229558850871302) (lf 7674512145478718750734) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1056849) (lf 1638539))) (node (node (node (lf 2483200005) (lf 1144037459983581280) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 129754385449020) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1117015867253227720) (lf 8191345242015231868948) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 1153060609606975724)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 6493992579054663139336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1585337444088922204) (lf 8781641061171104284708) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3260685)) (node (node (lf 1269787) (lf 7084387488397454164012) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 738667309400621068) (lf 68723839311917) (lf 68723839311917)) (node (lf 13355992209000642732130) (lf 1071977664975962182) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3260753)) (node (node (lf 123155906789528) (lf 806234502782550030) (lf 123155906789528) (lf 123155906789528)) (node (lf 1053962173263921290) (lf 9445471634152094990350) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 2056371) (lf 109961364463640))) (node (node (node (lf 11208302727) (lf 125354795368476) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 1112519963803762768) (lf 130304007577765) (lf 130304007577765)) (node (lf 14967070875) (lf 120956614574106) (lf 14967070875) (lf 14967070875)) (lf 9445881521099733975230)) (node (node (lf 83418980840616371454885892) (lf 6641584557038233780252) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515687) (lf 792708305905909768) (lf 1515687) (lf 1515687)) (node (lf 15101305041) (lf 14764703804) (lf 15101305041) (lf 15101305041)) (lf 3244315)) (node (node (lf 33537051025421) (lf 9150611983537613340730) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575611) (lf 8191147079233580695564) (lf 12953575611) (lf 12953575611)) (node (lf 1135037413930598604) (lf 9445795936206219739228) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3244397)) (node (node (lf 95119098552483) (lf 1112503467102568468) (lf 95119098552483) (lf 95119098552483)) (node (lf 6375989263) (lf 8117504219226196017166) (lf 6375989263) (lf 6375989263)) (lf 16980549861) (lf 878304193461829676))) (node (node (node (lf 900812294652502148) (lf 98967589650476) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458745999) (lf 630578719320277000) (lf 131404458745999) (lf 131404458745999)) (node (lf 139103053766869) (lf 8707800036183045177370) (lf 139103053766869) (lf 139103053766869)) (lf 8658034753)) (node (node (lf 5838659591) (lf 1026930676673052700) (lf 5838659591) (lf 5838659591)) (node (lf 3825541145) (lf 9445732839631948070920) (lf 3825541145) (lf 3825541145)) (node (lf 130307497681061) (lf 129757136912476) (lf 130307497681061) (lf 130307497681061)) (lf 3359031)) (node (node (lf 121506572181645) (lf 16576462899) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575601) (lf 9445669791436188024844) (lf 12953575601) (lf 12953575601)) (lf 1144045712696983726) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 936838887815667748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6241820755) (lf 90169885884436) (lf 6241820755) (lf 6241820755)) (lf 17249018041) (lf 954865384912748602))))) (node (node (node (node (node (lf 155655) (lf 109964048818240) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 1112518861339328548) (lf 6912548903) (lf 6912548903)) (node (lf 14832804051) (lf 8781388850795878055956) (lf 14832804051) (lf 14832804051)) (lf 8523833451)) (node (node (lf 1171595) (lf 138550008840236) (lf 1171595) (lf 1171595)) (node (lf 26941189365801) (lf 8781280757807751200776) (lf 26941189365801) (lf 26941189365801)) (node (lf 9298167940976811344076) (lf 8781713113267584204826) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304359002305)) (node (node (lf 14429642899) (lf 9371909845535072895004) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 7674485122781442850828) (lf 16711622837) (lf 16711622837)) (node (lf 134155788370084) (lf 1062946276330930224) (lf 134155788370084) (lf 134155788370084)) (lf 3522875)) (node (node (lf 52228882915343) (lf 666607515064238088) (lf 52228882915343) (lf 52228882915343)) (node (lf 17248559289) (lf 8707863078881247084556) (lf 17248559289) (lf 17248559289)) (lf 1056879) (lf 13087506460))) (node (node (node (lf 1597587) (lf 963886877818667092) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 15972810803) (lf 2751766537) (lf 2751766537)) (node (lf 16711950551) (lf 936830091722801172) (lf 16711950551) (lf 16711950551)) (lf 68726792364093)) (node (node (lf 9961593097067773902854) (lf 13423345728) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 434227) (lf 8117233999950018412552) (lf 434227) (lf 434227)) (node (lf 140202699579551) (lf 990882084149493796) (lf 140202699579551) (lf 140202699579551)) (lf 3514795)) (node (node (lf 10268893321) (lf 954873083440300072) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311931) (lf 6051225687487578062860) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121016361) (lf 120952453644348) (lf 8121016361) (lf 8121016361)) (lf 3260743)) (node (node (lf 122608365592719) (lf 12013633548) (lf 122608365592719) (lf 122608365592719)) (node (lf 876635) (lf 693632411967373326) (lf 876635) (lf 876635)) (lf 1007667) (lf 15033983072))) (node (node (node (lf 11074084997) (lf 1144050654123114616) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 135804450734150) (lf 26941055082509) (lf 26941055082509)) (node (lf 1117015867118911640) (lf 8781650059574266019860) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023726687)) (node (node (lf 14161207443) (lf 139653010145376) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 8707601867903835865096) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101321437) (lf 9445804912619148918820) (lf 15101321437) (lf 15101321437)) (lf 3244303)) (node (node (lf 102815008792731) (lf 7084387492795500675124) (lf 102815008792731) (lf 102815008792731)) (node (lf 95507501207548606221221916) (lf 9395732492) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16846282987) (lf 8707854109065387671632) (lf 16846282987) (lf 16846282987)) (lf 3178845)) (node (node (lf 10699552943005363372067) (lf 936826795805245454) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 14832738445) (lf 120955809267726) (lf 14832738445) (lf 14832738445)) (lf 2007157) (lf 774704907143184412))) (node (node (node (lf 1188972292462395396) (lf 123155906297886) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129754184654988) (lf 1112518865231642718) (lf 129754184654988) (lf 129754184654988)) (node (lf 53332555817045) (lf 8191147086930162090010) (lf 53332555817045) (lf 53332555817045)) (lf 70927023841345)) (node (node (lf 117110136316053) (lf 900814493943431196) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466519) (lf 1062924286098374664) (lf 1466519) (lf 1466519)) (node (lf 17248821457) (lf 13959299142) (lf 17248821457) (lf 17248821457)) (lf 3359011)) (node (node (lf 51131384569877) (lf 1117018065336205412) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325087) (lf 1062926485121630220) (lf 12819325087) (lf 12819325087)) (lf 1135037413527748780) (lf 3391859)) (node (node (lf 99517413531813) (lf 12013748250) (lf 99517413531813) (lf 99517413531813)) (node (lf 123159329734856) (lf 8781641049076476379150) (lf 123159329734856) (lf 123159329734856)) (lf 991351) (lf 954858787842981934)))) (node (node (node (node (lf 1138821) (lf 1026926277485690944) (lf 1138821) (lf 1138821)) (node (lf 11745435815) (lf 491571) (lf 11745435815) (lf 11745435815)) (node (lf 14832803989) (lf 114359142055956) (lf 14832803989) (lf 14832803989)) (lf 16980599003)) (node (node (lf 1206980094170578948) (lf 116560312827956) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362477609) (lf 78074452492296) (lf 4362477609) (lf 4362477609)) (node (lf 9298154428528259072156) (lf 11006345252) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224751809)) (node (node (lf 7895918115861830975622) (lf 9371954881531346681884) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 8781289767206029213708) (lf 16711622825) (lf 16711622825)) (node (lf 6913024071) (lf 1062946276331012144) (lf 6913024071) (lf 6913024071)) (lf 3375425)) (node (node (lf 10671579279) (lf 12013600776) (lf 10671579279) (lf 10671579279)) (node (lf 1859779) (lf 9445795892225754628108) (lf 1859779) (lf 1859779)) (lf 8657952817) (lf 11543863340))) (node (node (node (lf 872488965) (lf 1144030862913814612) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 17180917811) (lf 97318121824393) (lf 97318121824393)) (node (lf 15101239497) (lf 1071938082557181972) (lf 15101239497) (lf 15101239497)) (lf 141304224768237)) (node (node (lf 96217938911367) (lf 15034024032) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482931) (lf 84671522357256) (lf 1482931) (lf 1482931)) (node (lf 1144037465621446814) (lf 1062939679261245476) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3211529)) (node (node (lf 1253525) (lf 1117002670025932840) (lf 1253525) (lf 1253525)) (node (lf 33539064438813) (lf 7674539165976971395084) (lf 33539064438813) (lf 33539064438813)) (node (lf 991273) (lf 1062971565098647612) (lf 991273) (lf 991273)) (lf 3244363)) (node (node (lf 15100797085) (lf 990890333708189708) (lf 15100797085) (lf 15100797085)) (node (lf 1925325) (lf 90169483231246) (lf 1925325) (lf 1925325)) (lf 2007267) (lf 16644137080))) (node (node (node (lf 1105927) (lf 94568469331996) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 130853897093190) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376087579) (lf 7674584209669826576410) (lf 6376087579) (lf 6376087579)) (lf 141304358887647)) (node (node (lf 46731190509587) (lf 138555109113976) (lf 46731190509587) (lf 46731190509587)) (node (lf 516153) (lf 9127297032) (lf 516153) (lf 516153)) (node (lf 141302345490641) (lf 120958090969136) (lf 141302345490641) (lf 141302345490641)) (lf 3277077)) (node (node (lf 8043618172539944263818) (lf 9298023803242437673012) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 122055186694156) (lf 1564735) (lf 1564735)) (node (lf 13429788191944845590572) (lf 8781713142954398154832) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277151)) (node (node (lf 29139809902627) (lf 9932529684) (lf 29139809902627) (lf 29139809902627)) (node (lf 6376005711) (lf 8117360104038119899150) (lf 6376005711) (lf 6376005711)) (lf 8389566549) (lf 1116978478823964700))) (node (node (node (lf 110512261111943) (lf 102265856147496) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142328850567662002214) (lf 1153057310265835630) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 68725718556701) (lf 1062934181703024666) (lf 68725718556701) (lf 68725718556701)) (lf 70927023611969)) (node (node (lf 7822230218758660702340) (lf 900815593455075356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023591) (lf 8191291192222633558024) (lf 2023591) (lf 2023591)) (node (lf 15772442787) (lf 15972810822) (lf 15772442787) (lf 15772442787)) (lf 3457325)) (node (node (lf 14832345243) (lf 9298185957018279116896) (lf 14832345243) (lf 14832345243)) (node (lf 17114325151) (lf 1062926485121712140) (lf 17114325151) (lf 17114325151)) (lf 8523735143) (lf 3375481)) (node (node (lf 125906229469349) (lf 936833390257528858) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839167571) (lf 84672327663636) (lf 5839167571) (lf 5839167571)) (lf 2040055) (lf 1008905281906409524)))) (node (node (node (node (lf 1138823) (lf 116561655455828) (lf 1138823) (lf 1138823)) (node (lf 15503515811) (lf 13959299123) (lf 15503515811) (lf 15503515811)) (node (lf 12618104422856248672278) (lf 130851816718356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114816699)) (node (node (lf 774704907278172292) (lf 139650057355316) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751766697) (lf 8190993954647226564616) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332690001951) (lf 129753378816036) (lf 53332690001951) (lf 53332690001951)) (lf 1157564758855778496)) (node (node (lf 1261021641035644936) (lf 9372062967922403770396) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 104466155454618) (lf 81373255860236) (lf 104466155454618) (lf 104466155454618)) (node (lf 1108016365720846502) (lf 8707800048277673082928) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195205)) (node (node (lf 14966579351) (lf 936823494652878856) (lf 14966579351) (lf 14966579351)) (node (lf 178127595274244) (lf 81373390077966) (lf 178127595274244) (lf 178127595274244)) (lf 892977) (lf 13087752250))) (node (node (node (lf 1409392645) (lf 1026943869671735392) (lf 1409392645) (lf 1409392645)) (node (lf 101716705222793) (lf 1112518862144634928) (lf 101716705222793) (lf 101716705222793)) (node (lf 16711950537) (lf 8707800032884510294036) (lf 16711950537) (lf 16711950537)) (lf 141304224719069)) (node (node (lf 783713206178758790) (lf 16913072252) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 8707556831907562078216) (lf 1482805) (lf 1482805)) (node (lf 70925010329693) (lf 8781587017975575740452) (lf 70925010329693) (lf 70925010329693)) (lf 3178765)) (node (node (lf 12416393353) (lf 6862999537914772619308) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977629) (lf 90169349013516) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255283307) (lf 1071971067906097222) (lf 8255283307) (lf 8255283307)) (lf 3178833)) (node (node (lf 15101075613) (lf 1071955127001006092) (lf 15101075613) (lf 15101075613)) (node (lf 1925339) (lf 8191093037137563779086) (lf 1925339) (lf 1925339)) (lf 2023651) (lf 17047249022))) (node (node (node (lf 4764917767) (lf 116558702215196) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723149) (lf 1112511167710609488) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832853147) (lf 96767358402586) (lf 14832853147) (lf 14832853147)) (lf 140203773386943)) (node (node (lf 46732801187861) (lf 7895918118056491204636) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 129751499767816) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17248821469) (lf 140749300564016) (lf 17248821469) (lf 17248821469)) (lf 3522841)) (node (node (lf 15944730714125) (lf 8412670162993851039802) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 792710504929165324) (lf 4228341791) (lf 4228341791)) (node (lf 139104127590573) (lf 8781650099156684619868) (lf 139104127590573) (lf 139104127590573)) (lf 3539297)) (node (node (lf 88255274378863047984037892) (lf 81368558493716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731143) (lf 990869989521588238) (lf 7449731143) (lf 7449731143)) (lf 16712114405) (lf 1144001176099864606))) (node (node (node (lf 900803497552822404) (lf 126455112319016) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458762415) (lf 6051162634893771505672) (lf 131404458762415) (lf 131404458762415)) (node (lf 12839492372788973043740) (lf 1071941381092065306) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8658067521)) (node (node (lf 5838675991) (lf 7084387479601361141788) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 8781641045777941495816) (lf 3825639465) (lf 3825639465)) (node (lf 958565) (lf 129756331606096) (lf 958565) (lf 958565)) (lf 3391797)) (node (node (lf 10537312397) (lf 98416223772692) (lf 10537312397) (lf 10537312397)) (node (lf 11806492703664705601584) (lf 8191291194421656813580) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 131407344877742) (lf 3187075)) (node (node (lf 125906229436549) (lf 1112518860668239898) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698569875) (lf 8117261028144852451348) (lf 14698569875) (lf 14698569875)) (lf 13872528070710259515448) (lf 1135006071473012788)))) (node (node (node (node (lf 1204363) (lf 126457260105830) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 14764703795) (lf 1384489) (lf 1384489)) (node (lf 1108007568553951382) (lf 8707655917696434176020) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926889558109)) (node (node (lf 7527046286980775231620) (lf 126456320278586) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 5682263782215928414216) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825364418591) (lf 8117360116132747804708) (lf 69825364418591) (lf 69825364418591)) (lf 3227907)) (node (node (lf 1261038683667202056) (lf 9150539910550412492830) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1126004372998078618) (lf 7674512144379207122956) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8121016421) (lf 8781641067768174051376) (lf 8121016421) (lf 8121016421)) (lf 3342661)) (node (node (lf 87421577519247) (lf 1071955126732570632) (lf 87421577519247) (lf 87421577519247)) (node (lf 1468229559387742214) (lf 8117234003248553295886) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1056817) (lf 1638595))) (node (node (node (lf 172037) (lf 1117018061242564708) (lf 172037) (lf 172037)) (node (lf 828759099802173576) (lf 130853897093180) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1008923978503880856) (lf 8707854076080038838292) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1153060609606975708)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 738665109706276872) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1585337444088922192) (lf 9445723847825856102436) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3293453)) (node (node (lf 32437673631771) (lf 9297996777246626889772) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661785629) (lf 7674584201973245181964) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040960235) (lf 1153042459476590662) (lf 16040960235) (lf 16040960235)) (lf 3342673)) (node (node (lf 1008911880251736216) (lf 9529876494) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 14832771277) (lf 96766553096206) (lf 14832771277) (lf 14832771277)) (lf 1859795) (lf 963853892469833752))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 1153057308252569680) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569883) (lf 129752707727386) (lf 14698569883) (lf 14698569883)) (lf 9445881518900173848766)) (node (node (lf 99516071190675) (lf 900812294920142876) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515671) (lf 7674638242969750470664) (lf 1515671) (lf 1515671)) (node (lf 17248821469) (lf 14898937916) (lf 17248821469) (lf 17248821469)) (lf 3326235)) (node (node (lf 51129237069837) (lf 954873085050912832) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575599) (lf 8707655913298387664908) (lf 12953575599) (lf 12953575599)) (node (lf 1135037413930598572) (lf 9445804943405474496604) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309933)) (node (node (lf 99517145063587) (lf 990873288056397844) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449731087) (lf 8191291195521168441358) (lf 7449731087) (lf 7449731087)) (lf 16980549845) (lf 1008900883859898412))) (node (node (node (lf 106507) (lf 102266124582956) (lf 106507) (lf 106507)) (node (lf 855780697969049742) (lf 7674476113383164837896) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 139103053766813) (lf 8781587012478017601562) (lf 139103053766813) (lf 139103053766813)) (lf 70926620958785)) (node (node (lf 10268893331) (lf 1135017067730141212) (lf 10268893331) (lf 10268893331)) (node (lf 8120639529) (lf 5460875833932270125068) (lf 8120639529) (lf 8120639529)) (node (lf 134706081079461) (lf 130856648556636) (lf 134706081079461) (lf 134706081079461)) (lf 3424567)) (node (node (lf 990878240020267148) (lf 135805658841139) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744817) (lf 8191345237617185357836) (lf 141300197744817) (lf 141300197744817)) (lf 909421) (lf 3441021)) (node (node (lf 8412526037914533249156) (lf 936847139790258212) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5704933397) (lf 6493992585651732906004) (lf 5704933397) (lf 5704933397)) (lf 1153058410315284664) (lf 954870335869190202))))) (node (node (node (node (node (lf 286727) (lf 954868683447631936) (lf 286727) (lf 286727)) (node (lf 3154436131) (lf 1071955128611618852) (lf 3154436131) (lf 3154436131)) (node (lf 14295916693) (lf 9445471637450629873684) (lf 14295916693) (lf 14295916693)) (lf 8255266875)) (node (node (lf 1269899) (lf 102266661453876) (lf 1269899) (lf 1269899)) (node (lf 4362477615) (lf 9445363544462503018504) (lf 4362477615) (lf 4362477615)) (node (lf 8265136760400524181660) (lf 9445795899922336022554) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358969537)) (node (node (lf 10671546503) (lf 8412724189696705167388) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 8117206980551277395980) (lf 12953526441) (lf 12953526441)) (node (lf 1099008066820260004) (lf 936845484885590064) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277117)) (node (node (lf 10551960982613777399830) (lf 806225706286743560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559281) (lf 8781650055176219508748) (lf 17248559281) (lf 17248559281)) (lf 909393) (lf 13087522846))) (node (node (node (lf 1597603) (lf 1008922874092453972) (lf 1597603) (lf 1597603)) (node (lf 3288670217) (lf 15973376110) (lf 3288670217) (lf 3288670217)) (node (lf 16711868617) (lf 990873288056553492) (lf 16711868617) (lf 16711868617)) (lf 114852675792889672658419804)) (node (node (lf 9961593105863866925062) (lf 123158187999296) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 483379) (lf 8191020976244990836744) (lf 483379) (lf 483379)) (node (lf 1144037465621479638) (lf 1062939679261163556) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3547567)) (node (node (lf 1253527) (lf 1008916278968844328) (lf 1253527) (lf 1253527)) (node (lf 33539064504365) (lf 84671790792716) (lf 33539064504365) (lf 33539064504365)) (node (lf 991333) (lf 130849266253884) (lf 991333) (lf 991333)) (lf 3342663)) (node (node (lf 8191210140077751713934) (lf 16577036300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1486246157188972554) (lf 7674539167076483022862) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 111830139851395718072385586) (lf 15301959780))) (node (node (node (lf 10000375941) (lf 1144052853146370172) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 122052099489843) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794139) (lf 8781713109969049321492) (lf 1794139) (lf 1794139)) (lf 115457138711704186634747966)) (node (node (lf 14161240211) (lf 126459138850916) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319124) (lf 8781388844198808289288) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101321425) (lf 11811651632) (lf 15101321425) (lf 15101321425)) (lf 3326223)) (node (node (lf 120407194837147) (lf 8412553066105004310580) (lf 120407194837147) (lf 120407194837147)) (node (lf 95509714830349899919687724) (lf 9395814412) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1941613) (lf 8781641085360360095824) (lf 1941613) (lf 1941613)) (lf 3195229)) (node (node (lf 11208532131) (lf 1062947927880466446) (lf 11208532131) (lf 11208532131)) (node (lf 15906480269) (lf 129751902421006) (lf 15906480269) (lf 15906480269)) (lf 8389599349) (lf 878296495806578716))) (node (node (node (lf 1188972293469052934) (lf 136350046027806) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 129753983254668) (lf 1071986465699643500) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725987057749) (lf 8707655920994969059354) (lf 68725987057749) (lf 68725987057749)) (lf 8658083961)) (node (node (lf 6641530511650192507012) (lf 8264916049926136627228) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564839) (lf 1071931485487333384) (lf 1564839) (lf 1564839)) (node (lf 7181459491) (lf 14764703814) (lf 7181459491) (lf 7181459491)) (lf 3457315)) (node (node (lf 51131384569869) (lf 1117019164847833190) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325179) (lf 1071933684510588940) (lf 17114325179) (lf 17114325179)) (lf 1957999) (lf 3424627)) (node (node (lf 95119098552453) (lf 792718200235491354) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027423944) (lf 9445732842930482954254) (lf 14027423944) (lf 14027423944)) (lf 1040503) (lf 864790093830291508)))) (node (node (node (node (lf 1204357) (lf 1116998270033264704) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 1466428) (lf 11342766215) (lf 11342766215)) (node (lf 1098999269653364884) (lf 120956211920916) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980598971)) (node (node (lf 1206988890263601156) (lf 125356405981236) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11215908654132681343016) (lf 6493893499862860808200) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9298167940976408625308) (lf 11006427172) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1157564759124410592)) (node (node (lf 1253401) (lf 9150611967044938924060) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9445372553860781031436) (lf 16711622809) (lf 16711622809)) (node (lf 7449927751) (lf 1071953475719970864) (lf 7449927751) (lf 7449927751)) (lf 3522881)) (node (node (lf 12819095707) (lf 74770817638408) (lf 12819095707) (lf 12819095707)) (node (lf 21744091220) (lf 9445804899425009385484) (lf 21744091220) (lf 21744091220)) (lf 7449747505) (lf 13087637548))) (node (node (node (lf 1409359877) (lf 1008923973604081750) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222821) (lf 1112503468981616688) (lf 101716705222821) (lf 101716705222821)) (node (lf 16711950549) (lf 1153002877057810452) (lf 16711950549) (lf 16711950549)) (lf 141304224768221)) (node (node (lf 86871016292486) (lf 15302459492) (lf 86871016292486) (lf 86871016292486)) (node (lf 1532083) (lf 6493947543058389352456) (lf 1532083) (lf 1532083)) (node (lf 1144036915530088606) (lf 8117504231320823922724) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3227913)) (node (node (lf 101715094446217) (lf 8486529186987256873000) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860077) (lf 8117261023746805940236) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925227) (lf 990906273405468742) (lf 1925227) (lf 1925227)) (lf 3260747)) (node (node (lf 12953313433) (lf 1112511163147206668) (lf 12953313433) (lf 12953313433)) (node (lf 1679499) (lf 6493992582353198022670) (lf 1679499) (lf 1679499)) (lf 2007251) (lf 16644595832))) (node (node (node (lf 1006706695) (lf 98966515908636) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 990906279244038224) (lf 33538124849165) (lf 33538124849165)) (node (lf 14967087323) (lf 8707601877799440515098) (lf 14967087323) (lf 14967087323)) (lf 141304358887615)) (node (node (lf 29139004497941) (lf 6346382606463792283672) (lf 29139004497941) (lf 29139004497941)) (node (lf 466967) (lf 9127378952) (lf 466967) (lf 466967)) (node (lf 15101321425) (lf 122057602613296) (lf 15101321425) (lf 15101321425)) (lf 3375385)) (node (node (lf 8043618171440365453450) (lf 954873084245606452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 129751768203276) (lf 4362592315) (lf 4362592315)) (node (lf 139104127639781) (lf 9445795929609149972560) (lf 139104127639781) (lf 139104127639781)) (lf 3318163)) (node (node (lf 55528357437477) (lf 12013699092) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449747535) (lf 8191147080333092323342) (lf 7449747535) (lf 7449747535)) (lf 8389566517) (lf 1144000076588236828))) (node (node (node (lf 92919001325701) (lf 13423149096) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318524477583) (lf 5239505895649074839560) (lf 97318524477583) (lf 97318524477583)) (node (lf 12839492374438441861204) (lf 1071941381091983386) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658067577)) (node (node (lf 7822230220957683957892) (lf 6862999529118679597084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361316282518) (lf 8707800026287440527368) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1876069) (lf 17180917830) (lf 1876069) (lf 1876069)) (lf 3359023)) (node (node (lf 86322065875085) (lf 9150621013826612281444) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1071933684510670860) (lf 1581121) (lf 1581121)) (lf 7449927727) (lf 3424633)) (node (node (lf 125905424130181) (lf 1112503467505221658) (lf 125905424130181) (lf 125905424130181)) (node (lf 14698586323) (lf 6493947549655459119124) (lf 14698586323) (lf 14698586323)) (lf 2089207) (lf 1026927929504596020)))) (node (node (node (node (lf 1204359) (lf 117661167083606) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 13960110160) (lf 11745419399) (lf 11745419399)) (node (lf 14967038163) (lf 7674638249566820237332) (lf 14967038163) (lf 14967038163)) (lf 16846250171)) (node (node (lf 918820095354028164) (lf 105565599039546) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 864788446912544936) (lf 8707502788712033533960) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332689936415) (lf 130852890460196) (lf 53332689936415) (lf 53332689936415)) (lf 1157563659344150720)) (node (node (lf 1261038683667218452) (lf 9372080982320913285148) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 137451705688242) (lf 6493920523659648335884) (lf 137451705688242) (lf 137451705688242)) (node (lf 135255434215590) (lf 8781587024572645507120) (lf 135255434215590) (lf 135255434215590)) (lf 3227973)) (node (node (lf 12819095695) (lf 936847137911209992) (lf 12819095695) (lf 12819095695)) (node (lf 1468229559387799623) (lf 6493920524759159963662) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 8657936433) (lf 12886040640))) (node (node (node (lf 2483134469) (lf 1117015862219309152) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802173604) (lf 4698112051) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16711950489) (lf 8781587009179482718228) (lf 16711950489) (lf 16711950489)) (lf 141304224653533)) (node (node (lf 1204243) (lf 17047289982) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 8781343808202534502408) (lf 33538661720085) (lf 33538661720085)) (node (lf 70925010329681) (lf 9445669804630327558180) (lf 70925010329681) (lf 70925010329681)) (lf 3195149)) (node (node (lf 1253513) (lf 7084360466799689891884) (lf 1253513) (lf 1253513)) (node (lf 68723839311925) (lf 6493992581253686394892) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449960547) (lf 1153035862406725702) (lf 7449960547) (lf 7449960547)) (lf 3211601)) (node (node (lf 15101075609) (lf 1153019920293822476) (lf 15101075609) (lf 15101075609)) (node (lf 1794187) (lf 8707601871202370748430) (lf 1794187) (lf 1794187)) (lf 2023635) (lf 810731505138958360))) (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865974057410596) (lf 1062963873282097232) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14967070931) (lf 10335256602) (lf 14967070931) (lf 14967070931)) (lf 9445881521099734106334)) (node (node (lf 83417800140907063963435012) (lf 8264852999531353325596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515699) (lf 130851011411976) (lf 1515699) (lf 1515699)) (node (lf 1843421) (lf 573500) (lf 1843421) (lf 1843421)) (lf 3162395)) (node (node (lf 33537051025429) (lf 8486457139288823463994) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 7674638245168773726220) (lf 8523341883) (lf 8523341883)) (node (lf 130307497500845) (lf 9445732885811436437596) (lf 130307497500845) (lf 130307497500845)) (lf 3441003)) (node (node (lf 88255274414891845003001860) (lf 936830091722645524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302181903) (lf 1071934784022216718) (lf 5302181903) (lf 5302181903)) (lf 16712114389) (lf 109962438205480))) (node (node (node (lf 900812293645844612) (lf 136350717116456) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403519221903) (lf 76974940848136) (lf 131403519221903) (lf 131403519221903)) (node (lf 139103322218715) (lf 8117504225823265783834) (lf 139103322218715) (lf 139103322218715)) (lf 70926889394241)) (node (node (lf 5838659603) (lf 900822190524940316) (lf 5838659603) (lf 5838659603)) (node (lf 8120639541) (lf 8707863076682223829000) (lf 8120639541) (lf 8120639541)) (node (lf 827429) (lf 130855843250256) (lf 827429) (lf 827429)) (lf 3506485)) (node (node (lf 14832345237) (lf 98417297514532) (lf 14832345237) (lf 14832345237)) (node (lf 11806492703664705568816) (lf 8707800028486463782924) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 139654017663150) (lf 3219847)) (node (node (lf 6641602578041397330052) (lf 1153006175592538138) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8043744303020015894674) (lf 8707556838504631844884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17249018101) (lf 1144013270727770164)))) (node (node (node (node (lf 1335435) (lf 136352864755832) (lf 1335435) (lf 1335435)) (node (lf 2751782921) (lf 14765416540) (lf 2751782921) (lf 2751782921)) (node (lf 14430150857) (lf 8781442893991406600212) (lf 14430150857) (lf 14430150857)) (lf 70926889492573)) (node (node (lf 1171471) (lf 136351925076026) (lf 1171471) (lf 1171471)) (node (lf 105564995961000) (lf 81372987424776) (lf 105564995961000) (lf 105564995961000)) (node (lf 105785658228184424664186958) (lf 8191147092427720228900) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3252619)) (node (node (lf 10268893333) (lf 900814494748737576) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026805) (lf 8117234002149041668108) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040425) (lf 8707863098672456384560) (lf 6913040425) (lf 6913040425)) (lf 3162439)) (node (node (lf 105014032031887) (lf 806222408020246540) (lf 105014032031887) (lf 105014032031887)) (node (lf 12027736550504854511622) (lf 8707529813608332689422) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 663601) (lf 14228676692))) (node (node (node (lf 303109) (lf 1117018065000661092) (lf 303109) (lf 303109)) (node (lf 828759099802157192) (lf 114361222430790) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1117015867253227672) (lf 8781641052375011262484) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1153060609606910172)) (node (node (lf 10403094675) (lf 139652339056726) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 7674584199774221926408) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101321437) (lf 8707863092075386617892) (lf 15101321437) (lf 15101321437)) (lf 3326221)) (node (node (lf 85231410240267290920763402) (lf 9298023798844391161900) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723570810925) (lf 8191093036038052151308) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906726115) (lf 1062971565098647622) (lf 15906726115) (lf 15906726115)) (lf 3391829)) (node (node (lf 123158188507292) (lf 98415820636174) (lf 123158188507292) (lf 123158188507292)) (node (lf 15906513101) (lf 9529950222) (lf 15906513101) (lf 15906513101)) (lf 1859763) (lf 1008889888743620632))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 1112518865097424988) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846119067) (lf 130852219371546) (lf 16846119067) (lf 16846119067)) (lf 9408965512754617893054)) (node (node (lf 117110136283283) (lf 6641602571436743295004) (lf 117110136283283) (lf 117110136283283)) (node (lf 2023609) (lf 8117360100739585015816) (lf 2023609) (lf 2023609)) (node (lf 17248821457) (lf 15838576700) (lf 17248821457) (lf 17248821457)) (lf 3359007)) (node (node (lf 51131384569883) (lf 1035944475950366804) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575583) (lf 8781442889593360089100) (lf 12953575583) (lf 12953575583)) (node (lf 1067481769849749676) (lf 8781713150650979549278) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3285391)) (node (node (lf 125905424130211) (lf 1112518860265586708) (lf 125905424130211) (lf 125905424130211)) (node (lf 1712209) (lf 8707800029585975410702) (lf 1712209) (lf 1712209)) (lf 16980549813) (lf 1026927928967725100))) (node (node (node (lf 122891) (lf 105564659515436) (lf 122891) (lf 122891)) (node (lf 1071961176731410598) (lf 8117197971152999383048) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103322218709) (lf 8707854079378573721626) (lf 139103322218709) (lf 139103322218709)) (lf 8657838145)) (node (node (lf 10671562903) (lf 8412670146501176623132) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 6051171644292049518604) (lf 12953526453) (lf 12953526453)) (node (lf 134156258156770) (lf 129757271130206) (lf 134156258156770) (lf 134156258156770)) (lf 3473719)) (node (node (lf 1302559) (lf 806221308240166920) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 8707854071681992327180) (lf 17248559295) (lf 17248559295)) (lf 8657952877) (lf 3539325)) (node (node (lf 8412526040113556504708) (lf 1112503468176310308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7852499029) (lf 7674584206371291693076) (lf 7852499029) (lf 7852499029)) (lf 2056315) (lf 963872584167505978))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 963875882702389312) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 6912532515) (lf 11811577904) (lf 6912532515) (lf 6912532515)) (node (lf 121510330785941) (lf 96766955749396) (lf 121510330785941) (lf 121510330785941)) (lf 17114833147)) (node (node (lf 1155085) (lf 105565196386356) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 5460875831733246869512) (lf 3288703017) (lf 3288703017)) (node (lf 9298167940976811344028) (lf 9445804907121590779930) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358772929)) (node (node (lf 14429708439) (lf 9150593952646429409308) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 8190993956846249820172) (lf 16711688377) (lf 16711688377)) (node (lf 134156258156708) (lf 990888681219342384) (lf 134156258156708) (lf 134156258156708)) (lf 3309885)) (node (node (lf 10551960982613777367054) (lf 693629112828510216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620231119024) (lf 9445732841830971326476) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 909361) (lf 11275427880))) (node (node (node (lf 7158066364012550996100) (lf 1035944471856726100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 15972884590) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430052505) (lf 999880487445512212) (lf 14430052505) (lf 14430052505)) (lf 114852675792889672658419772)) (node (node (lf 9961593105864873598986) (lf 136352327729216) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 417827) (lf 8707529810309797806088) (lf 417827) (lf 417827)) (node (lf 1008928926708973726) (lf 936838887815823396) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3383707)) (node (node (lf 10268876937) (lf 1026930677478359080) (lf 10268876937) (lf 10268876937)) (node (lf 33539064504349) (lf 6493947545257412608012) (lf 33539064504349) (lf 33539064504349)) (node (lf 827433) (lf 1062970465587003452) (lf 827433) (lf 827433)) (lf 3162443)) (node (node (lf 10671595673) (lf 135799081844748) (lf 10671595673) (lf 10671595673)) (node (lf 1679555) (lf 8117261024846317568014) (lf 1679555) (lf 1679555)) (lf 2023669) (lf 15302418532))) (node (node (node (lf 11074117765) (lf 86871887822876) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 135804584968262) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376104027) (lf 9445795896623801139220) (lf 6376104027) (lf 6376104027)) (lf 141304358985967)) (node (node (lf 7748434236364146507923) (lf 136354743648356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 9445471630853560107016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17248821471) (lf 11811733552) (lf 17248821471) (lf 17248821471)) (lf 3195157)) (node (node (lf 6862900449933387776138) (lf 9150422829054728552500) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 95509714830349899919687708) (lf 114358605185036) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 68726792478821) (lf 9445723872015111913552) (lf 68726792478821) (lf 68726792478821)) (lf 3277149)) (node (node (lf 1017911383462019235) (lf 1112518859862933518) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1062970472298815628) (lf 130851414065166) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 8121131093) (lf 109961632899100))) (node (node (node (lf 1188972293469052932) (lf 139648580960286) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1433647) (lf 1112519965682810988) (lf 1433647) (lf 1433647)) (node (lf 53332555767837) (lf 8781442897289941483546) (lf 53332555767837) (lf 53332555767837)) (lf 70927023808609)) (node (node (lf 7822122132367603810436) (lf 9150359765465805717532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023615) (lf 1062924286098456584) (lf 2023615) (lf 2023615)) (node (lf 15504023779) (lf 14898937926) (lf 15504023779) (lf 15504023779)) (lf 3309861)) (node (node (lf 10537361557) (lf 8412724220483030745172) (lf 10537361557) (lf 10537361557)) (node (lf 12819226783) (lf 936825693676290060) (lf 12819226783) (lf 12819226783)) (lf 7449960551) (lf 3473779)) (node (node (lf 125905692598437) (lf 84666422288410) (lf 125905692598437) (lf 125905692598437)) (node (lf 15034097868) (lf 9445795893325266255886) (lf 15034097868) (lf 15034097868)) (lf 974951) (lf 109963243511860)))) (node (node (node (node (lf 1335429) (lf 1135012668542779456) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 2023484) (lf 15503532199) (lf 15503532199)) (node (lf 1761367) (lf 122055723565076) (lf 1761367) (lf 1761367)) (lf 17114816747)) (node (node (lf 1206988891270258698) (lf 126455917625396) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318524526761) (lf 639585917903945736) (lf 97318524526761) (lf 97318524526761)) (node (lf 1826911) (lf 114360215797796) (lf 1826911) (lf 1826911)) (lf 1157564759124410560)) (node (node (lf 13745439023113) (lf 9298185919634883772444) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232283) (lf 5682263784414951669772) (lf 67624059232283) (lf 67624059232283)) (node (lf 6912794663) (lf 8117504237917893689392) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 14966579355) (lf 98415417982984) (lf 14966579355) (lf 14966579355)) (node (lf 21743960068) (lf 5682263785514463297550) (lf 21743960068) (lf 21743960068)) (lf 1056877) (lf 13087653934))) (node (node (node (lf 2483101701) (lf 1135024763170685014) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 990888681219186736) (lf 97318121808009) (lf 97318121808009)) (node (lf 16711852233) (lf 8117504222524730900500) (lf 16711852233) (lf 16711852233)) (lf 139105067180253)) (node (node (lf 95667109314694) (lf 15436677222) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466531) (lf 7674539163777948139528) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 8191291207615796346916) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 10268876937) (lf 9150611973642008690728) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860061) (lf 8707556834106585333772) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449976939) (lf 999913472794427462) (lf 7449976939) (lf 7449976939)) (lf 3293515)) (node (node (lf 15101075615) (lf 1062947927746248716) (lf 15101075615) (lf 15101075615)) (node (lf 1794243) (lf 7674584203072756809742) (lf 1794243) (lf 1794243)) (lf 2007219) (lf 16913031292))) (node (node (node (lf 4764803079) (lf 102265050841116) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 1112510068198965328) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832853203) (lf 8781388854094412939290) (lf 14832853203) (lf 14832853203)) (lf 141304358756543)) (node (node (lf 46731190542357) (lf 900805697581842456) (lf 46731190542357) (lf 46731190542357)) (node (lf 516147) (lf 114358336749576) (lf 516147) (lf 516147)) (node (lf 17248821471) (lf 129754184122416) (lf 17248821471) (lf 17248821471)) (lf 3408153)) (node (node (lf 8043618172539877081226) (lf 9298185932829023305780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592287) (lf 130851279847436) (lf 4362592287) (lf 4362592287)) (node (lf 139104127639725) (lf 9445804936808404729936) (lf 139104127639725) (lf 139104127639725)) (lf 3375457)) (node (node (lf 55528894308389) (lf 792714901700608020) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465167) (lf 8707655914397899292686) (lf 5436465167) (lf 5436465167)) (lf 7852433461) (lf 109961767116830))) (node (node (node (lf 110512261243017) (lf 123156577386536) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221927) (lf 5460866824533992112136) (lf 131403519221927) (lf 131403519221927)) (node (lf 12839366271999406669852) (lf 936833390257684506) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889590881)) (node (node (lf 7822230220957885309060) (lf 7084360458003596869660) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 9445669789237164769288) (lf 1515577) (lf 1515577)) (node (lf 827491) (lf 120960238452816) (lf 827491) (lf 827491)) (lf 3309873)) (node (node (lf 121506572230805) (lf 9298276031209849946212) (lf 121506572230805) (lf 121506572230805)) (node (lf 70922862567473) (lf 1152998479011299340) (lf 70922862567473) (lf 70922862567473)) (lf 140203773452463) (lf 3449251)) (node (node (lf 99517413499013) (lf 990876586591281178) (lf 99517413499013) (lf 99517413499013)) (node (lf 14698602707) (lf 693635710502256660) (lf 14698602707) (lf 14698602707)) (lf 2023655) (lf 1116991672963498036)))) (node (node (node (node (lf 1335431) (lf 123158725222496) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 13959618640) (lf 15503581351) (lf 15503581351)) (node (lf 14967038103) (lf 8117360107336654782484) (lf 14967038103) (lf 14967038103)) (lf 2072701)) (node (node (lf 918828891447050372) (lf 13423296570) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 864788446912544936) (lf 8781289765007005958152) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825498701855) (lf 140748495257636) (lf 69825498701855) (lf 69825498701855)) (lf 3162371)) (node (node (lf 10330428896601853558792) (lf 900812295054360606) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 666609714691473420) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135255904018598) (lf 8191345257408394657840) (lf 135255904018598) (lf 135255904018598)) (lf 3260741)) (node (node (lf 14966579343) (lf 1112503466297262088) (lf 14966579343) (lf 14966579343)) (node (lf 1468220762757849094) (lf 666610814874189838) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 7315529777) (lf 13087801408))) (node (node (node (lf 106501) (lf 1135030260728823904) (lf 106501) (lf 106501)) (node (lf 792726454291169416) (lf 120952453562419) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16711753881) (lf 9445669795834234535956) (lf 16711753881) (lf 16711753881)) (lf 139104664527069)) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 90169080578056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 70925010313297) (lf 8707854084876131860516) (lf 70925010313297) (lf 70925010313297)) (lf 3244301)) (node (node (lf 1515673) (lf 9297969755648862617644) (lf 1515673) (lf 1515673)) (node (lf 35738221912093) (lf 738667308729532428) (lf 35738221912093) (lf 35738221912093)) (node (lf 8255299691) (lf 1062970465587003462) (lf 8255299691) (lf 8255299691)) (lf 3244369)) (node (node (lf 105563720745112) (lf 806225706689396750) (lf 105563720745112) (lf 105563720745112)) (node (lf 1925259) (lf 8781388847497343172622) (lf 1925259) (lf 1925259)) (lf 2056419) (lf 864774700667502616))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (node (lf 97318390243469) (lf 1112518864292118608) (lf 97318390243469) (lf 97318390243469)) (node (lf 16846151899) (lf 114359544709146) (lf 16846151899) (lf 16846151899)) (lf 9445881521099734106302)) (node (node (lf 83418980732527781374738436) (lf 9371657643955939688476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564857) (lf 140746616209416) (lf 1564857) (lf 1564857)) (node (lf 141302345474257) (lf 13959299132) (lf 141302345474257) (lf 141302345474257)) (lf 3195163)) (node (node (lf 51129237069845) (lf 9150539925943575281722) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228243487) (lf 8117360102938608271372) (lf 4228243487) (lf 4228243487)) (node (lf 139104127393965) (lf 8781713149551467921500) (lf 139104127393965) (lf 139104127393965)) (lf 3539307)) (node (node (lf 88255274414894044227608580) (lf 936847138716516372) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7449862223) (lf 1062927584633339918) (lf 7449862223) (lf 7449862223)) (lf 16712114357) (lf 878300894926897196))) (node (node (node (lf 900812294652502150) (lf 138549740404776) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 6493884492663606050824) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709890977949) (lf 8191291202118238208026) (lf 123709890977949) (lf 123709890977949)) (lf 8658034785)) (node (node (lf 5838725143) (lf 9150422815860589019164) (lf 5838725143) (lf 5838725143)) (node (lf 8120705081) (lf 8781650052977196253192) (lf 8120705081) (lf 8120705081)) (node (lf 7315693605) (lf 140751448047696) (lf 7315693605) (lf 7315693605)) (lf 3522869)) (node (node (lf 14832345229) (lf 2023475) (lf 14832345229) (lf 14832345229)) (node (lf 11806492703664571351088) (lf 8781587004781436207116) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 139654017630382) (lf 3375485)) (node (node (lf 8412526040113757855906) (lf 12013830180) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1744981) (lf 8781343814799604269076) (lf 1744981) (lf 1744981)) (lf 16712114361) (lf 864793392365174842)))) (node (node (node (node (lf 1597579) (lf 138551888011388) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 15839158380) (lf 26940786647049) (lf 26940786647049)) (node (lf 16711868629) (lf 990873288056471572) (lf 16711868629) (lf 16711868629)) (lf 70926889492541)) (node (node (lf 25840603750407) (lf 138550948364346) (lf 25840603750407) (lf 25840603750407)) (node (lf 105564995944616) (lf 6493920521460625080328) (lf 105564995944616) (lf 105564995944616)) (node (lf 105785658228184424664121374) (lf 8707655926492527198244) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326211)) (node (node (lf 84122774184073) (lf 7822194198753371848744) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026797) (lf 8707529812508821061644) (lf 35738222026797) (lf 35738222026797)) (node (lf 991335) (lf 8781650074967428808752) (lf 991335) (lf 991335)) (lf 3211591)) (node (node (lf 122606218076303) (lf 1112467182681440268) (lf 122606218076303) (lf 122606218076303)) (node (lf 14027399305) (lf 84671925010446) (lf 14027399305) (lf 14027399305)) (lf 8657707057) (lf 14362894422))) (node (node (node (lf 9463472261) (lf 1135032459752079460) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 135803645329478) (lf 1417261) (lf 1417261)) (node (lf 1117010369560772760) (lf 9445723839029763080212) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 1139548161054703836)) (node (node (lf 14161191059) (lf 136354475212896) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 8117306057544056471560) (lf 134702322458773) (lf 134702322458773)) (node (lf 123710025212113) (lf 8781650068370359042084) (lf 123710025212113) (lf 123710025212113)) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 954873083708735532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570810909) (lf 8707601870102859120652) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846266603) (lf 1071978764487606342) (lf 16846266603) (lf 16846266603)) (lf 3359063)) (node (node (lf 123158188507288) (lf 936826793187762190) (lf 123158188507288) (lf 123158188507288)) (node (lf 14027432077) (lf 9530032142) (lf 14027432077) (lf 14027432077)) (lf 1728691) (lf 1116976279800709144))) (node (node (node (lf 1122313) (lf 92369580261406) (lf 1122313) (lf 1122313)) (node (lf 96768634421388) (lf 1112519964609069148) (lf 96768634421388) (lf 96768634421388)) (node (lf 9224371956933029675162) (lf 7674638252865355120666) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105473)) (node (node (lf 99516339658901) (lf 6862963500321660567580) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 8191147077034557440008) (lf 1564851) (lf 1564851)) (node (lf 1843409) (lf 15972810812) (lf 1843409) (lf 1843409)) (lf 3440927)) (node (node (lf 33537050976269) (lf 1117009269243183188) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 76970512056332) (lf 17114341567) (lf 17114341567)) (node (lf 1135037413930401964) (lf 9445804944504986124382) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3482023)) (node (node (lf 99517413499043) (lf 1153002877057654804) (lf 99517413499043) (lf 99517413499043)) (node (lf 184724396580942) (lf 9445669792535699652622) (lf 184724396580942) (lf 184724396580942)) (lf 16443547829) (lf 1116987274916986924))) (node (node (node (lf 221195) (lf 13423181868) (lf 221195) (lf 221195)) (node (lf 1071961176664227982) (lf 8190984947447971807240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103322218701) (lf 8781641055673546145818) (lf 139103322218701) (lf 139103322218701)) (lf 141304359002361)) (node (node (lf 10268893319) (lf 9298113862040845713436) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 78074720927756) (lf 12416622761) (lf 12416622761)) (node (lf 1099008066820260004) (lf 130856782774366) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3522871)) (node (node (lf 17044242358287) (lf 1112466082901360648) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953526449) (lf 8781641047976964751372) (lf 12953526449) (lf 12953526449)) (lf 7449976913) (lf 3359103)) (node (node (lf 8412526040113757855876) (lf 999897534573559844) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6241820693) (lf 8117306064141126238228) (lf 6241820693) (lf 6241820693)) (lf 8523849851) (lf 1008908580441292858))))))
set_option maxRecDepth 524288 in
private def p22600 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108e08a83b706aa19e433b85ed0c0e2024182835f0cae0e1c14884230ae5074637983ad076e157440087ef107607443ef46f38cee0eb41db855d0ffe1fac41987db03a30744192854919491bc617282d7047517ee2f5830b0bf51b462f585fa8847083c21146cf81c612122fbc5f70e7d1b360c282d30df61b7a353c7f501a620aa352c16316591a8e35286f68d4317b430386548cd70aac17e85dd058904563c3852b0229199e33287b08c3317bc21145f78f021daa2e7c2fd070d128e2ed863a88031dbc3b643eb8bb218ea1aac7a10cce1ec2164c2ab05910c6e33b867910110bce15582fd05890bbe3e587ef010a0bbc19f832710810bbe3e587ef010a020400d800b0f7e03940668b1705772fbc0ad8c1e8573177431d421d8d4a1c32101c4d1090904563d581150406045c3f585eb043a17ec183867d0fc908762e886710fe5080e08b84330fcd073e2f585d308460b642fd41178bd6175c18185fa822b17ac3c381170bf6174c08a84330a4e206208ac01d0566002c2f581170bf6174c0fd85d50ba2170c3c382ef043a04543388828822b1e1c17785eb022e17ec2e185d30ba2175400e82b3001607ec10e81150b52073c338883e839f0eb41da8483081e17ac0e78437103e1984410835f1b81073e0e782f30566006c00580eb040619c43e04203854617a407980d105762ffc37884b30d4e080a10ec3ad076a120c00582f305660a8c2f4801b104a20cc41b83eb039e205c21b80eb0f7a034415d8bff0de2186427782b8822b0bcc151821d063620944198837039e0cd415b86f30d421b3c40b84371b7603cc06881148637087417986750fd220fc0e7831b1b7610dc40f431b854603cc06886d1057508761d683b50906002c159801b100a2024405880f039e1194401843701d636ec0688bfe822f1e1c17982b305de17a42f5801b00160b5416b83070bee0c343cc8433085e03ac08b8401100a20243db85cf01a203cc18d87f7043a20441aa86070cb2123c6b4873f0d4e1b3408a4355900a20241da83ad0906203c2328c0c843b17a41aa821c8637021418d860d0c26203c33088108803103c00f801b076a0fd416b82d50bd220c4079867d104a173c06884a30b6e10043ff860d1b7e20dc33188388803173c2f484008947021418d87ff08030d3410e42b98d4e1d842d242038e7e35a208cc3e70741045e1778799085e10cc18683070f0e0bcc2f584a310620b6416b82d505e60a8c2f4808501e6045c41282030fd219ac08c882b0d9a181c353831b0df21fe41a682d2822f03cc15185e9010a0fac2e780d1022e1b3436786a70d421cfc379873d1ad20ae4200831d09660c4c3ff44a38bd2201440487b707d6173c06880f3022e1b3436786a70d421cfc39e8d6909661002211c4e70a29080e1018201104e1f8c28b856f0cd220aa10ec2f30546088c10e8d7f05750bbe17784230f750bbe2f586a30bf60c1c1778425100e19f441642ef8bd61a8c2fd82ef0dea205c2f585fb061a10ec18382db05ae1f442f585fb060e200c2f585fb05ae19ac251830d0f71128e07888210c0e196425187ce8fa302140418dbb01e21ff440787d10cd6069425188448ffb19d440147e9905219d440246a38bae1a8c00e85d70016174c0fd85d50ba21e1c1da83ad00361fa421284230852120c075881710261ff40e788188ffb1ee40688bff08ca207a3f4c5d1105e1eec338882c8f7710cc40a42ef85de10bc37ac41f10290bbe37a82ef1046109440946f586061a8e3f484250fcd0bbe18385cf0f76034417784250f310bbe15182ef100e1a8c3fe46d18de61a8436781148d47045418e86d105721a8c37a47bb861a0c1c3db87bb084620c633e87bc8ffb0b5c16a80850ffa0c6c309860d1062198c4174d7d822a0b4c6be86cc9b8f17442fd4dc19b8219626e2c5b905d9370e00d8013082e064c0854dc1876a06b42534835901a19f441a48419082141c4004dbf855a17b430985c09b7b0aac16142c785560b1a6ddc7bd0f8219d43db4db99912333c1288b409b6f094c6624db58c0e195a6d9c4d5025605d40e046cb8eba1b2a320c45302910b0615582c08c7b19042d4863c8a0f0ab4306831889ff16dc27f4313855a0c4a280c5010b56141a6d8c2d705ca08e26d7c68706be19626d6c309047536ae0238d6a9b5305cc6d3c081008a02526d2c38106f60bb26d1c08104ba0f1402380968eb31d6438ac7690e293686172838682f30f0c022817901291bee3b786fa9b3f095c04b423d8c96132c2ba83b3094908de11b82d90479367604180ae9b37085c27385129ad702046b54d9989e200c41c84d97811a1a7635b869d0e2a0e426cac6b91b271d743a34d9189ee00f41c84d8f805e088c0314d8d8a760ee26c5c12701c9362638c86e78e9a1b9a6c3c3ff08e5361622a85c09b0714ec2ae4d8184d202923bcc4590771023603d808c8ec700f410f8741809e018a052c07d0149104e20985a50e821de43b1471d8ee61c726bfc2d30de235f63c086f89af708bc03a4d7980a202926bbc3bd07c9359e1b586071acd35d63598d738ee61afa6b8c12305d935be3b986d49adb1b5c3ba86c09ad70efc04b4d6987d6104a6b3c5ed09421a0432c4d658bde083c176437586ca184c18b434f869e0dd2498c5190a4e24c26b1c20f0a250dc6178831d06e135860ec81e5004d) (ReplayFast.packedGroup 6 0x1c3e0b387f48e130ab440f43cd90560f241e647038e1e1c0a370c70f0dc11b4e38786d28b4b1dbc2d2469f8e121a7a36dc7090db51b1638486c48dfb1dd437e40078eea001a0e1c75f03851bae3af86ea8d331e0434c46ed8f021bb236ec7810db91c1e3a687068d371da434d47218ed21c82371c7730dc51a5e3b986968e5b1dcc3a445a58eca1692395c7670b4914e63ab85388e531d5429c43a58e5a0e92393c72b07491bf639483a48dcb1cbc1d246e38e4e0e92169c6fd05a5070e37281c28d331b8c0e140078d32001a34fc69f000d1a6e34d80068d2f1a5c0034dfd82d202541d481489af30f5403e8d78841f17bc1074db58bda36d26e1c1251b85190604286409b3717bc6cd414b810a052a0a3c085028d0536042814c829f02140a740b3810602ca32ac5ed0ca90c6615683188cbb17b432e46578bda195a0a4c08502910fd61c483f48133020404c409b8102026a049c0810125196e2f6865a818f0ac406342c585560b1228ac5ef0a2914462f785109ac717bc6b145138bde144a28bc5ef0a2d071e15781c6815b020c05640978102025a04ac0810129106e2f8841a822b197c08a4179810205e23aec3f709091d2e3ae874a8e1b01ec0a980b70e1a02426fdc2ed025237e615e80e49bef1c4c3554ddb88a2376a3fac0830fe937d613682ec9be709d42b94de3824e378a6f8c37f1bcd37be02481f89bdb01f435586c100c2028c0868deb82fa06e26f3c0571bcd37a61bc82730539379e02c82ec9bc7378c07347e981020f0c3f44de5889a130c2534de3802a01c26f0c081078605dc01f80948d631c24358407984a2322a03bc077001201e226bc3bb09ae0f9a0ffc04f0fa107de0ff800f03ed02be041805d04ee02ba6efc5d90c7d377617f80e49bb7113c2e0482b90560f441e98d488dff0b4c38786fe90431a4441086928daf1dd436b4dd98b2a33ca6ebc59319e537561258b429ba708940004dd18d561ad63ba86b49b9f13341f34ba7849633725cdc02b107d2e3e5cd815d02c62e3a5cdcb9b02aa2e9a1bac2ad06e91d1e3a3875d0e2d373622684849b970c140e047f583161fd26e4c6110cb11f6e01587da9b8f0da413e44cb905e0ea42654dc181d605ea6ddc4cd07760f9a6d7c055008201c218bc2ad06c60c5a265c4cb07cd35fe2db85430a2a15e2621c3bf07cd307e156831697ef091c5a64bef844a00c43a04b2d826a06fa422c12b0371210e09b81be908305946a1483f844a1d0241dc01703f120e600b81f48d8f00dc2788d9680cf1d1439a40658eea1b1a000c06700020192402c04d100920de06c86c98ed21b2236ac6d50ee61c4241ac20b04f90c56156831490170f0c040817710161faa3d8c44d0f6120ce26984889063150c2a085c0905f065c3e740b1810602c2416c1fb057a0bb2415c3cd1a660f5c69743cd879a0f2c69f4829877613641f14827821a039a3e7c4cf0f9d209632984a88deb0eec26c86f49047192c2ba48218ba218fa40fc60d062920661c585c0902f12cc2384815860a0e1a409c2bd01d520463e581be901f138c1f3480d844a29e2405c099008e0982382c75d0e091af638486bc901300c41c7480780aa36723a2c7750e89201611280629007364c2384801889a12a23ffc44d0c96130425447fd8bb618e23f7c0810fdd1fde04287f5817a19023f9c0830fdf015405647eb8786020c3f4c17701291f9e015808c8fcb0ea43f1c5f10bda12923efc4f109ea33023edc08b0d661ad43b987750daa1aac09f800300c51f4e1d680ac8fa300ac03147cf8c9612a23e6c27b0af11f2e1be838305d91f0615882af004d1bbe3a686ee8d4f00dc35347bf803600341e2809a8f7b06440ca82ec8eb71d343ad46598bda19623ddc30b0475037e15580df06020b123dcc0610d7f1afc3b986a88f6f04ac0e047b585b60b5c0d247b189861222398c73107491e6638987348eff00dc04683df0d7a1c2439d476d89aa1222356c7690d5906be32f81ae86230a9409d83108ed70a9418847618f021dfa39fc44b030604fa39ec66701191c4e3ba87128e1b04fc380cd6f0d651a9e0458669871e199e35e87090e3511f639087690d850d56097807285df1e04380420f841e14520e8c01b001604ac07341af83a206bc21685db08fa1cf433341b386b61c320d7c35503a206bc2f68607099236ba0d7c11506aa07440d9801b0016108c0d7866b036a039a0d7c4d503661cfc0da82ef035e06d426f84c90036002c0d980ed076e199441586a70fa616642cd8669182a0a442ba46678cce1eaa39fc7cb0cca1f32334c0850e7e137c3b0866917e216245fb4669830619a23b0cc430b1230c239fc0cf01a61ed2334c08301022bec26a815b17350d561aa81d1022a108c406866510221cfc2ec852510150d560e886690bda181c264865906aa0b9439f85ab0a291cfe26a873d8c0e18ea1aac6070bda0edc1aa46698cd219e408a842310851c36105829104f51bee2cf85950b16352a37cc13500e51bde2f58dc68deb0e7c1f146f3826a06ea283c4030b810b0e105827a83a304540e882ab05fe177416181eb03c60b141db83b5075a157431e840b02ea12120e8c11503a2108e2f5830b1b8d0d5632c86a106370da42b941d18f56045418d8305003a002c1aa842306be0e1c14981fd03a10c6e18d883483a3021428381d10f56)) (q (ReplayFast.packedGroup 6 0xea42464f4d877e02527a5c07300ea082c6b84f49807e158a24fc643093d3d1e00680949e8b05ac3204f4380a20e5a7a0c459031e129a79fcdff01b20ca42394f3d8c4611ca79dc4af1bd538ae2248e2a9e731d1c2394f37833206fa094c12906fe070279ac74708dd394e093804106f20dfc73f8de70176394a799c18b01593cc60c587f29e5f00cc0b0808a9e5b013c1cb4f2b8f320e3a763c15b0a8f00dc0454393806e0ffc0b0808b0d661adc35c86e30e2a364c2a383929c4b112c7124563878a3b1a2adc55b0756158a369c6d30ea53ca622c814a8423009c3e0821105d91826304860b07713c9e13c8f25832a02c2791c3c302ee1212790c3bb09b20f9a78fc5dd01bd3c7629d855e9e37181c32c4817888e205a76ec07d0306112c76e80a29e3311341dc4f1789a63baa78ac52d0c2e157a781c1691e0517ce02385f29d933b246b44f13832e06fa788c3b30ab93c3e0b5845309093c361d984849e1713047164f09880610247404f079dee0f7a782c1771d2d049609b812505d93c0e0c781b89c4f389c3544f0182ce063c6b44e7d88b239f277fc69b0d6d3bf60cb80ac9df7063c0de4ef9870a0a7a39dc6c50e753bde358873a9deb192c2554ee59dca0e62776c3c91dd93bce1c281c09dd718d42414e83879200ac7418eea9de31c8439b4eef8a7609d40578e6f0ab93bae02786ab0e3e3baa773c81f00ba3b9a776c04f01161acc35b871d0d5a3bae1cc852103fd1b6e05b86da8edf065c3b74ee9832e12a2773c76f04ea1ef41bf822d05293b9628e87409dc713042444ee19ae63b3a76fc53b0ae93b7636287309d9b177c76641d387221c6438d86e70d62074c0028062983f183460f4daf825e36ba76dcd8903a53b6610d82989daf1ac40314ed59c6e0e420d0c1a101593b4e27385c08dcb1d6c3724ed1807a13dc1c94ecf80a20f54051482780620e3c03083f7104d3b360f88dbc814f09a40534ea7829a3a9c0a44d8187b63602396c2691af21b0c3908d9e8caf1cb43a1400381ae000c03043658c260d9432b4ecb9bee1dd2764c36302991dd601d87749d8f096c04b43a59b260e92762c6a90e3a367a761c4bd090537d60568df51b393b0618082c49d7f1a740484ebd825e3aee02a8d7e9d7312f42424df586ce37d26bdc04300aa35ea75bc16f017a053275ac3b9029a185418a482b8d561ad44154eb383c2009a758c44b027d204e09888129d5f04b46f34ead802e07ea3b2c12f0ec925060b78764923b247429589409d5702f4020840b025e039a1fac41507e93aa629d8779810a1de2753c3630e113a9611187409d4701340304ea1806e3a7e2788e9d8d3a022a74dc03f01293a661e2825d008e026a74bc3c504b6026274ac6671c091b6604586cb0d711b2636486d89d27060c3864e859d0a35e2748c0171cf13a3e1ec8183014d3a3607285e101cd3a2e0cb87f29d1302bc3de87f287a70f4c28683949d0f00dc1218d9789ea365a742c6c11d071ad40464e818a7e14f42e04e7f81ca039c2f08dbc9cfb063c0a44e7b816e054c3224e7983ea07e427d82c49cef0e6473ac2670a1215ca739c4ed072139c61e98e329cdf18642b9472987b21ca2736c0bf07e939ae11b886c9cd300840fc4def9bde0b12077c39908fa35e2074c0ef001a03a2733c1370381399601582231c6a37dc3e84e5d878213ec27c8e5c9cc718bc2e04e618316384272fc04903f200840734e5d9bb61224242862f0a0d396e1b087089caf395c5cd4e598a7609642ae476384861d8c72bcdd10fcd39560b083ff0d4d1ca60c180a28b4b16943944e538e9a01c2728c3c11c9f18d42ac477587fe0e3a32ec2590ee911de270869488a311ec226845108ee19743484e4d86da06fa725c6950d26181c32e4e4986ca184c32e4e478cfe18ea6cfc3d31b3d3916056805b05d9385e1ed8e169c87013c34f871b071d390611280631bee0e3a71fc04300aa08bc71ec13500e11b6e22587310db604fa71dc44902811dd6021822f053237a414f826f1ae21dd271cc44708dd35c60998d709c6713d47194e378e3a1c4271ac4f5072138ce1c8850d0e221c741cc4e318e3e1ad40454e2f808e095c0494e2d8c961292715c0b702ae04fa714c101020a009a713cd730145389605b813e8a8f151c2394e23802a01ca700ce010e211f3e1d987ce9c4337dc1c84e1f826a01da70ec0090159386e6f380709c330e140de4e17809a360270ac385037d384e29380629c23059c6b44e0f8992129a1cec509081e0e72706c2710629382e0b08033012138260b387649c0f11643e74e0587fe0e4a701c1230e9937ee0248dfa9c0311243714dff889237c605b81409b3f14341cc4d7f808608bc0384d69817a0522421c3791be120ae015808a903f09d46ce47f588961c323c0c04d01451dd66f880708ee7092c3f3411d823a04a4176476f84ea02c23b4c65106291d9e02680a48ecb02f4073475f8c260d9418a475784d235e23aac1830c8a000c051474d845608cc176474986fe210a39fc5b11afd1a9e03d86a68e5f00dc6cb470d80661c32322c07f0e7d17ce0408d9e8bcb17a46b445e38bc617ca1b8c5e50c8904f603f813c828301fc0a0413f80fe04fa053c07d014d0ade15182b6814301f405040a980fa02a2051c07d01450d361a68370811701ec045408f80f6023a048c07b0121) (q (ReplayFast.packedGroup 6 0x5f43aa86bb0e0e01f477f804d00a207341518a351482264452283c1098603544e5812702ea06ec244836d0c2e0d1a06ac2a9054a151c3598d6f0282111409e817d0d761c1c151883701aa0fdc08684830c2e39341a34987839a286a4c1c45302d6122241bc03705520a8c41b8546908b1614511482789be21123b2c15b1c75073603e87651dfe01440268991039a0e7c413418d82ce06347f383590375209e3b2807d1dfe01440258f2f06aa274a3b2c765006e01f415482a700a20f5434b80070e221c7c1c8851907311d960b28a348e03056c76387011c7501ce0208355024e059c03988431f9507364c181cd02ca056c0b08151006e01f415482a71426209c7da83f708ce24d439a800700a2274c4f480410ec9209e03e82a9054e1c4434b8051146907360b2815b02c2054401b807d05520a9c4c386970d661aa43888733011a3ed41c88467126a27544f58993017a209c0318049039a27e24c3c04d1319260e03e8fff1dfe151c797804d0d661ad44c989831ade1cd47f78e3b13321ce44c34fff9ffe1a9c2a38f2f07ee1acc6b78e3b13d2274c800c041024e382271dc2a9054a38ea7ffc07d00a23bfe15482a7006e3bfc2a3431b863615c27efc0431fbd3ff638883909ff706341bc81bc9e5f00dc15482a31e5e0ffc7fd4e95806e3a547974ffb82c220de41b86b68ebb3ed43ae854681ab0aa4151803301a93e160278f849d870f247d64e03889a3b0a039cffb00e6380c03a4ffb80b2015c6b8874d00ed3fe60938d7e8e5b014439646678cce382a37cc0550df13fde0208de29feb0ef41f34ff3809a37b27f8c0db004d11d623a83b89fdf0f2c25883de9fdb092c363481987122062468c2251dae3662069c0d311a13fae36c86a89db3099c76c4f0180562e6c6e88faa9c1b11740588e0d1fcd12862b9857706d6150c25086588e73116478040cd88de0f2c6c98738800303340004edb9db60e42739ce730ab93b5e76b871a9fd3015440f4f4b80aa1fcc7a5880681370f1404d4fe7817a051a314c6010c51038e2f080e31d813f9620085e29fc7137c1f34fe185fa17262ee8dbc85eb172417a4fdf845e07e23b0c3610ae90dc63b08370905700ac026882b00c50b1e17f85df03d60b1a7eec4ed1d3939de18182c48e0b0c0c2eb8dbc8db30f5473b46b981220d2438286b881ab1b6406a47278e2a1c9a3d0c7a30f42009a6fec18b02d237f404a80150fa53d2e1b38f4a86ab01041aa4fdb8c9e06642544fd98ba617ea05cc0b901e204fa6d3c16d1b4d1e061ec87809faf1704418838b1e313f561df8da89fa7017413e42c186020b027e8c0511b3d019e03384709f371d9c100804d014600ac03080f106ae3e6a41dc00910753a960178ea49f9f043425781be9f9b00fc6b54ec5809e3b143a04fcb831a06da7e4c42b00ed3f1e1e181711d350526060818902913f1611481c503e93f0e117829e9f8313ec27c85c09e230ea47884fbf80621cd439987370e261c743568ee507213ef60a88e9c9e870f547a14fbb8a760f0478c8dc9077139de0288d730e3a39dc0524fb9877e17ca7dbc4c507c53ed601b838e9e871c746b980511e86028c7d9c40f1ead3ec6138826d024a1ef40df4faf809a39927d6c04f07313eae125808c8ebb05443ae446d871e1d1c2364fa9815a06fc02d805d0f953e9e09281be9f4b13741f44f17889a3bae1e08f168bcb0f04775411b81ee1792089c11b059a044a17ac2f50bc53e8e1df8e9a9f430ba411d4f9f809a0f3c35986b71ae61ab47cec0a50146018c7c280f106ae08047cdc2f91af93e660ac85469e0f3c1c0304f9789ea3a7239cc73907bd3e5642d88590a522122756c0091d593e4e35b87151c6b00f471a4f91809203ac7c7c02103f53e3618f88869f130f547a14935879e0f7a322c0b70c891e060c1878091c3057c04548df849a024228dc51b115d02661e18177013123762e385e28cb712841b5865a867713d42788bb4866f0cdc19d832b12850c9e46f832111ba0c74470432191be0c8419389349c4f094c7c4496592ca24ac28f89289277096478e4939809a389c0314937964a094c62d4933855624ec7c68937065e237246fc8df12660ccc49c4f8d92760ca419388e892770ab4155893b12660cfc46f4d03848e36dc6674b379b72340c59b4f8b95c605645594f89849a324a49ecf89127a24dc18e893a9f133e2449c832912693e26191833512653e1e1248245191503fe7108f8481f703fc07d80269f0b00c40304f83806e02327c0c3cf0f7301343dc80a49eff14ac4384d038496340a3aacd6f1ae60f643aa41d784420ad40eb4f7d89e20e427bdc66701213de636a813e9eef0e447bacd8903ad3dce026805114f13a7601b8e9c8207040c0134d0396c6340c1268c9e96c7091c1218ca4966f2cdc5b18241167d028602680a09ee301441ea80a89edf091c39e4f6d80760e3a7b5c22504422b0a59bc24b048a092459b4f6987660ea42ac46a38d461df27b3c2ef0eed2596295852112c91cf601b873d071d3d961d98f638bde17b42b84f61809a018a7afc04901c939060188e409ebb057c3534f5b82aa335a7accd6d0c89258e7ac85270a56258a7acc92b0a4a249a7abc17d094d3d5639a8f538e261dd27a8c385026a07027a7c6b70d6a1c5439a838f07be0fdc2578486891b01441cc4487890e) (ReplayFast.packedGroup 6 0x3b8c2d18995143202aa4cac2b1132902ae05580311dc61124057819502fa1ef4092899702e60af437c80e919ae02d41fb815d1ef20e3a4cbc5a31815265615589d7100704ac3a9c17301c91be60b98df881573b8c0be85a3015e200c0558acf026a1be40388a1514321ef417f83050ea6302a401c449015e06440ca88071b3a26544cb8aa1002a04940b980e701ca37ec1fb8e4d157a3b440e08cd70e2e12bc0ae862310053b8e3f58cee9dbb39c46794edb9ce22d1a393c52f0e4d3b1e3888d909d8305cc0494eb789623ace3ba874708dd026613080989d5700247994e9382e60702237c44907fe055c237481189c22042738c59d0b22333a734c5f10bda12aa726c0af1e4e0aac17e889a9c8b078c074475382e61d4a721c42b03811c9e3938d909c0f05d40734e05809e00c4772475983163d12309c0e3058a17742434133808604cc3094753838210ac07446e19c6618762f584408827172407443fd87221d642a540b98eea1c5c6c986cb0e2235bc1ff8157016e11242d1898701ae11bc23980b906a618740c384bb0dc21d4a1fcc3fd07f2104a6cac4051b2937d631686331fad366e3888d988c2b10542e043198c2a0c6220fc483083e1a326cac0bf07e928de51b86aa98ff10547164a45889a3b8a51bc7131c6928be15e8f90945718fc3474a1b9ae201c24f7c261012504b609689ee8db701fc36d40c18182009a505c2ab055e07ea1e5c3c907963422503ce35192527d615582af0b5e16f427e81fa823f010408f80bb01cd1e663cc8e3493e308c411482ec81fb03f417649ef857a3d7a4f3c0430462279a449c02103e909e60cf8893029d068e13c81a30165279e15e81f48eb71d6c2a549e5817a05b407342a580fe0a9211cc459047127862298eb693bf38d464749db8106015402187c093a309c4058835d0535273e0f98eb293770034734497b845a0af40fb497989ea2ff24bbc8c50a3e231a4a3c24d191d22666ca80908343016c0d048458bda17c40cb84ac8f370e843cd47f787520ecc2af476d80ba37d2383c70702b2059463f470798da056c69446d587fe3cd43ba46bb8cd20242333c15902be2faa2b5c56b1929189613881950165168e3ba86d51c55168627a8cb88ad7093466f434984ea144c793853b0aea25e414d85b9070a19621a2c6670ee90d0e1e085590766120a168c3c9059f013c7df42a588961b8a151c04f1b3d0506224844718ed04f615882ad0299035606a8a44820b1c240a640d581aa3c842b540d5908a284c082823f006e023435d87070ad6035450586350c2e0a9415187f706920d140af836f0e1e277a06ac105047e00dc04682a90d6635bc35d87070ad60f0423080d505a2168c16785a1054a0a8c2a2889914160d241a1836f0c4a1ddc36e876d13c2050409e844b030d1db60b5876c913300dc082823f011a15ac1e081510f62282c0ac876d113227c24a2c4b507bd21160828a07006e01ec15382a9047e023435986970096207c4228a1291330f2c7a7456b820a08fc15482a7006e01ec04686b30d2e012c2b5476d88a61db2082c0d5020a26ea320c16b03161904449c0150159184e11880708ad702b40c58612820b04142b547018bbe04ac760461393c21c0450d410589da041401b83910e361af430947f7848e0a9415186170c6a0d241a2815906de27d2309c61301191ae61d483b30ac115ae0828f110ab6185c3fb856b0e023cbc44986b913a239844f346b9854a0a8c01b86b89127279473089ce8d73091c0b286b88fef156c30b8105054a0a8c01b86350c26023435d8707140e282c3fb8a2a8c27281c1238a0a8ad70a941518037146e28bc123808d0d761c1c1a4815f02b2276c73089ee820b035408289ba8a27065c0584239817a053a082c23905320a6c18282a1016236741ae810500ba25dc1764239854225e413682710a26366c11c829f06fe15ac30985ed113515ae384856a911f177c6de4613854a381c51142399c0a0a844bc85131b3609c413682388ad725ec18a4239854a0a8c511823903d6221444783150ad6184c4494239854a0a8c11c897105fe0c54442451384e209b415089791c0a00dc2ad8899053e0dfc44d85b30a2522662ad82a112f209b41388709128a08b410d82a10a2622642d987bc928b0a94151823905fe0c2c4a38525128925ee2d886150f7a0bb42af805b0fa525c62d485b70a05226e3de8e4491330a844b880ac8a270a9413682710a261c2444c8519113525e613a853b1be6207c2ba8299053602c4082836b060a35924b8c05b05da25c44bd8ec512f138ee39b8fee9c6717c408382ec9c0b29146db8e049c0f22842b5889a9c0b38142c28a129c0b3fa45114dff872237be3cc8fee9b6f0e7c6bb4a4581aa26ea520c03d1db5075e01c81d6946b0f6476e4a11807a38ca19bc0311c850c8619b832093f3112c74949eb80563bb24f4c03d1ce127561df880e93a7133c7ed49cb807623824ccc24b1b6d01e6129807883870a9c0e14699854e1a624c9c03b1c0926460218fc4891b0f5424643f588aa0fd24c6c18f1c0d261e0ab8dfe906f37bc0fb47f786de0d1234dc843038103564c38a111416035401b807d05520a9c02883d50d363bfc361815102be028c4e5817d0fee27821a3c16f1d55035606a8159141507362668ff481ab0aa415285470d6635bc0a08445027a)))) (q (q (ReplayFast.packedGroup 6 0x13bc02680cb019e3e0475186ab000e081412a86990dd10756116822705d90006078806108de00dc5ce8a95176a0cec1118e351cca3a7438c871b000a1b9c358800103a903c68128049047e03c411790051072321c27682bf1d3a13f40a885b30d3503c6804902500c237ac413884115a600dc04586b70d5a1acc38e8d730192018403d804d1d463bfc0788ce8908301844208d2b15e205945714d2b82a201240308037009a3cac693815b0256137c6358e090e720fdc695838f07b21c4c6f64f2b80c2059467c48419082335a413d009204a37ac02481751e560eec095840b104e1edc7038e091d720de405d81a49e5701846794deb8092018401b8e5f02a237ac7c5815b02ca31ac09580bd0e72039c69583f71e563fba7c5c06119f1397e03080371d3a022c35b86ad0a4e3d845694deb847e012403080370256102c4a08f8b081605d409580e91db6177426a83cf1bd63f5c72f84fd201616dc1c286389bd7086c6f58938a04b01848128ca484070eec229840b040540961268cdc9f9f13d465b4ca580c2389c652446f80c22b4c0308faf1925035e3ba87171b261b2c1ff85a3016e11bc0be8fcf01ad408e117883b1afd4086276855a928f251c66b501f87920f7a108c211042a0bb280ec4df1fe9406e604824d17f1406631a84db06853f761e0855b0fee3f742444c21984239540af8d26984330840b28c3aa02f0184608500b809a1c4438d87151ae61ac439b900aa02b033c1c7501389be40461cf83e89f9712fc7e540f1806e3d841ea8f890bd20be4026876701460804078414d817a059c0a64eb9889a05d475c4899806e059444c90038c42205a702c3c91c09394e09390031ca53f160208fc49afb1f9c01b8f9e81e303c41ab8d7c9fbb05447ee4dcd897e37327e4c0bd1bc7059c072469b824e0104038869b024e01047e48de2a0173a8c1e78935014604342578ef49db301347b083cf1db20292804c06117893b860be8ee0893f0f6c2258183093d3abe02080751d5e01da7dbc2ed14d20a747bec35f0ae9397e1c8838f09da0fdc72f4a6984de29a24f7c2b113dd3b8e1cf83e4990f0aac15781f4989305f47674a6b873e3eda534c27305d9282e6bc856d091920b60248a0b002e016c41645b5855616d2515ccf50a5e3b8a507c4171c59138e2d385b10bda28aa030c06109c6283c36344e38b1e018401b90090af6402c80885131b3a02c402e818b032a3df438d86bd01220544534838509c63e947258437038129a60a88a6914d6321c44d815306fe1edc6245011a01215ec805806104e201842c7803709e20e4438d86bd01220544680838509c63e940de81c1032e10dc725500b8af6402a514ca29144a1ef2807c16502b231d2806c45f077140262bd9008a017164467a500984a6337a803c5b70cb1283e79380af04ea08fc129829b06fe283c506889a9bf7059c6fd4f138a2609c426481971cd23bf402e812511360dfc7894e019c021dd2030c0610d8d4016117883b1ff11ede26f87b680c30184129858f19c1400e4218d7e90730124093822f107235fa61fcc3f19c13ffe2f685769fb72e940a98b989faf05d472f4c3f82be059461f4413825605d420584131db537ee05e8dfa820b00340824fcb889a3d0a7e2c1751bc53e4626683e89ef33c6c2ba4f5f82be02425dec22f1c3d02862f585ed0d250186050806104a30e7c7d240a181421b1c1288591191d02860308385006e3f0c11f859119ae13c41c8871b0d7a02440a8816502be028426d8cee814307040938c0a80c32ef427883850142138c7af8f79047e01841298aca9ef300dc1c8871b0d7a1f9c0488e0b02a20e1427181c102562a727afc4e3070a3de411f80611ebd3de6278803707221c6c35e87e71ebf135c56840a18b222ef4278803707221c6c35887111ae60e14363823f0142133c5678037009a018c10d829704ce02941ec8cf081432b3c030c4f1006e0e4438d86b10e2235cc02680611d42018c0868151043606ec05082969e8b0cd443c4bbd9ce21c6c35e8f8304a62ef279ec17d1c293cd60ad882a9e5f09cc3268576814305f413380a09deb05f40dd454b89ee152a776c6b50e261d72772c3a707cd141e20485069d1300dc241848907ee054435d413380aa04cc7444e71806e3df2055ce7101563322771ccf1092a315a76ec3ff088e3cf276dc4d50816121a762c12b09aa05d424381bb1fc203a23faccaf0fea312a759c0bb0835381e095840b1c0d3aae63a87f51a81204e02488129bfb0f441524df9844a3b12520c0550fe606447938135008601c450a8a1913e127be15580ea815702ac7f68edc932f131c77a49958a321aa438e8ec28b6b0bf4176443f8b4e16d42f5840d087d204627a8a409017103c28c83948df33aac6fe449587ae0a9205cc4c3089a2092055c0ab1c3a02e476d8dfd1ce2315a05cc0ab1c3a02e476e8e7113dd02e676d87eb01563b74738809d015a012c37c8cef132a00ec05c85a31d661dd424984950e221c741cb8ce28df33b6c05580ad00b600540578f270fde1fac76e8e71013a33bc50c8a15159e0494176803110221be467b8c0b017212cc75940ab9ce202ac0c58c56815705f476d8e71015601144cb8e7119de202c76d40ab9dba39c405589ef9992160467a40ab82fa3b7476d8e711dc6168c0558995981605cc4f740ab82fa) (q (ReplayFast.packedGroup 6 0x222c1e08037011a1adc38a8e350b0a27dc72c8a248197287c408888b09da3ef450f88110b7a16bc06582590a05032e50f881112660e14276888b1d3a032c0ac816513c604f450e4933943e2044276888b006e0ab4155893304560e4474e8321131e16148058a3b069226f2499c5bd0b5e140a445c933134616bc2df8e9702e63c1420689f7055628344e68a1d07fe0ad444549339b4624cc2c289b29267368c4998599136924ce6d18259069226741e7822b12fa013401882ab0b66029413382af070a0a5c10d80630d561c4c404839107ee13b480c81fd135601243ba89a08ea70aac15880450ea5200e15582b1008a200a46fc3c51b51231627a822310e1221e15782ab008e09740fa413d82d604f2439c53b07823c62420c15b1d3920462ce8a088fa70014055475982d23a6a393c51f0a5621ca34cc2e105aa0abc34c46df8e263db234dc0371d3a02340a88f4e8bcb17941238a0c8d330aac11d81f48653221c44a83291151199e2de85af055e0aac12b804709fa07f2115c259045e08aa312c9f70c27093450645e585c20b7c16a82e30465168632584c70d2115ae13a853b0ae509e622c8278897f010409789ee827b114c09e449581ce0c04076447b800a2b4a237c3010c25114620086de889f134c31a83c106863c242ac43d789da0d0a1aace3705450afe0278d9f1c6e3662147c04f13d1081601a88de834f0e7c7a54005834e3af40d38005008236bc0b98807051e024a002cfe9000a2d3c2bd8fe9100e09b428b82050a02001459f835516d5069e71f82bf034e3fa464a41a780aa0f5c2278e2f0be63aec0d387d2889f081415f8e8b07ae378437c844f08a215fc64744519962300465e8c4d1d6e32da1ebce3f1d160afc1028005167e2c4459e852f00763cc4591849509e23ff215fc2051fd20afc7458de10df2113c1eb84511b221c5c6c98c1319be33ec67f8c5d02ae3b72228cd4b188a355c6ae8eb71905113e01f80551f9a3e8c40387f3051e069c03843d7857e1be47458fe907ae3644388857f14550f5e10284be86ab143427a88c4857f3fa40028b4f1d1608140028f3116962c941eb807f08961c9c5a64233934a268c176422b8086321a102cdb71e9200145a38f49000a3fa42c28b4e800b018440387f304e2064411980051b5e287c510874c800b001411f82331e621fcc0be880704da018410282bf045e08ac4ee8a5d0b4627ca15fc005046601e2002c00500aa0afc1cf8354857f08cc0308205057d10fe71a84f51ee910be0a98c68846736dc00242058dea001602a8005040a3fe403c80371fd201840028055040a3fe46d78233082610fc0488127085e1684237443f9f261a64658442f88f6081600281351d7601e40308205000a0afa102c1351d76001403c84d5026a3aec0028061006e081421781c0840b021c09a8ebb000a099426a80550c4a01841bf8385100e09b421f8a21040910fe00281351d76018401b842f82a2024435b8715140d08160dc81910f7a08142d78a390c7224ca115c0550c4a3aec0218c871ae10016115844f1b5e086c7f48e8b079a01547fc81270ad633d46478811000a2844671422b889e10fc6d782331fd23a2c1e680551ff2049c209847b04561684228842e8b43062c0b381b6885f01547fc8e8b006e3fa42c2870701221adc35a87150e6a0e4427a8cc3128a32fa115cdaf045608cc093804100aa18947458fe909c220e40508e4b0f7a10bc4f7447b9b5e01541488d9c889f04d4227847b0ad73aec4a3447b889e04d475d8fe908a316142b5444f889e04d475d803700aa3fa466b845117fa25e46118c3513d20e44002871b10221af410d80911c7a05940ac800d0eb1114609a8ebb006e335c0af869a889f01547998135089e3aec01b84511c6a2fe2228c71b0d7a02443338c08889f01547998585026a10fc02a86251d16021c7f48451015a0d1409a8ebb1fd200dc42080910d6e1c541c885a1071e0fdc276819109aa0f0409a80551d163fa40418343089e0704403847b04da28a411985e4889f13541bf81a90dee121421e844f083521060af815318d911461c28450907304d42708e148dc317c421e45e59c7a0a7c00886e088a313840e08e4b02f6114421785e48eb330bc3ac8bf0904f0e1426d81c085770aec0ac816517e51d7632188c28dd300dc389902107211b9e34884330d1d1b861e083b90a9e3a2234cc585198110fe7f4843f0c3b28942c28a14887f01547f48d7b0c4a387c119822b100e0a4409a8e8b06aa10fc34c81b7095e135427081510c3a325c64785891929187671a87171b2618742c285991a0118766058cef19e20ffc71c443f832210fc1768e3309aa187234dc0910d6e1c544ef42058b62371203cc07904091a6614881bf0dc23ec221fc7bd1c6610fa203c407017e039a2d9c6c10d861c4c3568e1307210006804800100c200dc04686b70e2a0e44359871d19d2146424644bf8b0a33ca237c46f02b2059463e446f98d6056c69342bf98220d1467c42059c4e3372078c05113d1001e1dd8fcb097e1acc388875c8003000411f80071d3a13b409a902309ea3292003c0f1202e057c0308cdc800303c400090091cbe01840038aa702be2b8a003c061000e308480b815f1e42335a003c1c900c230440a88061006e01ec140815f000e402c1c280cb8b323382003c391071e) (ReplayFast.packedGroup 6 0x5940ae8b268e4f0ea425446a58e4e1a94433849110c11eae6708cdb096a335a352c493092e22f224dc301093516d6180835b093723dc2da442f815a09ea10ac35b042a16d206dc30101b624a2044c4ab11a6239c2328088865b19b4196434182a211bc15d41f9838a07e215dc6a506820aec0b0842e86831a944a2432b8682227c195888286830d04197887a8237126c08d474d8e9a3aba393c8c31176126c43146658bd617b434643779222199448a432d922219dc484401380260e1408b420d91f623d419688e281ff086428a40df8bda0d7c2da40898cde3552009c0df12160ddc14c801303e23dfc04440df81120ddc393835b0bde085c2da408986b2227406f883d11020c0400988c70bbe0b1409780df10b60c04485801301be231c2ef82c501b638bc086832b16862b2c04487ab0f5a083402580fe907b0ddc009890b06020aac0f882590f4a20f448689030bde249c07085150a2e15047db492780260d644ac866b12de0cbc66e858f06f30e1467040df8026037c2ef88c686ef242c0f5801306020aac1bc8d6512ed004e48583010026089c1bc837711ef169c13fc12b0589004e00984ed06b20de40d681b1124e0e9c1d4814b11ee09fa352c92d0d4a2c3c0ae8b1c8d4b0554352492d82be0aea47bc90b0602077c0f789030bde16d410c80e11252009a13fc90b035a0de42768301055620ec0568903053217bc10b8a6904fd239e25588d311ce23dc1968cda92530b142d680c6924f242c276890306f217bc2da8217053207bc10c8926802713b4009800b075a249e4b181b507ce38f41d0490b82560b02070c21301c1240e4968931125e25b2070c21901c124062358469116d23a647489010a422582480c92711d31464293892891af157c27e45a984a6188c4744359835a06c42d4835911ae35a418948d7875e2c5a46ac3590629234e46988d51202126c48548d5892e124c48148d391aa234c24888d69bbb0174056426d80ba09b405945a986020d6416285a906293716460885708ca214a460c85d1172119c46048ff8c46058c1ff88fe930b2df458f8163130908364e7888e81c303847f84209841a08226c5c03107b220ac72a8d8b011536360238f4c9b171adc35686b31ae63e6a515c3cf1c6926e603b89b91bba28aa6bec543077135ee22c8f42962f0ea458b4d6d80fa35cc37180a3088a3d5a695c3d51f1203bc20783b31c59001e22680069a4f013c7df8fee8d3b00c434e87e69a0f14ec05782750ad6186405885751ace1562681c03f012d0f3e1e787110e2a35cc38e87371a033b3c7c4849307bd11460f18450841308240134cc18106363206bc15701ad136e26d8635090d16ee3278367095113fe1d58f0c88bf16ec2db845e89d716a427f41c7804a071c2dd85b709d6403265fcdb1053924be290892e925b14ac28f852512593296273820e962f0c4c18a80bd08ba2c5a64bc04d11a300c44684c6d877e29aa39dcecf0e76407a635c40b1d7130860c9819913e130260158e31091927762ba8571042e1452478ce7b1ada1e02467c04f13b9034e1d986d881a31c4c7f940cf81a2033c06940d1919e03444784bf9940e022a102cf9304090e4e03d844707b20e4a5f9c07700ea01646b84a37946e3d825b1cf670ed5114617f85c8830b03dc0c284510bc50dde15582ff05d90dce1bb82cb06e5250e19e832d1285252618f833906622522512c4e1144928466818a1096c30f044194973848625ca59ec40b1d8928ee2618a3a965302f476446679b46199a05cc19901712c8e0ba8eda94ab032c52a4b17810a3ad23edc07f0fb5000e01680028c1f183c1dc4b1187ee2bc60268e4095c704ac7494a3b889a3c8a077c0510c9615d42b882670a1203ba51cc4cd188528ae03b89b91cfe078c0724a29815e3c9c44d4a258706399a50ec17d030612a466d4a1193323372503c6b30d6e1c7438a848d0a320e42502cda30fa51b364998ce085f31484761410f86ae0be4100810f0d9927fe0b98e2e93c7018405549dd87923c1a4e4c31b04f526f62b8831b1b91029e1ed80a681af00ec06b49b9801a388a4dbc24b16c511f623e8f88933b39c41258f7a931f3fb4683498987523dc47d98f88930b0ffc429497d86b60d9c0df497989e213d459f4975878a1d62479c45302de1212419c635106513066d98175027a3f8476d441f82c63b7220ac4c1089a38b432584151bea107a477cecf026a3cf2476c19f095113a622a84570766192c78e855d0ae218c47694327842613a428a4321864e0c8447988ed063e23ba479c331064a23ca4b9c24d198925165b08b1702ae2ca2499c3c10c6a3c72445c1731d35221e0ad808a820b05c422983c309aa1fa42448ffb020920461d48fe28c4b0184065413d82ea04ac09e46138dae04fa25fc04105560ac40938de2855f0b8416a823b110d0a860208d8a827b102c07440cb943e0a84408888b006e032c09e8e550c261894046873d0d6e0fdc38a8e35055e26e44ba89c91afa12fc4c442af85420abc155822b04b207f4024898512e63e7c4db4625855e0aac11f89330c49184e50f88110196222c09e8e55055e0aac3098259126707f402489cc8c27204450f888b027a00dc312808d0b0a1adc35a87150e6a3fbc71a8a050ede27fa09eca1f1022032c445813d0c2627dc50e83c11cb21614512413d943a))) (q (ReplayFast.packedGroup 6 0x2592190cce1048e334a15dc5510a9a002c0088043065e0462157c5530bb213b415d804303d20abc4c542bb8c0e17b40f98049008e004400584f90a9a15442a985d909da3f041dc845b0576376c31d42bb8c6a1a0c0bd837506420aec74e8b42855f017c14082d505c20abc11d8c870092182c11285e5134216fc2c3859b136626d4499840d13560ffc48f460b8bca1a7223fc5f10c1611fa139c273104503f618480fc8c4b181c2e8867f0c7104e6312813916ad1dae306863e8e63174c27e40c1810a015c060470388b223b2380c68b06550d8e2a98dde8287050c1b18c1e8d7f01044dc4293860a0a4c1c346b98bde085c17646a58ae2085c2ba4677806a09340464203864e14541c5802682df05bc10146718c6a0f0412c844f0abe1fdc27d8e8108063baa070c0e11699051e0a38a1104922d02337c03701221adc38a8e7087c70ea41f1466b8a760f047b188191bb6330207ec20b01f9199e0af815318a9198627e89028c533eac6ba8d808c4b05840a98c58891727bc6ed83c1080e398c245461385fa0c140fd46018c5618c440c41d38062074a2fbc5dd0589178e05b844907fe1dd438887171ade1b2c6c98f3e8baf18243fe45cb8e361ac43888d731db1171e3a286fd1e2a11c22e2c03105f3013c17c8062819b12c422380cc8b871c4406984868b6b075414e45ad88a602f475345619cc2062c0b38e0c8a471c74702449b8f02060c22580b70c261b02243c7110e2a3d0c39b84af203d11fe1f78fc088eb0ef46c1446f806238847b0446b89da3942234c04d1ec21afc6c04359877a341c7fa434b85f207fa1a0cd9d00b60a644e881d4865f11fc23a432d86d2181c78d8db50c7621cc31c411b8b8e046c2fb85e286570c1c36842b78212012438240fd86ce03f2104c5cd066a0ada084c5d71ced040e084810281f703ec00941e9865608240f4432b8412137c7fa8a1e8623149445843018a5e0f6c3984209941201844d185bd0b5e151450486670a0a200c15589f7141a273427b82b5111907e68098a0903f208244d141f98b7228242d78f49007e1fa431f85bd03f2141452a880305560c0466b89d713f6293415a84f70c46253a180ca091e92164452a41f9941208ac11781f885f7192c41042ef877e3b8a163c4c3032e2002160ca551f722802158c17b03710a860158df8850700ac0468dd103fd09fe15582b1054108362a281e88413189450a41f9808627d20f4c0cb142906d6448831d113d06c60d8832d120d06c633b8671122106b65a48ccb048632420c2c35f0cb1052e1258cca81b7010c06d413b822e258a09cc157164d038e01f809280d31a9403440e1936e36e206dc22903f10226175876c80db29dc1118b3480d3243c47e84651209004e0718359002606d40d681b100da061409582c1058e078c0f48093011237141ac801300d206d40d681b100da061409582c70582078c0f480930112038c24380e101b604ec0a582090ac204e2104c3ad074e08220a5c3b70762082209dc7c30f8a082209cca11028e2d5c124898481c30d641808069036a06b40d8806d02560b0411482c50bae16b4071814b1e52106c21c88110741022607184870682219c0a586b9065501b60c28301011201b41ac889d06b214ac435406d81c20c04009806905ca01b41c3865f035a083423585cb065e180413f877b0eee1004177813b027206b4432413b86a60c4209cc13911ba0b2c3b5813b10bd083643b812b06020b142ef88c90a52232a070c0e3117206c40da80e3090e22dc0368301002601a417283870cbe06c40d6835901c611a4070891b12ae0d4c09d832f0c021dac63487031fce1df416285c304fd038603684690602004c03482e5070e197c0d6835901c6171410682fb0a52148c070827f1fca1dea070c0e306021fec3fc895312aa177c07082c484ff0cbc314420d923224841a9813b065e18045b1862880db0c0403680898bae09fa036c70103623e52034c01306b20c042da846f036201a42eb8117058a1a2c21b812f04760224766806c811308ec47c8527109101a6237808901b606c40098069069501b646d820d11d6238c1418cc480d30c0411a8dad00da01a403781db0f8e1f24013434b836211bc3808f94830b04ac3354147998a375466e413985f6237206fc66f0cc2244a062c0470129022624d835d06b202241d980c48113126c1ae835901120ea4062c1b1029502260d881b501120d6424d835d028e3f9c0628f2908360c0416285d701c610e2044c35909360d741808fe7058a177c2eb85c3058219ac09c846f01be109c044856103c60d741a581b511a6216c42b8855108e2174424866f05f60612044c35909360d740a3842702960c047f382c50bae114c006866b08de037c00980e306ba06d41be809510a6215c42e8263011111be0da846e90c70f142ac43b5875a0ed424246a58d4a119c23489688d4b259c235896a88df054424d835d0b6a037c1ac80e306fa04ac335846f10ce218c0a3814b1e5200341d4809511020f8c21386a519b62dec0af8c3891033034440815f19b122065bd8b8116e21a9425a842711550cae131832b19b1218e0a8846f05820aec6c68047012a02c4431486782a224044604863981a219c4318b8f17a5219e7ad8c7490c7316439383a902aa338466d8a1d096a218a430ccd702c605745f8483d998a) (q (ReplayFast.packedGroup 6 0x643d083b1050201d42f1821d0f220aac2ee87c50d2508761d887970f5a0bdc33d807505ea1dc410e834f069a1e143c981430f060ccc1b94363863a0d3466b8cdd0e1615fc1b840e187621e5c1d885e301423b9403a80e1198a0a2666b859719ba032c30040e180ea03841d885e301420a24282860100ea1e4c306876b06c617443d385250f590a1603a87931cb60a143c74505855a1e4a144c3b10bc6028403a831d051218041558790851301d4070831d0f2211440fec5050f12149c3d340e18762178c0508075051207a430080e10bba1dac28840e185120ec42f180a100ea07a46628601004a004436985490ba2177c3b581fd01c21f622a4c2890762178c050807503d23314300802500221a4c3e285d903fa175407085250fb9038619880e10a921fb22eac7f106621f822b6c4970f450a26144878c8a2333143c6831f0f25125e1d8867d0f2d041e0128023002200643d08075075e0e2c1c487c50b821ecc3f1810719b5007e1c5801f0a210ec62f183b100ea1a2c31c4107820e125a1d8c0750f120ec432487a90bc61a2c2b643b18f12007c3eb807507620e2c00c86831e363bf40d985d4892334142868d14820f123c24881070f3d14160f885048d2b15fc5ae45d3806e3afa232c71d1f5901d623280750f59119623287b8892f125c3c2401f8762004400f801900461a94101857080eb119403a450587161412232c38b08ca174c3d6851f0ef51196232820b0f4e1a5428c87a88d2b0e2c28a4465876211942ba86490f5214643d385d30adb147c3d644658bc6119434287ad0ada0ec41c585d48adb15b4324c38b1ac5175610785728adb147c3d444658f1e1e5c14281e90f5e178c2f6838b071220b432586490b82131c3cb82850bc61f241d783a7004a004400c80230d2a1e8439885d50f52120c3ce856d08ca346a416c78f0f2e0a143e483b10e6215cc724879306463312414c2db1f41041e1c48107083520860d287c3841636722e9c3b1074e0e2c3e185d303ce235a3e4c5e30f9220843cd47c987161f2410787a9045e147c28c87ad0f861e9a3e4c7b90f5a01d603a87c90f3501d6008801900e91ee6295878880eb1ee403a482189ba3b923e1c38b0f85206613f8e5290070014565465d87ba197219cc3391285200601b83908ffb0eec6e647fb808a2792380c5d10e0103be1ea80ee89d30ea4274443f807a10fa3fcc05d105919762a289e289c717ac2714073897e01ca0ebc24103ad08ae115865c8e630e2c10745df87161cc2282c5df0a091f5e1d887cd86b63df23e4c3a71dca10cc1f247c785b236823e2c5ed0c0e2062104c2f104111f0e2e985028f7310dc038477d9ae235fa075c12b01d51dee10787a88eef35cc38e8a0a8edb00ac3dc42c98bc20b22369c31f063a1f5a31cc52b0f590bae2f782e705d617b43e6451d9056302428e8e9c8c1700dc5fc45e38bc60e2c00880190f3638f410787a90a32147c3d38fd90f59179611284688bc7137c77245c782aa00ec2f1455f806e26722a6c08308ae35f2245c223146d09261248cc883df077c0f7802682271b4c08944798e2a1cdc80f43e1831e3ca21aac3bd04b2157a1a5c3bd101d0b16095840b02ea122a157c5c70e69033e16c82c51321011e06784e1008d04661ff8af0808f011c021855102310836112882a83db166466940cf841a033a0e7c61912c9011e10681cf008e133c067c011001615442ec86090c75011e1aa81cf095e083402380290c2e033c15781ed16e20d2c5b942af855e01240218047005215342768a6f07221c4458c846d0e3a0a8c59041ed89be073a067c1cf055e07cc0f680290a9a13b41c88e9d0e22054438e83e10bca033c23684f90a21033e4b2842d086a033c23c45e5841a0abc02480430a9a2a8c61282a308da30f21f0c4ed00520e4438d86bd1f06154c1aa81cf009207b474a832f10da0f84143829909be3052236c6a50c3215c21aac1cf03da154c2ec835487c3085c30c435590da16642ce852b11621a24380829f19a50d2e22383ff08d9073e0e780430a8a032c1a583e106aa0124023802909da17941c887150e6e3fbc5528e9514fd17960e7834b0bca0d521bac5ef06e917962a280cb07c2012401484ed07221c4438d87150e3a1ac439b8fef0b8a179474a8c268bcb0f840238b6887c30abc2a685e50ae10d2e0e783550092011c01484ed07c216141c887110e361c74358834b0b8a2db21a5ce95069630aa1f0c1cf06aa0124021804709da16145418e9515510d560e7820d008600a41aa84ed07c2182c2c28d388c17182c1c8871b0a421ac43a0460b9daa3b0a1f0c58515e50d5615784f90a9a27720e7c2af0a9a0d542b881cf041a010c014855109da14241f08a4d15d217941c88d410e221c7469683d11f590d560e7820d008600a42a884ed07c22ba46a283551a59073e0e7855107c20124605435586aa0e420e7c20d00920044005854d0aa217640e7840d07da0ee20e7c3e9039d11e64ae85211245073e0f981ed0aa60ffc49184790a4225740e7868b19ae24fc4a6833112b517962f78011001615342a883b90c1216fe22a8fc088ff115c7e04479924614ac4af42bb857621b222dcfc10873141c1fa432f915e148443642bb8a5622c2106c2bb0022002c2a6855110520ee4197820d08f213e42ec847f1bb617ac21c43758bd6) (ReplayFast.packedGroup 6 0x38c1e2825b1d2e054407982af06a60aa45c843539e26303a157c25b078a0f24224807f055d03ce01885cb072213b46c185851c6a300a001c379000603cc103c2f70ee903ce071859d17d9000e018804f079201fc370877507fe02dc0ab85a31c021c4438b871b066e35bc38e82890d961ac4272898707320e5c001860506a6179c2b3820701e6044437f85388e63167460d46e181c6167434bc2a917f50de634b837915a23d2400286d317c10ebe02883ae86f31a5c06586e10eea1c4438a8d730e6e407c7f784af096e035c1bc8f130e623d2409a8ba9190a312470a47318e222a243bb85c315690de65588f491901035e2e3837901ad1b8634b80e30dc22a6c7a48bf48dc3032c07186e11e261dac7a48b9d180238d42c285c318891b86071876b1e9200145ce838918811a5e071859d0e621b8474586970ef62fb45d087750e221ddc2e18c668d2f326c34b8bca8ef71de40718c068ee30e2c66946e181c61b8456e47318b3a038c3b88c6117da1cc4631477199961dc43bcc5c719891dc60718c1917f61e647f7476b81c62a72398cf551fdd1c2e2e38cdc8dd32fd43ba8c7c880f101c75940e382f2038a209cc6b167a1ed420946e1953e33142e38aac8d2b05a473e468b8e221dd2300ca951d4a2ed2122c24504823372083c8ad020e21b2071c3dd0c02038c34a87d317861a54071868b13fe1644369c5851aae32dc71a83cf0b863542345c0e30d2a1a2a34bce35079e16142ce8e351a2e170c68d40e38c021a54071869702e6164409783dd0fa6271c40c8599038213845f3469781c6180434a86968d7f16745dd469787ba1f4c33f40e38c021a54071858502e6222c09389ff07520eac35f8697095e070440c859114051a5e4ff869719291afe71a83cf090e164467e40e38d2a18042c281731116049c07183ab0d361b3c35f86d3085606e40be85910e7601d425b859d19a634740778d208da7049c7228ff68d9f1644351c59d193d1a6e1d4859d1c6a0f3c24385911a391a5e1e4834d07bd1a5630083c5111518e63548e128c03237c1ee83a10c721a2c4ff85010c023f3c456468b8b3a164468c463982e6237c1ee83a1079218e44ff85010c02214466e88ad02ba13d46268ac30e720b3c7f78cbc8c73237c1ee80ab0c7219fe2ce8591179d19261ee86488c73237c1e485850cfa0b3c2ce85910b323fbc6908d1d0c72334a33ec59d159119ee0a48dfa8c9302ac545463981de0eac6d444ad895e3fca11ccb2f17061164256875f047118ce00b8057042a07d2316c4570a860ee220bc41714d1189e29d8e4e889f18d4332844e8c4b0f0c04085048c1f017c26983c907ba407c46787350e660434389871d10123cb41fb840f074210ea306c5970d29182613d85768c0313c428085ef874222b22f1c5e70bd20e522f0cf650fc5177e1e2825b1ddd07be7b18d850771004600881ee81830044060454d802215322ebc0110bad17760088e2881f7004407d41038022040a196c011065917560088cc08ba3004475445cd802221ca2bfc011139d15b600889da8a9300447dd452180221f02288c0110c1114160088f18892f00443bc43b980220ee2249c0111ac1009e008802687af0f24249823f0e7a1dfc34d83f7095e0f5a249c6e90e6a407c2578fdc89031f4c000446b8e3e1c4c400445d8db212dc399901e88a3170c33b8cda882b3ce41c643b193e2386a1d7cf590e510e9e09787fa871714ec07740678c4212dc03389348713060c03a437382c603321b8c5ef1ffd0d8e276839106a31b64388434f89263cb2017c02f09150d3636c873285f31ccc39b871d0d5a0be2199c35f0d063c6a17bc7110e361c7435885c485eb192c23642f1876e0eac20a42af9fde12c415742ad889a3c2a155ccd309a60a120e9c22303a50aa671a8df71d490a9e77b8fee85130a9c1548696850b18d41e08fdd047e3a2434d8219876611aa109c5e105e508461238c8a84133f9c708845d11a907f600882130432009a0e7c01106d208420a1c0111b92183c32c411b839e258a083c4f11ed50256290848c803f0cd400f407589621cea012c3c9203e3bc41cc4023841615ca00fc5cd04121a8c313401984d200dc74240118bc6004428f80188023004403a86890f59006600880750d02007c3d4401187621e5c04a8075004a004400c80230f42125c2f18635012a01d414284810f3a0e2c1c485e30c6618b40fe879105e2041c18e8793055a050c6df85c10f0a1ecc2f885eb0f3e046c3d6410780ea02543168633020d0a1604a8075075e0e9c3c184850bb6178c316863503fa1e441998107820e33740f48ee50b2e335a0fec075012a18b4319838b07120aac2e082dd0bee07f4205821d8bd61b820fec3af074e3c7c36740e18c0e1744723409581c207f40128023002200643d083b1074e025c04a80751dca178c050821d0f223c7c22880710f3508761d887970bc601d4142821d0ba20bd2142c075050a0c7414442f587621e5c03a838b071207a466285c1063a18343c941fd87621e5c03a8011074e038414085f30ac60bd4382863d0c4a17443c8865f0f661dac31f8ee506a21e4c2fe836281c30ec403a838b07120384140879705ea17ac2e8856d0bc619fc77287b303d20d442e086010bfa18343c983630f220c0c6de82f703fa0a7a17bc22f0f350bd601280230022))))) (q (q (q (ReplayFast.packedGroup 6 0x13b417b8800806b0a141e48585006a08442cc805300560be41ef84af072a0c5c4f581511d0608fc027812b0692114465d8bb10b660e1477a8ece88a30f0420588f308250a161e48585006a08442cc805300560be41ef84af072a27ac741823f050a057c228428597fe0a1460244518d9a328a1caccb9050a330a18bc2110b3a00d41558c9a8423014c4f58e83006a11ec2c88cb70ace0002029c03508a20844029859109020c5c1ca860b02a205942cc8abb01aa33821ccc4e11de50e5611f834917550c5e10880350a72122455f860b02a2166465d80d589c23d42029c211050207a429c8451006a01ec1e480370b223e0c3bf873d0902166435986b70d6a281c25780d50e3a1c5439a848910023fbc231851909de153c3718399072a3c4c029840f0bd20fe45dc8f410bfa180c30289970c960c5c45045ef9dc220e2108c0350bde084464445ef8a7200d41e480370b3a3e0c3bf8c9b1572281c2588bad1d16327229cc599006a14e42c8848107ae18d45638ce1000a2ee4305815902be31441a38c0489030f742408ac28a7311ec155c59907921674155447b806a1b3a228c0350b0a2b1409a859d0b323284661800509c20e145db81c102a2182a01ac035009e399201ac0350b0a11ec56a8e350e360f3c35e845088f700d409a83c91c6a182c388871502a235cc39b8ecf1e760f7a01ac03508f6164406585850a7217bc30a8e350e361af47c1823f06922a2a30aca9715e638d478987151c762bda2f7c4f50bdd14e61e48005026a18542cc8e3509ea1c5474e873702a2056c0b283df1fde12bc29c8ba28c2b38d438d86bd0cee2f4a01ac47b0b0a00d42ce8ac90b3a185433f8f311996314c27a88408cff16745e58e3509ea1c5474e873702b616647f78ba10d36334a30acbd11a363a2c71a8def1a3d11ee306824d0c2a16441e48e350e2a1cdc2cc83df095e19fc23d80008cff0a1467045ef87ba000428080050bdd00d64b98035140e023230ac9730c1b00d46cb45d18dd61caa077c3850c9603bc34983b30a8615042fa86151c59117605b815501b10d3e6b9871d069e3b3a1c5c38b08ba2a122e1c28103d23c4a2b3c5670982406a2b3c6410ccd153e5d98005158112265d88005157d121600183dd16b602ac6c88b010c1a0f3c2e18b58875f097c499439d80060f3c2e18b8686f302dc1d7417180060f3c2e18b82814b01446b9871d014a3b3c133817d0ae60e746f2410782ca400a071c7cf104503163b88b5880070314001810506f103161bc86f901c6031433f856681c7031433f800306f205c422983c301c60f2408385d10baa2f345ca883319a612d426a83df090a1a5c39a410787ba19fc062859109c9031600183791f8e000c1bc8171078603141bc81070006114c1e18081077213540b88453078612242a787bf1d4d041e1ee81068cff19fc1bc80030b3a05c42298b6103d919fe0018de100060de40b883c3018a16442ce86a3005e2b82157c3c51a05081e0558be08007000c10382af090f05a471742af855e081c369867f07ba000c2c88975090e16742724487800619fc3ac83a912ea1644071859d090d1b4e7178169000519fe33f82071c5e05a41bc467f8b22081c071800302d23a6439887750b3a0bdc57045cb800a2f0a245c4f51159081e1bc820709161be45e1448b8916081c1bc80e30df205a474b85010676164442c85cb173914e60dc81c1031e0e145f2448b840e0de424586f912ea19fa245c3790df216443698379091616741e28a8d0ace174429c46d386f21be42ce8bac8d3726345e645399d4a1ab42ce87371fde2f32245c59d179d081e1bc80e302d2122c74b85850a0216443698207188a1f7c2e58858840f0de40b4848b1d2e164407182070da6140429c8e3509ea1c5442c87370b321b842e5c16319b914e61bc80e3158614e460042078a020f7402f83a1115a172c65b82071801172e02889951b1d122e2c8848a8a731dd43ac871107561b62245c48b0b3a172a245c69b091616740178c9e8917017c1bc80e3078a17442ce8539005a0f242458c9b1a4e327234dc3790dd216745708c9f0d361d62374c379078a17444ba859d157228ac56f4487983634643ba83cf090e3472370cc3b188e3fbc4c68c4086e70ffc1b943798b221b841bc80031e0a316a370c59d06f2314a36fc3c30be51a5e1fb86de8bcf150428343798b220de22e5c58519a1159e2c28bd08a731a5c54f4379800605dc6f083dd07420de42e585670a71172e2ce8cc506f20f740018de1074205dc2b3c15510a10de62ce800301c60de229ccf0519b913960558bce86f3301c7828c10820f140414083a1046e041a1a9cda301550bee31682fa855f167466540f389c202bc79380cd824a3ea2001c5910005019e29d85c31ce5000e0338cf91b46000a033c00301960abc12b8da31c5e33740a88067006203cc3ba83ff0b8e172c0668c811e262ea2079cda301e5019e2f983a91c5e05446d18cdd07ba019c3ba83ff0b8e1c440668ab3190228142648f431751019e71781511b46337412b80e307ba2a9c5fa8a05045e11245ce80671df2311a157c00301c60f746d180ab055e31943748ba90b1a0f3c64185c319010abe38580f381c63042001c00306f20aa4648400386f2000c10380e317d6032c07183c901e630040178b9d1e26349c62040f38196) (q (ReplayFast.packedGroup 6 0x54402982f907ae0f0431a82070b0a00d4572815f02b22aa42d68aaa806b01d401a8259006e0be472c806709da166417b8af884230be4108864900ea018417c8ad28423014c103821105f2161456a421180ea0f5c31b86350c5e151406583c105f200d472c84f90cd6166454c420785f219f207ec2471595014e02980fd00ea0f2404a81ff08de1aa428c8464812b01d404a852708d503f61bc805300ea182c0b282f91595014e103828103d201d40308053042203f40008a5d00ea00d42c28e831aae08fc77340fd840e08440298bc3006a0964140834d02a207a41a482d1203e12bc2c285991ab6297c1c28ef9037a070407e829a84230de4029c053059e01d4142834c80a701d41038061042205941a3805319b90d1e03a816505f22a3a029c0750792081c1088363047e0be40ad8aab07ba062c1a483a104da145c457850d00ea0594029428782ca336a108c07500c20a040f482f90a8e1ad439a8fef042200047898af4842301d403d83c90a8e1acc35386b50e6a407c23186e30a5a12dc2578fef1d3a13b472a82f9006a0964788858504222a1c4c08a99152e2a4c4bd8823082e38b2108c3491e262bda103c075068e081c2cb865d198a05945e54207869e0d1c03a83dd0422081c0b28cdc842301d414382110b3a33145e5815f02b2305c6308e611e2208fc741428780ea0f240b28363059e3314143846703fe37dc7da434f868e01d417c834f02ca2b2a1a3c34700ea151c35a8735203e12bc1e486b30e3a3a7435383f705f20f7409583a1101610ea1a3c07513d60d1c17c834e8423084403a437985f22b42167c3c9059e407a1b1c73d08ce1dfa1a7c59d15b90d364f58074868f01d472a85470d661adc3568e9d05f2148c2ce8a9e85f3164415442c5845e0d1a154c585055201d40028001006a08bc1628347058a00d412c822f008601d41eb86371c7a005c0fa82f31f850b161a682c5069e054400280750e0e1ce480083f71f6a03542cc871317d20be46af434f806a096401a822f00ea166477c8c3e869b0b1403a803504b2182c00280350b322fa41c28fc2868f102c7e2431784b208bc021822b1c7a0b7474842c5875e00d2155c4d5026a05ac0dc42a9858a0aa415580750c16167466e815f02b231941a38c1a85570aac03a41ed8b3a07b2162c2c505510ab61568d18858b16741628cca85ef0f3c40042c580ea182c156c16519890aa6154859d19a10aa606582a907ba02ac5e242a98a761afc01a82399ec604ca104c53b078206de04284530771064e29d86d882e314ec2b841278ca21cfa077c52d0db101d62c882a90326000c1ce807501de049c11c807500620e74154819301de049c0b883910006082401880510792183c1a78638824f00c401a853b07820d8c72c40ef80ea000c0938b7d05a23fbc80f8b83096e03bc5c54127832614ec03a8031073a014417b83910db218e203ac39d0326000c03a8127036e08e65c182ad041316645c541b7806a0aa40018127150208bc02189b100ea0e7414081e909aa04d471e80151086381c0e08b1f02a205ac1bc8b2e824f01d41548193006a000c09383c11276096449984d5036e08ac2f089ac836f2a1453f81af0b99049e0c98035055201d41e08e5909da0e7400183cf071a0e441fb803b078224ec72c804709f213ec26a8127045604d410e412792fe0b145374075873a0aa414081e9006a000c1a689b115022df403a8b8301de2e2c25b873b203e05f439a87330e8a1c4c38e87751f122c7c2078ff9024e08e442181b708920c5a077c00313620e74154828103d203bc0c94075806a010c1ce82a900060f3c03a83890eea05f45978bbd026a2c7c7048167041210ac379434d873a0aa40c98035000614ec1d78a7d069a0e2c53f43af8a763d8c115434d873a064c29d800314fa0d347f740ef899203ba1cec2a9032600d4001847d04b20d241ce89330b322c321cec003006a064c154847d04b20d244cf822b14da14ec14081e9160a0b447f7901f160e12bc25b8b0d070a208c32584e904e609bc25484a50d2617e4719439593e204521abc3c10c4d0c3e1fd81551be20c3c2d242bd89aa2c8c09e840b0c6a18dc15e86d108790c5e0a884710c423372154c59d08a1064e2c2819284d700347c742039ea61c7a062c1fd040500d6062803500062cca062c2a9006a000c0628a748327000c5a740c583260ebc1ca8357018a09ac01a84b71c6a1c442f7839c818b0c5c2cc80350006167406243af8b0a00d40018e3506ae12043888599095e35cc4778b8c83270c5c1d7853b0a8a032c01a8003072a0f7c0028b0706ae16642578b0d026a208c3258e1504e60e142b881930d2617e435c43df872a00d4001859d16023a2c5ac43af806a000c240858508f50e5613584b106af11e471a426b800609ac01a8a7484d716141ca859d0b320f2471a87110e2a0f3c6b9871d0e6e3b3c6bc848d07be0d5c28784b90e9e1bb41354395806a000c1ca8317006a000c240859d0b322d5c1d78cd2890300d400185850b3a2d7223ec003169911ee5418005161511460018b40855b1ffc156817d081e11f47674395800a2bfa18bc317006a000c2c88a81000a2c242c28e3502e22e2218bc0350b3a121217cc3c90d821c7c39a8d0080a72b940028bd4806b014c4f5802b079200d417c83df050b119c17b8fb48423) (ReplayFast.packedGroup 6 0x240a0e9c00303a63322160c6b70e2a3954157ce3517f90a3672a8c1483a7000c0e98cee8243000c09041cf8006073a0e9c1d3051a0bdc0018cd7048e05940478037140d0a366d181d30a76000c647828b86a238d213bc00319dd090e62b85c71815074e0018545006a073c0018bc10a8a00d400181d30a763d8c2b68132847b091c66b42218486323a0ffc00303a7335c1238e57159d073e7438c8e838f0cec1108a72835b1e1c145879482db1b643454053939215ca01ac03500a62f1205ac2111b91014e02983c50a76020401a80b510220ee205ac003178101d627a81d280a72bfc01ac05300ea06b401a80b51faa05b205ac005000626bc5ba89b1055e09d46ce805b016202bc05a83ab0a820f9c28a857709420dac34385b4816b016c13a8df30aea18641b581d50ff100d60b68fd516b605b401a8a81044a013c4d889af055e07fc01880491c821d041fb86ab0d5e1aa436b86ef0e3a166c5c581c706da04ac26580f30f6e02bc7048b8302fa1ef40a88b2f1d6202d440941c7844a013c14682670a323eb41cd83d1081e08f45c14035935e010401a41ad80ea06b413a816d1b3a02c400481c7077e3d340d583e6838f09d40588b1f16fa05f42d1818b165d06b603a816d169a404c1df880f0df233740d68d190b3635620d6cc1100761dd42e3871b15663194358883e82db000c67940c78d9238aa03ac0c702da237c03a4095874221b203ac07505ee36dc04a40759b4601d20d3c1fb064e240a063c0c702db177c1ac82f6818f01d40638ff5015e368c1e285d50a76020c26e84c502da218c288863b0b5614544de416d88da25c41088658828b21c42928874818f0f142ea80031b46031c090c3a1013639aa063c08300aa201c3f7803f1d3609dc0a28e8b0322071c01383f3018d026e0d38ace80eb01d417b4095812a097c23a409589da0c8453a4075877a20442ea40538006014c04a807501362c247ea8bdc813708fc001809b02423f547a48baf09ea0be2090c00316062bf471a871b0d623a946db8a6c813727fc29d8b0308ea0d5423684fb0c0e18ec3408ff480eb08fc0018005069201d428082af1faa0b0203ac003047e026c03a40fd89ea03f204dcdab19e502560298095178a014c04a823f000614ec5e083bd08ea3d8c2368f1d0bb2048428185bd09ce15cc0d68081008a026c1dc832d02da13a422f41ad80a6025457f4121847e000c5e08475077a3c742ec853b08da181c1088f6300922bfc0408fcd0772038431d86990d023f0405f83ed07de204c21e812105da073c0fe8572812b08fc04a80ab068206b40228d6a835b02ac0d682ce86830254055823f1b562d3204ac23f012a0f140228096834f08941118c98812b08fc04a82f7059e11d40d3804f09da03f419dc22500d90c8602780fd03fe01b204ac53b047e012417b83bd08ea069c2368f6304223c7434c809506963c6a17bc003168d02562ea854d0b7d014e11f8053012a000c17b832106762c245ee8b9d17c23f344c98df70c010c8611f853b15fe02047a483c51b063c7427685d90a06139c17c846d1fea15cc340832c85f3000c5488baf009e0be217bc003000a0d2428082af103e00246b582c18742122c65842af967e2a04111804f12f203f204ac003012a0abc5848fb917b90abe6d18003203a2c0a04ac1c900060d2403a8fb90582295c773407584ea26bc4d8834080a7014c001809500ea0abc5e7833b03fd0abe001804f055e08fc23a84ed05ee2eb417cc22301f90bde11f847509da07fa168c04f01fb00c476b839080eb017c11b804f047e0bdc03a8501035a0efc04b802901fa231464f40fd844a304407e8cf8835b2cfc5ad84f503fd01d611f83bd08ea14ec78e82110bb2140c273857304ee06b404b8075001210ba0d6c1ad05a22cd458a8ecb1d490b46027822505a22c4a17bc05f009e000c1d082f700be08dc64c822310d90bde1128cef18160b4601680fd9d96018a04ac0fd178208fc04a40fd847e03f416783bf1f9a025c00480ad00ea2b4a167cb37047e29d40d3c0750fe503f65a380fd0fa62bb207ec23f078a340c567405380a6013c11f8003034e0abc6d58afb160203f458242af97b22e6407e8bc8834f013c11f81a71b560abc5be8b5b01fa2c7a157c23f01060ef423a8f1d09f614441a5863a850b0ffc20a421185ca186418d41a7809e000c1a981a683ff00c4710883e834f2d5458d8b7101fb0ffc72040538006014a04acaff1f9a2a2a029c23f00a636ac5a683bd08ea14ec2368f1d09f6181c31d868107cd01d61de84750a763fd42368d671e39014e11f8acf19e60abc5a34035873e069c6bb89b0804b03f456440038b2200d403a8003013a014c0008025012a1aac0ff405380ea000c3058151006a00ac1e480530e6a12b480f405380ea1ad40128a111f05000e01a82cf006a08441a6807500a6000c35a8f83004a337400089cb02b224dc3878c10804b00d403a8713100213b435a8f83047e013c02983c11e223bb425785190049084601a807507ba0b3c35a82111f060a1401a8075059e1ad47c1805307ae18d4190859f0b123342167c6ab0e3e1712108c07507ba1ad47c18211050b337412384e4842301d4389880109da1ad47c1823f00a6081e1e08d8280cf3d8c1a0403580ea084404e803500020be42c8859d15c100d603a82110c16))) (q (ReplayFast.packedGroup 6 0xde448e4109842e156c27689330a7601d41d08f631e3a0d9c3238fc1078a0eb41aa81eb057614ec2ad84ed00ea0d540f98109065e02fc2b981fd0c310d5601a875f06a90cbe2b7832e868f01d429d8f6304560d1a181c109060602fc6f3857e86930e8415d434780ea085c2ad8f1d06ce1d7c01a853b078a0e141d08f630c8e3f041d684ed0fee24cc1aa834703d607840f98349052e0c0c0848a69080a040c736439b9a0a12d4684439583da28fa11cc53b04710e366828b5307961dfa1c5c1ed0f562d9c69788991a590de61bc8cd4842f085c01a834f0b360db2009c04305d20b6411489910026386a1c4c61907110de61bc8cc6871314ec0294379848e2d121b6c1ed1a090dae69d8b6f1d2a30b21a6c3f106990d9e29d846c86c7368c03a401f9166222445a88a30bfe198c00f42418482335a1a0c9a7147e290c1a08a4686ab08841a34351916622c4336834f9a6a1674669421780ea14ec7b1822b042d0ca603a8259041309bc104421780ea096429d855b042213ec49d83c1078a00d41d084ed0652075c0f5811b12ca085c14c41d783ae0d1a194c32b06510d36081841a869308840f58965052e085c08d434799ae2d7c6918cdb068300dc6ff433d8c2602e41c3433b8f9a0a9a19cc8a50cf222fa091c123002626446b84335866a19cc33c88ca866b229c33688a88663115423f432d916622ac33a88a286533f6414f4243848633ba191c75f054d0c860068892863b1bc41828022849b093466b42f990fa3d1444142bd85f20af2188c31111590c4e3af876106250c5e1b58142861f00dc35d40eb809207ec01080ea81bf217406f885685f30be41928f8c85f322141988894802315642ad83ad00210b0616c81c5004607ea0a2c1450a56149c46342a78d4a09ec2ba41b5865206d419183351109076e0ed81e3004e0eb42ae41ef83de335a011c829004608ea12dc36b06ce15d2011cd65004509361268b7102c62c6a126c16502be30ba0f7d00f03de2dc2110c221127a0ce44a5832512a108861b689491279075e43f8889067a0c944598709112d01d603a82c083a713d40eb4075849a01d4782859d006a331a03ac035191a01d401a8221159901d6126803500ea151406581d304ed09062ce8cc483a70f1429d8081077218b412d8f6303a501d603a803519ca2efc1538ce680eb00d41108acd049a00d42ef824100e90bde3af87610629074e0e9855d07d61fda167c1630da90b0601a8ce2857b21e443d831d10f905c622487da81c303840b842a7809a0a9c6c741d783ae264a110c03519c600d411082778b3a331a110c035191a00d47a482208483323466a8241198d05860b0818c849b00d4646803504432d14110860c847b18642bb4221849a3352104c22f008618cc3be418d8966062622386d4825b02f40968043037206340c483b083ff088c21f41d38a7613a41dc419382ca056c5d1413d9bce030c01340a98aae144415c40a59d5630ba047cd73015100d604780a51e0a00d2052c08f000614ec0528259032604f4581808304ea3b7c01a83c1126615241088e58827b000c04780a5032626a412c853b006a0f04499893b16f206bc2828b730782396427c828103d224ec31785070456135409e8f0f03a639720c9c1930006023c16780a483270294047828103d2000c01a83c109aa39640ff813d04123c3c0c983f70e223ed2104c4ed1d3a054433389d91cb907fe1158135062e17c415e412187fe2e62052c035041200d40018cd703fe2cac625824d011e14ec090876f174a02943598f8283ff00d40018121168e14ec1e085050106000c66b8159128e3e0c35986d9064102961ea80a48243023c09083c10826000c5e08003168e000c4a382768243020c13a856b015e3c9c76f861906ae1522047c1211b46023a0f7c15d1655023e04782f6824300d4090808f1bc20bda0ebcd8903ad074e0a8817714f62cac24d8b1a839f199c0ac8bf0811f074c0e78043044207fc04780350782000c2b284d5026a0abc11e8bdb0582000c4e189bf173215145d28fdb03de112c2a386a709e613bc3598d6f1bfa0c3c66b423d83a600d411081cf008604d415784d5011e0f04001823d05833c3c1fb8f6f19ad0abe0ba8e07080e0af211ec221011e000c11e827799e2315c4fc8c0a84bf00cc7af41cf839e023a110c1ff011e074c01a80870006335c123822104be000c66b8247098614ec1e080b90a0a370c635844d0fc614ec1e084970a0a000c7c186b31e8607bc13b84ed06ad09de4e0839517bd088629d83c10f1614120ffc08f03a600d474587f302fa19040018a410006130411080031f061adc38a8e350fea0aba0f7c0031fb63a720e9c00303fe2b6c01a813d182a074c4e58cd683a700ac02786b70d5a1c547098800827b13542058b23027a04ac31a81170742110a0ccc0bd02ce39fa0b6c1991049023631681ee806b09dc04680350a76000c66b816505f1023604688df05ed0236046816d006a000c66b81650006395428e8aa0811b05b40e98003075e00dc4a382c101190be62a386d90d6505b60e98035065a14ec001816d0a76000c6d182f882db05b45fe802f15410cb629d80031e920be60b68b1a811f000c66440358a8a00d40018cd702ca074c17c8947011e1adc38a800313bd0c860018f97175d0be600182cf978209641a440e181c2) (q (ReplayFast.packedGroup 6 0x14c0098027860a14ec3e683868027004c03a80350a8a007c008804700a6009c02187010f8e240c0d385150b6e0ae2009c04700a6072440a8545006a007c008804703923c6c02984ed0682154c03a80270086048c00980710c3218cc2bb40278e02151400f83a11162009c4568529012a0c1441486f11aca146a013c3a1004e329415d405380ea0ebc03a8259008e151401a801f002214ec1d08053017e1f341488f7880a7011c2a28035003e00440e48f1b00a63294148857680a7151401a801f0022011c3808348808f02ec0238545006a007c008807500a60f042e68e59035e0d3a029c0bb01823a2c06080cb0a8a00d400f801100ea14ec061822900a6083c2d585b70c75030e03a8545006a007c0088047019603040218077069e0454054c53b01520372060c0470a8a00d400f80110742030c19740bf827607da05dc0751b46011c03a80bf078239642a28035003e004406080cf047e0d3c06d84af0175036e1a784230672166c1cd40cf808e081c05fc0350196033c11f80bf069d033e065803506f20d3c120838b071a0dbc43e40cb818201d411783a1008e151401a801f0022030e2118310818301d40238545006a007c008832f028a010c08b86f71d5a0c340384077808614ec2ae89bb10760eb406d80c500a501ae03a8259053d011e03a8545006a007c008853b0aa213e427d8047011a11b43288f631f82006c21c863a808f01d42a28035003e0044035807709da368c06084d5008e0b9c72e815103e6166c1a740478aa202d478d8135008e154c27d82af019e186430440c1869e0de405fc38b0177166c1c640778a8a00d400f80110aa202d403580770de2329478d82c30aed01de29d8545006a007c0088077069102d629d85d5016a11b203bc6f705ae3c6c236406b8a8a00d400f801100ea154c7e18545006a007c00883a100ee108c03540778a8a00d400f80110aa60a7a035cca5004f22c428f88ae803f032c51e401180ea14ec008801f004e192c3e6846d1ed201dc41782a6804f14ec01380bf0ab1009e03580111d1601d405f893b00d6007c00880350a7602ec1a782eb00ea13ec27c853b022a08a465281b3024e15e43298026817f01ac0088e8b00ea02fc1d6806b0086007c03b853b0f9a156c2e7829301b902fe1d6807500d6007c00883670aaa17b432986511f8202fc0608e8b03b9030609e804303c20bf407d8e1a817f01d41d6801106ce194c2f6806b0ca23f0409e801f09f6155427c80430a760ca42b9832701fe03140fa80bf05e501de12c855a80d7007c03a806b074201d400f853b0f9a01dc2ad8259070e0c1c4b14077874201d427d832b057501be0cb8e0e80d714ec18e82590522089c737855a803f00442d0801e804f01ac2e0401f8022009c745801e804f01d4013855b04b214ec00f8035069e01bc11480530a2a0cd42d585fa80df00d403a853b004e15642ad8259069e007c1d6804301820372013c01f002201d401380550346020c021853b1ec611b43288fc1027a02bc50d4027803e004403a853b1ec611b410886511f8201dc008807509f213ec01a853b00de09642aa8027011901be03a80110a763d8c23686511f8213e427d806f003e3c741e080751b2a14ec7b184ed006a08ac0ee836b0183045c19a40bb80ea004401a853b07720e54198407783ce04f41d68f1c80df14ec04083c5011901ae118822913e230846f38d710832030c0854027822a0d3a011c4c91dd1007e1d0801f00ea00d429d80230ab609640f281e30de20d4416087ba804714ec00f807503ce3f640f5846d0ebe088419a8ce0803f0c0c03a84fb09f2004401a853b1ec611b43288fc1004613b403a80351e3a007c1e283c1022e0c841fa8d9506d610b4196402384b215541b681ad0119007e01a8351052e09bc08d401180ea008c11c853b042e007c2ac80770f9a3d8c1d6835700ea008c021810904b209741538687020600440ec89f100d601bc01385dd018202ec15840dd9d5a04ca008c53b04b215643e682a70d0e1a147b183ad00860e0c09a8de70266077c008834d087a0374109413384d607ec06281c500a5040e03b82170a7601d40848259003e15643e682a70d0e1a147b183ad0046010c099822903b227c46b88103088101de03a80230472042403a8259042e09040118077036a193437341b5842e14ec00f8109004601d412c824100ee3d8c0218323036a078c0fe814480ef01d429d81f10c9a1a443478575086a0d8403b81e3036907c603a82590a763d8c0218323036a078c5f941c985ca0d7c1ad823c803f085c03a81090046079c00f804306fa0e0c27081350cca386a099c37507060df403a80431bce38f200fc10900ea096412081f1042e07242a281b50ebe1a443478433003d008e03a810904b2085c29d833f0de2078c18e802304820c2c099868e867f0cbc03a810904b2097401a84ed03e209041d0886d1166222419f8e9d101a07ca197c3a1060722b4293886c82671d7c0da4109842e01d429d855b1e3a3d8c108834702120c0c1d683670c8e3f0427d8133070607746f382f3017e15fa181c075042e156c78e83ad0a763d8c10883670c8e3f04084834702660774181847683bb26441c4413d808608c40ee813d13e107f621b85f91c3507ce74e8b5282130d1c10b855b1e3a0d9c1e2853b006a0e840848685063a) (ReplayFast.packedGroup 6 0x2ff207cc0031675039e0018cb281cb000c4fe40e180062d5205acb470007038400183dd0b0a02d2071c2b508b90386001859119d103662648f36819f093c1ff816300fd03161b48726817308940168468802313540ba8db3081604ac260804903a2039c0dc894100420d7400840b5801633aa052c2711e4901061e181770f6228ec2ed84c3089a020428287e30082175a013c223049e0ad4013409f82d23bea049c25304bd02360228ec08113096c008402388b209e43af802280ff188c27b8ed100fe1c641d1875a80ff3ce4768406b848e2e9a02ac0b700fe036409f81cb013e1a7a013c4f7004d004e02a80a90025015600980550cbe07b202accc91bb2004e02a80cf002501562ce80139992004c02a83c51b46222c0058cd71bc2161c052405580aa33da033c15d10b901560098de100aa019c67784cf026a3c0c66b806b0b8e164c63c406b8b2630ca033c135099e00fc04087531b5205cc3f28093018a0982009ccc90026161c05a40138026019c009806b16ea15ec5bb406b99ae091c02a8e8b00d602245ee80191a61022666b82470af601ae3638d4a80cf34542bd8d12802701542648e8b0bc2004c67b8a150c9633bc05c82f1054d010603588308027015467b898d00820324230817b04c6335c020846100aa019c6a68b790c7a004a033c4c91d16192c07083b300d6150c1db898d00ce098c66b80c908c209342f083c705f60e0c04688310bea1a342fb808881c30a9c19d825b0de5023666b80c908c216bc52a840d0c7e23fa020cc0b08c2015439c80411a262d5462f815b1d41010602a8cf7078e1ce402084c9026a123c02f81ef19ae098c070808d04922fda070c4c90bc204d474580e112fa09ec17082d90416386a070c0e3104606a41db82fa811b239446681130975015607080cb00aa0f1474d81511116002c0468de11996161460e80e51a3d0236065800b01c201541e28de11116163404680031a710236001808c81cb12c40c440e1819601541e2888b12ea335c6f08242814b351461a81d31965015606580550b3a002c05285851a1902962a282a8811b34fc61583731a490156065805519a6002c2c38d4e80ab01546648cd7168e13841e0863513062c8c0e782470c6a0f0474482190ba50156270813500aa02340bd8cd7037205f407080a51a1e317c2e38c1481c32dc459585c71635029666b8247014a0d14605408d80aa002c798824d011a335a05ec775016738dc7e8408d811a2d545bb8b670e5a2c0a046c08d051a343a046c247011a34b472a8c22811b151c3598d73061e02cc3ab808c816704845ec405589c2002c1e68135017a02cc02a8d111a922dcc6a08c770282335c0ad803700f634bc528824701221acc38e86e30a6a14dc6cf83d3061e03e401a40b3935227b45278a2d043a056c1fb8cd7048e0c3a02ac0bd001603940708daf00aa03ec1be81a9106a02ca07dc041010601542908daf09c204d40df81950322392c4f885f90f8608d2072c04109c204d413f81b9038228941be8de71c36039441087ca81cb01041748101023e08d474680e5080a07ac74081da81c307bc5e080e116aa2ddc3968b6681c3151c3598d730eaa317c637875718f502f600580bd14b2161c51640bd897e02f40b3804109c204d40968a251cfd037668980031a15032e06580db9992033e0018cc6803f112c0c1801e819716746eb40c5826a138451281b903820df46f38e1b092604044f840c3883e1d1c3ba40c182c60a1205fc167037102ee594867a801b008400640a7817633c200fc0a70d8a007a05dc00319cd02a62c180a9016b002c67a40a98016000c675409580f635cc37185690ecd02366a283ff18690226426884f064a212a03bc709057901d6676800319ed01ae2638c7e80cf0c64189405389a6113a006c00d06990076170801c808f15140a340358bd20fe2013c03d1eed007e03e8300803b0ba4044401382ca16a2008c5dd0349002e01a800b04ee338a005c36300ea09642a28035003e004400586310a76004c3418381003a15c476f8327052220da00ec00b0026151401a801f00221a0c1b34013801614ec03a825900263d8c72c83ad1e22151401a801f0022009c32582730ae20c9c7ef83a1003a07541888689141d009e005807504b2004c2a28035003e004431a8027045e3f7c19380e0804f004c1d083110a76151401a801f0022002c03a862b05ee096431a868910fe225c45188ab063e336c66b84b11a4500760fb89bb1076258c15b80c511d1004e005853b05ea01d412c8fc3001601ac6528f2f00ea07ac1d08545006a007c00884ed04b218d40eb400b80ea368c2a28035003e004400580130106173403b8075008e019c380853b04720232005c0130782011c03a80270b9a002c00e80531cb20cf2029c5cd0036151401a801f002218bc03a853b09f23d8c22d40278a8a00d400f80110026011c1e08075004e396431781850a760cea013c545006a007c00880130c5e011c0c283668027009c0098e8b00a502361d0831d12c501de2a880b480cf14ec12c827500cd009e0238545006a007c0088075002602340298027012a010c29d87cd00ee173c054801d03f5025629d846d0ca20faa046c075075e014e0098545006a007c00880470e0201d41d083110a7613e427d8551011a2074295851f0faa329440d4013808e)))) (q (q (ReplayFast.packedGroup 6 0x19c0208fd501a62d3202ac0410092034c05d806720263f540448b410a7629d40188055168902268098fd502562e0c5ad8a8107b200c4112893903062cbc5888e088043012426f812b02ea102c0b78b231c0e13fc1da802104fe02240dd406d838e01b2069c0410176019c8098fd5052629d205dc06709be01047ea8ff5169a010403384df07ce404c4088fd5017609dc1d58f63050207a40698167029a0524094875f04c102ee03384df07ce0eac809881100820a040f48fd50176034e1d58a75164a2d141ea8b4b030636643888d730e3a09bc7b840bb9ec602ec0a6875f0d49019e0338013001607ac13c818480cf002c020812b016a01140b987e90732086431e80d303d6076c0a28067034d034e00580450fd204ac0b983990c7a08646d483a9011a08fc4ff828103d23f240cc814d1652052415982dd02520c5406984eb030a03b40ff81ec81db076c27888c880e7059c095881900e6390c80040d781da1254135888f121d034e1d3842b0e99021637a8a74810300c44028d18803b14ec00583bd01020ee422f880f0a76002c1de83b9010a0072020c0410183407400540979d9e1b0c390848c810b277428a82e50285018e06981d880ab3fac41f40418082304404280550082025c2668031009a027408880011caa035c68c822500c620ac3548153018234da06bc09d0222000406b800702a60834685411194723c842668b7d0eea1c44389871d1b9e08e45b540858082304402a8041012e02741038b4d0222298453180011a3a39541128d5110560214333411191e2395467c80d7813a000426f83bb01ae043e1128af110560fdc787866681af07a4519808518c901560f5804180aa06940208097052213346e78c43163202de12f8d9880ab074c020c055008201842788e951e42052a02ac0970082018413c40418082069404b8a391b321c4438e8713098a373c11c8b448083025c0d28041099201540918c97023e02dc0c4858f01ad02de22c818f02d205b4254876907c1010605b8041024502de0a284c9089a3d0c6cd40558eea1c4438e8f89081e0f542f1871b0d621c5c3658031009a01f41448d6f1ae60ffc2478f431d9e35e47c28f61021e35b4222818102fe080408880b702ae14c402a82d303860cda020c2110082048212fc7110e261c7411c410f9d9e35e4751810f1ec106960d2825f012e0a34148c06104873664121871a851b137c1f383bf162506960d28097051a0a5c1488061192e345a14bc25f051a137c1f383bf16950a360d2828d072601840a5428d84be081c0d2828d16910a4e64b8b40851b030c5a1425f83a6029c0d28145018608620d2cf21034906be3338ea0834b069404b8c9700c206bc1ec84d51b323a84389815104bd069604b8c97034906de0bb8d8c834b3c840e9809701b602d436f8219004e0402042c4d1077602144c18f0f036e14442f34097834a025c56941a5834a3fb40d28097041302740008ac8834b069404b8a75040f0efc7f141d9898a3d0a0d2c185012f404c04b40c19af631f204bc0970026028e04e8000812f404c0098097014607ac0e984f1018208640a280cf1326049c388858f0e3a04242638d2a818313c410c8145019e188c08984470181028e04b80b5014607940ee82190b8e121c0d240a383a6050414081e904ae17cc1d5803b045e13c41c887110e3a12342848299053e0c6c7b18208812f07ac0e9828d00760a040f4850109e21e94051844d097a1f8c05a803f0786189404b862d0a5a150411f85071c06185c1fe40a3851a378407c812303b20f540288e350e2235cc051872902fa0aac103429189e23a52146c6df01690a167f68d1a84ff0ccc19d427b819e074a0edc61f0c46076a13ccc9701b503be1ea807d01de1b8a13bcdb11bd109ce018804d00c61aac35a806b0fcd090e35e824284730eac1ea823904df39d47d6426b81da12542e4414b82961b1a130c6a505d9045e0bc811684bf00ac7f940558072015203fc24f00fd00761d989bc80370b6400e400d8036003212ec3590015096e23a800a84a708c42ea424d9fea002a05dc167017509262bd8cce848726643f342418d4219543088482847b195c24f42398d821c7c4c4401980322b3211ac06103d508c61de800a83df00c42f24003800607ba115c0030499026e001809a8453000c248422380062182110c0031a9508760018a4e8433000c66b421780062dda109c00316e908460018a3c841f000c50a420b800629ea103c003165507f60018b7883f7000c52d41f78006294a0f9c003097507c60018aec83db000c65841eb800633ca0f3c0031a9907960018c3283c7000c68a41e18006343a0efc00316e107760018d4283b7000c6a341d980062dca0ebc00315d5074e0018c0a83a3000c61841cf800630d20e5c003185d07260018c36838b000c4ec41b5800635120d9c0031a9d06be0018d10835b000c50c41a980062fc20d3c00318ad06960018c788347000c63b4195800631d20c8c003155d06260018c6e830b000c56741478006284a0a2c00319dd05060018ce2827b000c5e0413b800633d2099c003142d04b60018d32824f000c653412380062d9a090c0031a59047e0018d048237000c69a411780062ba208ac00315dd044e0018cae8217000c64c4109800632d2081c003157904060018c8e81ff000c65640fb8006) (q (ReplayFast.packedGroup 6 0x2b5456680bd15390206809803c80fb001c5a24071806a15ec0384073800e2d32038c00700862d32033c00703de29d2021d01d007b0064039807d00ce3a5c0b48219008601c401e81d307fe0ad40d38183018e1172021c04311be07aa03ec04303d501c602181011b4607aa021c219002e010c05b852f07b601f4040808b0c46074407d844700e1022e3118043016e14bc03383db00fa05cc0958399014e111c038857d0211010e05b83db00ce14bc4ff84870432188c111807d0086112437181d30e86361a021c0670432121c4ff80b707b601f40d48043002e068a040c0cf0226010e223852f008501c6372807080e7005c053406984d2385c74780130321019e06d8587016d010e1d2841e8067368c00c401780ce00cc06d84c90066008400b81a70066086402184c9006601a457181d280e3093c2a540698086132403883db0066118403e837f070a01cc1fb8081025627fc0b9808d11be03a431e8ecd00d207ac27b81008103010c01981d280e70e140ae844900e60e3c018803d03a627fc0b9810301ca2062039c7110e2e1b8c6c9852f08e618840e488df03cd010e019804280e300cc05b4017831e05a400b83e1001e0d94393406780e20464019802100ce01c6140808900660612033c031009a17940e7817311a200bc1108e9901cd00ce51c803280af01347ea88d1005e31146d18c0280830ffc2e38163190601fc62740358042001c5a7403380661324010848f000e01f40e6804114462db45c483d51b3213c43888d6f0e3a3e247d6840f0a163d0459884490dc614cc5b284490c46057420a803501ee03d409f4041839a001c2bd8b4c8067404c0038a748033001c05a4017870a027a007c1691e8e1a52003c007002e00cc0e68017006602cc003800f078231aa007c145001e074c00b81850082005c00c8032808300ac44386b31ade1d9402b83db0d6a04cc04a40198e72069a003c07300820274003800101b9001e00c809d002e00cc0208073000e000468540418082160402b40418032005c019800f017607c40338aa68033015c0518071009a00ac0458e170c521b0c35680810032005c0198057014601c4045802b009a18a470b86c10d6a221c39c80408117028c66780738af6015a00cc0a3003101c60388057002e16045694071802e082202cc887034d015e010801700da005c01980b7013a131402b8ff50001015e0078c1300ae016400b803319f601c439c8c5c80e3056c28e4059802e00cc69c8d0d0e72089479a8c7280af02dc00b80670065005e01090130276005c80980d30201005e045800f0112404c064801700ae2ef410c8165034e01cc0b390010b6217ac2f680d50856128c06f81fa80af072c0ca821d00e5005e044822f0192404c14081f9001e074c0d68145025e3fe411a8219002e015c02c884304b23be44f382ed00ea036403880a681a703c40a040c98116022405cc2c50981022e80980b280c7078c4f4810a806f091c06d4019801e301c007801900c600dc00780510c52304200cc0210031018e2c08c288067018c2bd803280c7022c0318ccf0116028a04ac02b009a003c35586c11f39022e80e808a80c700cc031802b0bc9022e04581a7014e018c3c086c10d6a3e6410c408b814e022c00781d302d6114c4f08b2316521c22045c1450432018c0198165088e00ac04586b307b60252059c00f03a501c608384b30479018e0c28acd0066407404e807100021cb45704033804200cc67d802100320274008403380da00cc0108a23144e362c0b28cde80670a1c03680210a3a34fa00ccc13001f006472a80b3028a0f0426a800f1e1e0fdc7ae8218801f003c05986670a3a050200cc01901660084007804d0066088403088d103c500ce059808704d2018c1ed80b3001e00cc06e80b91b3213c426a87131f7a3fca00cc00f0032032405980210442164c03081e2819302cc00580d301921acc6b98d790259034e007801987b60062064c0b30066238410c40c1854634f205cce55199502ce80e800f013a008400080b30776136405c824919a102e6087800e816702740008e55004202cc1428d56816702740008e550172346415f898e803300cc3b3876d0d821ad438990150a8d003e04e8019000240740078184811f080c6cf40198032003c56440198182003c00c8025001f003c0444071816639c2007c00f0181010e2e38218801f0274000800f20260324043822b043204d4102807104b2010c1178d7f002e39e41bf8fc280e303fc05e8126801f404c10c815f040a04d4069808f002e003c038408fa0260274000821902be081406984d5026a0f6c01980c901da09640218d7f1fbe07d402584ed09f60bcc1c88b2d052a1c440be8267011d03b610c815f040a0402069c22f020103060369013016f008409d406d80422b52031c235016901560e985c7034d010663280bb15650086060806d00aa010405b80cb00c6034c01080bb15a5008604e8ae11f5e147464f82ad00ce0082031c0631fda090c56c40639fda39c43888d730e3a018c0778ecf1f12126466640d395ce342c05dc22504e502de0368089a026004a036c0a300a9019e0ba840b0ff9015602a806709be01048098fd51b9e073453a8b4d016e2d1202ac0550176019c80980411faa01b4044853b1ee6034c0188f610d521b6407e8b3881a729cc1458a788113) (ReplayFast.packedGroup 6 0x170c06d402381460b1c0cb84c91dd2115c1d987271cd2170c745818500b2008c02081b5025a01cc0558da3066215642ae8217047e0a0c1a284a30572086c07581d280e7028c2648041032e04b401181b30e4e3a2c0c280e70ec6085c04c86fa80830104011c02300b307a414082df0171008e05b85c300b2008c267865f1d16065c24780b3013608dc1d0892b122e249449181f30ea21d3c20086dd11ba0b2c1668072816702cc0cb84cf1cd210a47d440b3832e133c73480b31f5102ee08580f90542039a059c197099e12ac3278e691bba049202cc197099e39a42898fa900b216ec1b480bb0955016626781971cd237740664023832e133c73480b300b236ec6ee81a100de3ea43e581bd0176274c08e89d5004605ea05dc42707c502e628981971bba028c13e40b7816610840cb84cf1cd23ea202cc0b300b2065c2678e69041e10847d440598b860d4c2e180ab1e2e3a2c77e8015099e083c78980b7030a01640a240b7832e1164381875f029d016606d80b50062016435b86ad17de0502059c5c31dfa133c0cb84ab0c9e028c7e985128147028c00580b68147028c1d48dce8147028c77e8009002a065c42280b301721334621802300de28a409b81b9037e39346e040b984a602de3b780aa81671324129876f032e129c20e8f910155028e3b780830b9a36ec05540858026045203ec4b30eb900ce74b856303563872016c131145d001e7f68225009e2e6c1508e5705a23904355823f09da0fdc35a854702a21ff401980071caa1ce401640338066096c03e406f814613141f381e9077a0efc0378085007901be17082d520260a0411d85af077a16f405184fd0752145448188e9084a01ba042cfed0109028e17082d503d20a04809823b09be02cc05185bd0b7216bc16f83e7075608c41f484fd0a2a277432c8903086e1a140e081510abe287a059c2df05c20b54171823303d20a0405185bd0b7216bc17082df05aa310c1df82ef07ca203c11d84330cb214544ee853b0cc1028e0f484df2022310c2c38a4b133626cc7808ff514c9027e7058028811b000401e4013811a004a04ccda900a902560db8098808b0154022856301b501566d18101012a025c04f80550289027e0e98097012a069c0aa82b502ee3784782818501b6087c054807509b60b2411b88d8813b0da40a1409784320f147f140958df2023e80e8018811b001400c408b89be0932017c24b005d00de01b80b4800f001c0c94085800e2712040c007152901f60038be080e7001c0c34071800e2f5a036c007179d01a60038b9c80cb001c5ca4057800e2e7a028c007174101360038b96807b001c57f4039800e2f1a019c00717c500be0038bba805b001c5c94029800e2a1a013c007151500860038be6803f001c5e24019800e04f200bcad10112001c2e58ad080232f0c003c0070b2600ca003c065002e0084003801916da001c019802100222e1410b83bb14d62a0c6cc8fcb0e210066008802119fe28e405b40178022008400b800700ca06d468d8b7f1aa63ee46368cb9005e2bca008c01f004e00a400c848f0042005c003809d00ca00445bf402980323f5400b802903c200e401681948073008400b81b5030604842868096805305e400c401f8052005c0a2801902f2007a014c029003f00cc0108017000e007c2bd8b7e803f006400f80330042001c0b786f5150629c42978f731469007e00f8019002e001c0ef820b0172038200fc019006600840038039007a015c0b790131506007c538403d80720a040038089041500e600c80170052045c140808880533f5400c4027809a23440194019805200640288027036e01940108c94805300e4013801900a21fa4014817709b20f6401980d11b2100e6013801900ca37840364027804e014403280330042005c68d9013192e2bca013c01900a200f40198021002e3ee401c802719720afc65440278066008400b8065004e34a201cc051202600e2028c051007a08640d3803307b200840c181550db6019e297813a80a300640198545019600b600b8105028900660168018806b00ec033402d806a001c0168017169100b601e802d00ca001c128803300422a0c26883bb1f4a36643888d6f00a2209c0a8816b0c8a2cc2016c021000e00b45a740518042001c2188f0f166219140aa8b64805b00f4809802d0afa00ca016c007150a00b4019800716de0144033cd9f09e23b5201ec03d00cb15ec0194039802e2b42019c033040e00e2019c0570042001c5a780390dea01f40198007051e29d202bc017000e2d2201cc019006607ac00b81450432008409d8f0501b605e46f081771e0a0f1401c80418b1601d201cc4d50c6a136c522898307ee00e43608040807301940e981a70072038a020ce1700d2075a019c057008200cc0f540578082015c6d18057036e005c67c405780e6005c0038057169100d60038b41006a1cb403e405780ae001c0424057806a017c0038067134a268c5a086710087160c5a8404182024074649403d8042304a00bc0810116010c00b804119d20134038803d1faa0a8c39286c51c2e023c60d8fb913d23002020c57b002f022c0218071007a3f5400b802100ae023466f802100e200f47dc87df0a023f546098fb902c601040b48858811b347c6908cc50186307202bc071007a2bc41ff8056811701c401e8fd50042))) (q (ReplayFast.packedGroup 6 0x14114406d800a04e2035c005107901a6799800080cf00146624065800a334a030c6410001017600080050155016e057800080b30014631405780b60002028c0051a3101360028cce808f00146654045800a28c2021c0051a3501060028b56807b0014629403b800a3182019c00504c500be0028ccc805700146684029800a036a012c005180d008e0028cc68043001411d401f800a08da00ec0b10001006e0568000802f00145ac4015800a2d02008c00100ba1f0a004c01100020c5c04e80b0800b002400f901d000a01e4000801f203a00240308005047e006c010828103d2288444d837f045a0a7a002c00900c2000400f901d002a001c002800f001200ac01280910d661c7401480010012007c80e8005001e00ac01280910d6e1c5400a801b09be008414081e9003a008c5338c831136112c7da88010e920fdc0be870d002d0096000801f0036137c80e8021050207a4004801d02a2199c66e815913e62fd4094889a804700040048005001e00ac04886b30e3a0a8c00f901d19d1005e00084ed003e407400a801b00420a040f48a670fbe311400b889a803f0004011825d003d008e09d814100020014007828f003e000408082590a8a001c1e6828103d200140078009005601ec00e80a7028204ec0d381ad028e04cc151844b0e3e1c8c35a87450dfa1d2c29b8535004605140ad8091004a01d477c8227045a274444d402580120a0432184b3020e205c24e82550c3610442e8402380020014007813b02820a8c38f8713035a001c053828103d2002401583c109aa19c41d08075071e190c1fb82411169007e0f5806100130004004801f04ba005200fc009040e2d3c00f800900460ef45a640238012203c0214021814a000200fc0091fc600241df8545005e0056000828103d209d41b8881f1e4e28a402d837f1fc60efc0124009803e0a040f480b5000e002436f8e2f04ae27fc0a88015004207ec0e281f7031a0872010c0010036095c4e8889b05b60dfc01040158002006c4e8838509c63be4116889a801300740d38001003e02d400487eb03d600540a2821904f6040200ac01f016a000400487eb028a00040b980090fd608640f5815d0c46040427b807f02560fdc1cc80d701d218f403a80150e0a06c440f80ad0cb60dda004c0070002002440f801d03d60f3405381a702023b1c03382a4803f0a0402280b4803b007401c80b50002008c00e8641000e007c0e9814500ea0584053402783160002011c5610001007e000801f09a6062c0b58e18803f00040118039050200740f4818b070a13840de801f04da02840df8167024a09c414d823f04b2084c0ee834503c9008e01c801d0045007e000828103d2062c1c284e104da007c0508fa68047018405a40218002095c4e88022803f0004002827106f632fa00ec01d09ae1374621801e803b00e40198027003a13442c7803a803b007401e80270072008201ec061004d00ee0308b8080731be4000403380021be426f8461003e0074013802f80c20082016c309061610f2010c57b169d007e000800700de008480e801f00361374019802f005900ce2d385b10c7e199200ec00107ce0eac00f801b04ea15d400e80b10a2a067c803402f800213741f383ab00de008480e801f003609d47b18da5004900b61768da50bf2392a014c0c11ab9009e000806f203a007c00d818b09be1d24510889a804b0a7414d81d504c90086000805b033602b200fc00104e20674058401d9be6000200cca11008e2d3200bc22d005900460418001802e00a400f858f003a00f40088029000200640108cd3004e092c34e8024802300a400880191faa0232014c08b00310006014801909ba005c7d2824d07ce0e7c03883bf001e00f4000806d00d6395a014c019002200a47ea8061007900a600c8029007a3f540084029805e1b1a013c4f10041004600c8011004b404c0074011802e004400e803d0032137c12680011caa01a4012804c803b081c00c4011803a0042012cf0100c900767908018802f00e4047857b003d003e00e80170d8e003c012401d803a2b4a007c00f14ea00740308ad28047075414f401da03a061200bca75001f003c00b801d1591005e00b800f008a07c200ec027003a00cc7fa401d95a6005e0078ac9004e003c0118029030a3ee47ea8017003a2ada014cf210309008e4018cc4801f003c56981850b2a275456b401d819e2a72007c00f02f23c8402a400f801e161c56a400f830a025c1e2808f04a609342228ad1095e0b3c54e8da7098a0072003c007203a0102003c0070102008c020800f00a201cc014803d1faa1de40324029800e0204011806d00e6003c028802f02b619bc036400f80e60204011800700da1ce40078065007a0ffc01d80290cd2382a014c023001e00f4040802e800f008c003800f007a1ce402080732026026c12580290e361af43b9809e805313c46cc89930051003e02083bf001d001e003802300ad001e011804101323f5401e8007049601cc0ad866e800f008c02080991faa00f402c800700e10266039802301321c2c034409b9caa01a204cc04100463fb451c803c8103010426680230102310c01e4081804601040e6800080e7008c0088dbb00810166809808080830064011c5c30046144c2668197017203146e740238146065c01185c31bba371c28940238046) (q (ReplayFast.packedGroup 5 0x400380050169001e003800b00b9001e0078141002e04ea002c0130055000e001800500b9000e26a8f210006015405a80290432091c003800909da1cba004c0a900160f042ac83430a7e14f420184090c3a170402981fa800f3c8431a800300160154054808503fa06cc00b811a800b3c84000d01d001e137c00e80070002007c0088027040e054401086a70a8e0fdc35b802d0d5a003400a88131a6e39546144001a03a003c004800109be0074002820700423a1c74e854709da1adc356801500461f4469b8a49195604340258019003631c40be8170800b003c012800f0012137c437901d003a00bc69b8005050500be23380050e79009e00883091b950086010800e803b003c00e8025840e008200ec291001d006603480271d5a007400c81be804300042c384df004a2d3c126802e80230044010402b840e0172002c05d000a08fc6b58dab005600047c38005047e35ac01580011b560914649402f8066001402d8cdd001221a401082d7060a0bfc03b82f88043017c010401f80be007a007c071001d00ae01f800e804b164c00040239ba6000200cc0570429005e1508000802b2e6c000401380060152004c225000300a40048fd500010026004801480030004012400980020094003802f0026011c00b802909be09341a58065000e0ef4004807d0055005e009802909be04ac00c8017008d006601380be802f0134043806b00623a7a009cf21005100060008007005d00060118017002600a400c80650002135c020400180520064032834b002e013c00981e9006e011402880351ce20004388817d004e35bc0368e25007500de00c806500520d2c03081af0099006600b80130052137c00c824d006e01040288e710e361af40498066806f005c01484df049a018400a8667000a19bc02640198b0600aa00bc04f0026006401b8017006b014401a8042806f00a41a5806500523c842c18042803300a40458047002f01cc0144013800e004c72a8017007201642e380668027006401c8029002606344ea80648033395400a401382ae00f2001c1410026003c02e803100c604ac03a805d11be001c00583cd0026003c01880190092013c270821900de382400183a10876103c01b83970e3e1ad404880b480df0174003800b079a004c0078031009e0fdc1c787110e3a3eb402e8013001e002c720806e80eb05d402e80750816136a03ac013001e017401880638016004c00780a900ca37e40d940198026003c027801900ba002c46f80750ec6161c10b401980ba002c0314005800a006203ac005017500de002803680e7001404a4063800a018a038c00501110006079800080df) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22600 : (runProg 6 (evenMask 217) (s22600,get4 s22600 0) p22600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h56 h72 h80 h85 h94 h98 h99 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s22600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4502,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z6390,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z2140 u44 44),Z7212,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4810 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1201,Z6728,Z1201,Z1201⟩,⟨Z2374,Z7389,Z2374,Z2374⟩,Z3293⟩,⟨⟨(R u91 Z550 91),Z5165,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),Z6889,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z7632 u21 21) u85 85),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3589⟩,⟨⟨Z738,Z5960,Z738,Z738⟩,⟨Z1650,Z7026,Z1650,Z1650⟩,(R u56 Z2863 56),Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4586 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z1002 52),(R (R Z6440 u21 21) u85 85),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 Z2253 108),(R Z7245 u94 94),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3174⟩,⟨⟨(R Z321 u8 8),(R (R Z4848 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1254,Z6756,Z1254,Z1254⟩,⟨Z2418,Z7510,Z2418,Z2418⟩,Z3331⟩,⟨⟨(R u108 Z595 108),Z5354,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1503,Z6915,Z1503,Z1503⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7685,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3645⟩,⟨⟨Z768,Z6034,Z768,Z768⟩,⟨(R (R (R Z1867 u98 98) u99 99) u116 116),Z7056,(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z1867 u98 98) u99 99) u116 116)⟩,(R u57 Z2918 57),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1106,(R Z6577 u99 99),Z1106,Z1106⟩,⟨(R u108 Z2274 108),Z7284,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u65 Z443 65),(R (R Z4887 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1354 u94 94),Z6801,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2464,Z7564,Z2464,Z2464⟩,Z3384⟩,⟨⟨Z643,(R Z5470 u36 36),Z643,Z643⟩,⟨Z1520,(R (R Z6959 u21 21) u85 85),Z1520,Z1520⟩,⟨(R u101 Z2738 101),Z7803,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3718⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z6138,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u101 Z1939 101),(R (R Z7099 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2945 121),Z4114⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4776 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1143 u85 85) u94 94),Z6678,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2329,Z7337,Z2329,Z2329⟩,Z3267⟩,⟨⟨Z499,Z5091,Z499,Z499⟩,⟨(R u91 Z1384 91),Z6826,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R (R Z7587 u21 21) u85 85) u94 94),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3467⟩,⟨⟨Z689,(R Z5774 u36 36),Z689,Z689⟩,⟨(R u91 Z1590 91),(R Z6986 u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2804,Z3833⟩,⟨⟨Z918,(R (R Z6241 u21 21) u85 85),Z918,Z918⟩,⟨(R (R Z2058 u103 103) u120 120),Z7160,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,(R u121 Z2982 121),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4526,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),(R (R Z6402 u21 21) u85 85),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z2155 108),(R (R (R Z7216 u21 21) u85 85) u94 94),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z264,(R (R (R Z4828 u8 8) u36 36) u72 72),Z264,Z264⟩,⟨(R u56 Z1216 56),Z6732,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2379,(R (R Z7489 u21 21) u85 85),Z2379,Z2379⟩,Z3302⟩,⟨⟨(R u91 Z558 91),Z5176,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),Z6898,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2594,(R Z7655 u99 99),Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u80 Z751 80),Z5974,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7034,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u56 Z2867 56),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z4614,Z35,Z35⟩,⟨Z1018,(R (R Z6444 u21 21) u85 85),Z1018,Z1018⟩,⟨(R u108 Z2259 108),(R Z7262 u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3181⟩,⟨⟨Z326,(R (R Z4857 u8 8) u72 72),Z326,Z326⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6762,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2432 u103 103),(R Z7533 u99 99),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3351⟩,⟨⟨(R u80 Z603 80),(R Z5377 u36 36),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1507,(R Z6921 u94 94),Z1507,Z1507⟩,⟨(R u52 Z2662 52),(R Z7721 u94 94),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3663⟩,⟨⟨(R u80 Z806 80),Z6072,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 Z1891 101),Z7065,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2931 121),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4752 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1110,(R Z6592 u99 99),Z1110,Z1110⟩,⟨(R u37 Z2285 37),Z7292,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3240⟩,⟨⟨Z459,(R (R Z4892 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1358 u94 94),(R (R Z6806 u21 21) u85 85),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z7570 u21 21) u85 85),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3415⟩,⟨⟨Z666,Z5596,Z666,Z666⟩,⟨Z1525,(R (R Z6965 u21 21) u85 85),Z1525,Z1525⟩,⟨(R u56 Z2766 56),Z7810,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3750⟩,⟨⟨Z883,Z6178,Z883,Z883⟩,⟨(R u37 Z1959 37),Z7110,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2950 57),(R Z4152 u36 36)⟩⟩,⟨⟨⟨Z175,(R (R Z4784 u8 8) u72 72),Z175,Z175⟩,⟨Z1158,Z6710,Z1158,Z1158⟩,⟨Z2345,(R Z7347 u94 94),Z2345,Z2345⟩,(R u56 Z3273 56)⟩,⟨⟨Z508,Z5100,Z508,Z508⟩,⟨(R u91 Z1390 91),Z6857,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2529 121),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3527⟩,⟨⟨(R u80 Z699 80),Z5805,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1597 91),(R Z7004 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 Z2810 56),Z3854⟩,⟨⟨Z923,(R Z6257 u99 99),Z923,Z923⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z7172,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,(R u57 (R u27 Z3015 27) 57),Z4438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z973 91),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2181,(R (R Z7224 u21 21) u85 85),Z2181,Z2181⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z272 u38 38),(R (R Z4836 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1232,Z6740,Z1232,Z1232⟩,⟨Z2388,(R (R Z7495 u21 21) u85 85),Z2388,Z2388⟩,(R Z3314 u120 120)⟩,⟨⟨Z579,Z5190,Z579,Z579⟩,⟨Z1470,Z6903,Z1470,Z1470⟩,⟨(R (R Z2641 u99 99) u116 116),Z7662,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3632⟩,⟨⟨(R u80 Z755 80),(R Z5993 u99 99),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z7039,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,(R u56 (R u52 Z2871 52) 56),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4646,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1029,Z6472,Z1029,Z1029⟩,⟨(R u108 Z2264 108),Z7267,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3195⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6774,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2437,Z7543,Z2437,Z2437⟩,Z3359⟩,⟨⟨(R u108 Z607 108),Z5409,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1511,Z6930,Z1511,Z1511⟩,⟨(R u37 Z2706 37),(R Z7773 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3670⟩,⟨⟨(R u80 Z815 80),Z6092,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1899 101),Z7089,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2935 121),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,Z6609,Z1114,Z1114⟩,⟨(R u101 Z2310 101),Z7319,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3251⟩,⟨⟨Z475,(R Z4981 u36 36),Z475,Z475⟩,⟨(R u27 Z1369 27),(R (R Z6812 u21 21) u85 85),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2472 108),(R (R Z7576 u21 21) u85 85),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3437⟩,⟨⟨Z671,Z5661,Z671,Z671⟩,⟨(R u27 Z1560 27),(R (R Z6970 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2796,Z7834,Z2796,Z2796⟩,Z3760⟩,⟨⟨Z901,(R Z6189 u94 94),Z901,Z901⟩,⟨(R u37 Z1969 37),Z7116,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2973 121),Z4246⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4793 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1182,Z6715,Z1182,Z1182⟩,⟨(R Z2353 u38 38),(R Z7367 u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u27 Z518 27),(R Z5117 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),Z6871,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u52 (R u34 Z2553 34) 52),(R (R Z7607 u21 21) u85 85),(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,Z3563⟩,⟨⟨Z706,Z5874,Z706,Z706⟩,⟨Z1628,Z7010,Z1628,Z1628⟩,(R (R Z2853 u103 103) u120 120),Z3864⟩,⟨⟨Z927,Z6273,Z927,Z927⟩,⟨(R u121 Z2106 121),Z7180,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3041 91) 121),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4566 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z982 91),(R (R Z6420 u21 21) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2209,Z7233,Z2209,Z2209⟩,Z3161⟩,⟨⟨(R Z297 u72 72),(R (R Z4843 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6747,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2395,Z7504,Z2395,Z2395⟩,Z3319⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5199,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z6908 u99 99),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7675,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3639⟩,⟨⟨(R u80 Z760 80),Z6009,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R (R Z1788 u33 33) u36 36),Z7045,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u56 (R u52 Z2876 52) 56),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1039 u116 116),(R Z6522 u94 94),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 Z2270 108),Z7278,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u1 Z417 1),(R (R Z4874 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1330,Z6794,Z1330,Z1330⟩,⟨(R (R Z2458 u16 16) u44 44),Z7555,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3376⟩,⟨⟨Z618,Z5443,Z618,Z618⟩,⟨Z1515,(R Z6950 u99 99),Z1515,Z1515⟩,⟨(R Z2722 u21 21),(R Z7785 u99 99),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3692⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z6114,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R (R u101 Z1904 101) u103 103),Z7094,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,(R u121 Z2941 121),(R Z4082 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4762 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,Z6624,Z1134,Z1134⟩,⟨(R u101 Z2317 101),(R (R Z7326 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3260⟩,⟨⟨Z484,Z5075,Z484,Z484⟩,⟨(R u91 Z1380 91),(R Z6820 u99 99),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u80 Z2476 80),(R (R (R Z7582 u21 21) u85 85) u94 94),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3445⟩,⟨⟨Z679,Z5695,Z679,Z679⟩,⟨(R u91 Z1580 91),Z6977,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2800 u120 120),Z7841,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3813⟩,⟨⟨Z910,Z6204,Z910,Z910⟩,⟨(R u37 Z1973 37),Z7146,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2977 121),Z4324⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4800 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1194,(R Z6722 u99 99),Z1194,Z1194⟩,⟨Z2361,Z7374,Z2361,Z2361⟩,(R u56 Z3282 56)⟩,⟨⟨(R u27 Z532 27),(R Z5151 u36 36),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u27 Z1402 27),Z6877,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2574,(R (R Z7620 u21 21) u85 85),Z2574,Z2574⟩,Z3572⟩,⟨⟨Z715,(R Z5918 u99 99),Z715,Z715⟩,⟨(R u80 Z1640 80),Z7015,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R Z2858 u103 103),Z3875⟩,⟨⟨Z932,Z6369,Z932,Z932⟩,⟨(R u34 Z2122 34),(R (R Z7202 u21 21) u85 85),(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R u108 Z3097 108),Z4478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4514 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),Z6392,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z2144 108),Z7213,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z3116 57)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4811 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1202,Z6729,Z1202,Z1202⟩,⟨Z2376,Z7395,Z2376,Z2376⟩,Z3294⟩,⟨⟨(R u91 Z554 91),Z5171,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),Z6893,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z7640 u94 94),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3596⟩,⟨⟨Z739,Z5961,Z739,Z739⟩,⟨(R u80 Z1651 80),Z7028,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u56 (R u52 Z2864 52) 56),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4590,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z1005 52),(R (R Z6441 u21 21) u85 85),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u108 Z2255 108),(R Z7257 u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3178⟩,⟨⟨(R Z322 u8 8),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6758,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2427,(R Z7516 u94 94),Z2427,Z2427⟩,Z3337⟩,⟨⟨(R u80 Z596 80),(R Z5373 u36 36),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1504,Z6918,Z1504,Z1504⟩,⟨(R u52 Z2656 52),(R (R Z7699 u94 94) u99 99),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3647⟩,⟨⟨Z770,(R (R Z6050 u21 21) u85 85),Z770,Z770⟩,⟨(R u37 Z1885 37),(R Z7057 u94 94),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2925 57),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4726,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R Z6580 u99 99),Z1107,Z1107⟩,⟨(R u108 Z2275 108),Z7285,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3219⟩,⟨⟨(R u65 Z447 65),(R (R Z4888 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1355 u94 94),Z6803,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u80 Z2465 80),Z7566,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3385⟩,⟨⟨Z647,Z5587,Z647,Z647⟩,⟨Z1521,(R (R (R Z6960 u21 21) u85 85) u94 94),Z1521,Z1521⟩,⟨(R u101 Z2740 101),Z7805,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3742⟩,⟨⟨(R Z852 u21 21),Z6139,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u101 Z1940 101),(R (R Z7101 u21 21) u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2946,Z4130⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4777 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1145 u85 85) u94 94),Z6680,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2330,Z7338,Z2330,Z2330⟩,Z3268⟩,⟨⟨Z501,(R Z5092 u36 36),Z501,Z501⟩,⟨(R u91 Z1385 91),(R Z6836 u94 94),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u80 Z2481 80),(R (R (R Z7597 u21 21) u85 85) u99 99),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3477⟩,⟨⟨Z690,(R Z5776 u36 36),Z690,Z690⟩,⟨(R u91 Z1591 91),(R Z6989 u94 94),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2805 u120 120),Z3835⟩,⟨⟨Z920,(R (R Z6242 u21 21) u85 85),Z920,Z920⟩,⟨(R (R Z2059 u72 72) u103 103),Z7161,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,(R u57 (R u27 Z3003 27) 57),Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4530,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z967 91),(R (R (R Z6405 u21 21) u85 85) u94 94),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z2156 108),(R (R Z7219 u21 21) u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4829 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u56 Z1219 56),(R (R Z6735 u21 21) u85 85),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2380,(R (R (R Z7490 u21 21) u85 85) u94 94),Z2380,Z2380⟩,Z3303⟩,⟨⟨Z560,Z5177,Z560,Z560⟩,⟨(R u91 Z1429 91),Z6899,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2597 52),(R Z7657 u99 99),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3614⟩,⟨⟨(R u80 Z752 80),(R (R Z5978 u21 21) u85 85),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7035,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 Z2868 56),(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1021,(R (R Z6445 u21 21) u85 85),Z1021,Z1021⟩,⟨(R u108 Z2260 108),(R Z7263 u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3186⟩,⟨⟨Z343,(R (R (R Z4861 u8 8) u36 36) u72 72),Z343,Z343⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6766 u21 21) u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2433 u103 103),(R Z7536 u99 99),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3352⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z5379 u36 36),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1508,Z6924,Z1508,Z1508⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z7724 u94 94),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,Z3665⟩,⟨⟨(R u80 Z807 80),Z6078,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u101 Z1892 101),(R (R Z7082 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2932 121),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4753 u8 8) u72 72),Z88,Z88⟩,⟨Z1111,(R Z6594 u99 99),Z1111,Z1111⟩,⟨(R u37 Z2291 37),Z7312,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3245⟩,⟨⟨Z466,(R (R Z4901 u8 8) u72 72),Z466,Z466⟩,⟨(R u27 Z1363 27),(R (R (R Z6807 u21 21) u85 85) u94 94),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2469,(R (R Z7572 u21 21) u85 85),Z2469,Z2469⟩,Z3417⟩,⟨⟨Z668,Z5606,Z668,Z668⟩,⟨Z1553,(R (R Z6966 u21 21) u85 85),Z1553,Z1553⟩,⟨(R Z2778 u38 38),Z7815,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3754⟩,⟨⟨Z885,(R (R Z6181 u21 21) u85 85),Z885,Z885⟩,⟨(R u37 Z1960 37),Z7112,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2952 57),Z4178⟩⟩,⟨⟨⟨Z177,(R (R Z4787 u8 8) u72 72),Z177,Z177⟩,⟨(R Z1170 u21 21),Z6712,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2348,(R Z7350 u94 94),Z2348,Z2348⟩,Z3274⟩,⟨⟨Z509,(R Z5105 u36 36),Z509,Z509⟩,⟨(R u91 Z1391 91),Z6858,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2532 121),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3531⟩,⟨⟨(R u80 Z701 80),Z5841,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1598 91),(R Z7006 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 Z2811 56),Z3858⟩,⟨⟨Z924,Z6261,Z924,Z924⟩,⟨(R u57 Z2067 57),(R (R Z7175 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3029 91) 121),Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4554 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z977 91),(R (R Z6417 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2193 u44 44),(R (R Z7225 u21 21) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z294 u72 72),(R (R Z4837 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1238,Z6743,Z1238,Z1238⟩,⟨Z2389,(R (R Z7498 u21 21) u85 85),Z2389,Z2389⟩,(R Z3315 u120 120)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5191,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z6904 u21 21) u85 85),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2642 u116 116),Z7664,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3633⟩,⟨⟨(R u80 Z757 80),Z5997,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z7040 u21 21) u85 85),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R u56 (R u52 Z2872 52) 56),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4650,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z6484,Z1032,Z1032⟩,⟨(R u108 Z2266 108),Z7269,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3196⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1307,Z6776,Z1307,Z1307⟩,⟨Z2438,Z7544,Z2438,Z2438⟩,Z3372⟩,⟨⟨(R u80 Z608 80),Z5431,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1512,(R (R Z6946 u21 21) u85 85),Z1512,Z1512⟩,⟨(R u37 Z2708 37),(R Z7774 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3689⟩,⟨⟨(R u80 Z819 80),Z6094,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u101 Z1901 101),Z7090,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2936 121),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4759 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1115,Z6612,Z1115,Z1115⟩,⟨(R u101 Z2311 101),(R (R Z7320 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3257⟩,⟨⟨Z478,Z5065,Z478,Z478⟩,⟨(R u27 Z1377 27),(R (R Z6815 u21 21) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2473 108),(R (R Z7577 u21 21) u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3439⟩,⟨⟨Z676,Z5674,Z676,Z676⟩,⟨(R u27 Z1565 27),(R Z6973 u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2797,Z7835,Z2797,Z2797⟩,Z3764⟩,⟨⟨Z906,(R Z6197 u99 99),Z906,Z906⟩,⟨(R u37 Z1970 37),(R Z7122 u94 94),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2974 121),Z4250⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4794 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1183,Z6717,Z1183,Z1183⟩,⟨(R Z2354 u38 38),(R Z7368 u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u27 Z522 27),Z5127,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1396 27),Z6872,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u52 (R u34 Z2555 34) 52),(R (R Z7609 u21 21) u85 85),(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,Z3564⟩,⟨⟨(R u80 Z708 80),Z5887,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1630 u16 16),Z7011,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R (R Z2855 u103 103) u120 120),Z3866⟩,⟨⟨Z929,Z6284,Z929,Z929⟩,⟨(R u121 Z2109 121),Z7182,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z3075 u44 44),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4570 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R (R Z6425 u21 21) u85 85),Z989,Z989⟩,⟨(R Z2222 u99 99),Z7235,(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3170⟩,⟨⟨Z298,(R (R Z4844 u8 8) u72 72),Z298,Z298⟩,⟨(R (R Z1251 u72 72) u120 120),Z6748,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2401,Z7506,Z2401,Z2401⟩,Z3321⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5282,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1499 u85 85),Z6909,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 Z2649 52),Z7676,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3641⟩,⟨⟨Z761,Z6022,Z761,Z761⟩,⟨(R (R Z1789 u33 33) u36 36),Z7047,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u56 (R u52 Z2877 52) 56),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4682,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1040 u116 116),(R Z6526 u94 94),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z2271 108),Z7280,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u65 Z434 65),(R (R Z4876 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1331,(R Z6795 u94 94),Z1331,Z1331⟩,⟨(R (R Z2460 u16 16) u44 44),Z7556,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3378⟩,⟨⟨Z621,Z5452,Z621,Z621⟩,⟨Z1517,Z6951,Z1517,Z1517⟩,⟨(R u101 Z2729 101),(R Z7786 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3696⟩,⟨⟨(R u80 Z826 80),(R (R Z6117 u21 21) u85 85),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 Z1933 101),(R (R Z7095 u21 21) u85 85),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2942 121),Z4090⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4765 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,Z6628,Z1137,Z1137⟩,⟨(R u101 Z2320 101),(R (R Z7329 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3262⟩,⟨⟨Z488,(R Z5078 u36 36),Z488,Z488⟩,⟨(R u91 Z1381 91),Z6821,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u80 Z2477 80),(R (R (R Z7583 u21 21) u85 85) u94 94),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3449⟩,⟨⟨Z680,(R Z5708 u36 36),Z680,Z680⟩,⟨(R u91 Z1584 91),Z6979,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2801 u120 120),Z7842,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3816⟩,⟨⟨Z911,Z6209,Z911,Z911⟩,⟨(R u37 Z1974 37),Z7147,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2978 121),Z4342⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4801 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1195 u85 85),Z6723,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2365,Z7375,Z2365,Z2365⟩,Z3283⟩,⟨⟨(R u91 Z541 91),(R Z5155 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1403 27),Z6884,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2585,(R (R Z7621 u21 21) u85 85),Z2585,Z2585⟩,Z3575⟩,⟨⟨(R Z722 u94 94),Z5946,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1641,Z7022,Z1641,Z1641⟩,(R u56 (R u52 Z2860 52) 56),Z3876⟩,⟨⟨Z933,Z6370,Z933,Z933⟩,⟨(R u34 Z2126 34),Z7203,(R u34 Z2126 34),(R u34 Z2126 34)⟩,(R Z3100 u116 116),Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4518,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z947 27),Z6394,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u108 Z2147 108),Z7214,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4826 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u56 Z1210 56),Z6730,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2377,Z7396,Z2377,Z2377⟩,Z3297⟩,⟨⟨(R u91 Z555 91),Z5172,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1425 91),Z6895,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2592 u98 98),(R Z7652 u99 99),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3602⟩,⟨⟨(R Z747 u16 16),Z5962,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1652 80),Z7029,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u56 (R u52 Z2865 52) 56),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4594,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z1008 52),(R (R Z6442 u21 21) u85 85),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u108 Z2257 108),(R Z7259 u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3179⟩,⟨⟨(R Z323 u8 8),(R (R Z4852 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6759,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2429 u103 103),(R Z7519 u94 94),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3339⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z5375 u36 36),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1505,(R (R Z6919 u21 21) u85 85),Z1505,Z1505⟩,⟨(R u56 (R u52 Z2658 52) 56),(R (R Z7703 u94 94) u99 99),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3651⟩,⟨⟨Z776,(R (R Z6052 u21 21) u85 85),Z776,Z776⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z7060,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u57 Z2929 57),(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4730,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R Z6581 u99 99),Z1108,Z1108⟩,⟨Z2276,Z7290,Z2276,Z2276⟩,Z3233⟩,⟨⟨(R u65 Z450 65),(R (R Z4889 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1356 u94 94),Z6804,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2466 108),(R (R (R Z7567 u21 21) u85 85) u94 94),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3390⟩,⟨⟨Z648,Z5592,Z648,Z648⟩,⟨Z1522,(R (R (R Z6962 u21 21) u85 85) u99 99),Z1522,Z1522⟩,⟨Z2753,Z7806,Z2753,Z2753⟩,Z3743⟩,⟨⟨(R u65 Z859 65),Z6158,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1941 101),(R (R Z7104 u21 21) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2947 57),Z4132⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4781 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1146 u85 85) u94 94),Z6702,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2341,Z7340,Z2341,Z2341⟩,(R u56 Z3269 56)⟩,⟨⟨Z506,Z5095,Z506,Z506⟩,⟨(R u91 Z1387 91),(R Z6837 u94 94),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2506 57),(R (R (R Z7599 u21 21) u85 85) u99 99),(R u57 Z2506 57),(R u57 Z2506 57)⟩,Z3483⟩,⟨⟨Z691,(R Z5780 u36 36),Z691,Z691⟩,⟨(R u91 Z1592 91),(R Z6990 u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2806,Z3837⟩,⟨⟨Z921,Z6245,Z921,Z921⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z7166,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,(R u57 (R u27 Z3012 27) 57),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4542,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),(R (R (R Z6406 u21 21) u85 85) u94 94),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2168 u98 98),(R (R Z7221 u21 21) u85 85),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4832 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1222 u8 8),Z6736,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2381,(R (R (R Z7492 u21 21) u85 85) u99 99),Z2381,Z2381⟩,(R Z3311 u120 120)⟩,⟨⟨Z565,Z5180,Z565,Z565⟩,⟨(R u91 Z1430 91),Z6900,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2600 52),(R Z7658 u99 99),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3619⟩,⟨⟨(R u80 Z753 80),(R Z5985 u94 94),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z7036,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,(R u56 Z2869 56),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4622,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1026,Z6464,Z1026,Z1026⟩,⟨(R u108 Z2261 108),(R Z7264 u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3187⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6767,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2434 u103 103),Z7540,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3353⟩,⟨⟨Z605,Z5403,Z605,Z605⟩,⟨Z1509,Z6926,Z1509,Z1509⟩,⟨Z2700,(R Z7770 u99 99),Z2700,Z2700⟩,Z3666⟩,⟨⟨(R u80 Z809 80),Z6084,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1893 101),Z7083,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2933 121),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4755 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,Z6606,Z1112,Z1112⟩,⟨(R u101 Z2304 101),Z7317,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3246⟩,⟨⟨Z471,Z4906,Z471,Z471⟩,⟨(R u27 Z1365 27),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u80 Z2470 80),(R (R Z7573 u21 21) u85 85),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3432⟩,⟨⟨Z669,(R Z5608 u36 36),Z669,Z669⟩,⟨(R u27 Z1554 27),(R (R Z6968 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2784,Z7816,Z2784,Z2784⟩,Z3756⟩,⟨⟨Z896,(R (R Z6182 u21 21) u85 85),Z896,Z896⟩,⟨(R u37 Z1961 37),Z7113,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2953 57),Z4186⟩⟩,⟨⟨⟨Z181,(R (R (R Z4789 u8 8) u36 36) u72 72),Z181,Z181⟩,⟨Z1180,Z6713,Z1180,Z1180⟩,⟨(R Z2350 u38 38),(R Z7351 u94 94),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u56 Z3275 56)⟩,⟨⟨Z510,Z5115,Z510,Z510⟩,⟨(R u91 Z1393 91),Z6860,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2541,(R (R (R Z7604 u21 21) u85 85) u99 99),Z2541,Z2541⟩,Z3536⟩,⟨⟨Z702,Z5854,Z702,Z702⟩,⟨Z1606,(R Z7007 u99 99),Z1606,Z1606⟩,(R u56 Z2813 56),Z3860⟩,⟨⟨Z925,Z6264,Z925,Z925⟩,⟨(R u121 Z2096 121),Z7176,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3038 91) 121),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4558 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),(R (R Z6418 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z2197 108),Z7230,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z295 u72 72),(R (R Z4838 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1248 u72 72),Z6745,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2391,(R (R Z7499 u21 21) u85 85),Z2391,Z2391⟩,(R Z3316 u120 120)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5192,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6905,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R Z2644 u99 99) u116 116),Z7665,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3635⟩,⟨⟨(R u80 Z758 80),Z5998,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1786 u33 33) u36 36),Z7041,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u56 Z2874 56),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4662,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1037 u116 116),(R (R Z6497 u94 94) u99 99),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z2268 108),Z7270,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3198⟩,⟨⟨Z406,(R (R (R Z4867 u8 8) u36 36) u72 72),Z406,Z406⟩,⟨Z1324,Z6777,Z1324,Z1324⟩,⟨Z2443,Z7545,Z2443,Z2443⟩,Z3373⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z5432,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1513,Z6947,Z1513,Z1513⟩,⟨(R u37 Z2712 37),(R Z7775 u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3690⟩,⟨⟨(R u80 Z822 80),Z6098,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u101 Z1902 101),Z7092,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2937 121),Z4070⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4760 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1117 u21 21),Z6618,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z2313 101),(R (R (R Z7321 u21 21) u85 85) u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3258⟩,⟨⟨Z480,Z5066,Z480,Z480⟩,⟨(R u91 Z1378 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3441⟩,⟨⟨Z677,Z5675,Z677,Z677⟩,⟨(R u27 Z1566 27),Z6974,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2798,Z7836,Z2798,Z2798⟩,Z3805⟩,⟨⟨Z907,Z6201,Z907,Z907⟩,⟨(R u37 Z1971 37),(R Z7126 u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2975 121),(R Z4274 u36 36)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4796 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1184,(R (R Z6718 u21 21) u85 85),Z1184,Z1184⟩,⟨Z2358,Z7371,Z2358,Z2358⟩,Z3280⟩,⟨⟨(R u27 Z528 27),(R Z5128 u36 36),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1398 27),Z6875,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u52 (R u34 Z2557 34) 52),(R (R Z7610 u21 21) u85 85),(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,Z3569⟩,⟨⟨(R u80 Z710 80),Z5899,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1631 u16 16),Z7013,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R (R Z2856 u103 103) u120 120),Z3868⟩,⟨⟨Z930,Z6289,Z930,Z930⟩,⟨Z2112,Z7185,Z2112,Z2112⟩,(R u108 Z3090 108),Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4578 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 Z999 52),(R (R Z6426 u21 21) u85 85),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u108 Z2251 108),Z7236,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3172⟩,⟨⟨Z300,(R (R Z4846 u8 8) u72 72),Z300,Z300⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6751 u21 21) u85 85),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2403,Z7507,Z2403,Z2403⟩,Z3322⟩,⟨⟨(R u80 Z592 80),(R Z5317 u36 36),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1501,Z6911,Z1501,Z1501⟩,⟨(R u52 Z2651 52),Z7679,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3642⟩,⟨⟨Z764,Z6030,Z764,Z764⟩,⟨(R Z1791 u33 33),Z7050,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u56 (R u52 Z2878 52) 56),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4684,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1041 u116 116),(R Z6570 u99 99),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z2272 108),Z7281,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u65 Z437 65),(R (R Z4882 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1347,Z6798,Z1347,Z1347⟩,⟨(R u108 Z2462 108),Z7558,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3380⟩,⟨⟨Z639,Z5462,Z639,Z639⟩,⟨Z1518,Z6954,Z1518,Z1518⟩,⟨(R u101 Z2732 101),(R Z7788 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3708⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z6126 u94 94),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u101 Z1934 101),(R (R (R Z7096 u21 21) u85 85) u94 94),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2943 121),Z4094⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4766 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z6664,Z1140,Z1140⟩,⟨(R u101 Z2322 101),(R (R Z7330 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3263⟩,⟨⟨Z495,Z5089,Z495,Z495⟩,⟨(R u91 Z1382 91),Z6823,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2478 108),(R (R (R Z7585 u21 21) u85 85) u94 94),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3460⟩,⟨⟨Z681,(R Z5756 u36 36),Z681,Z681⟩,⟨(R u91 Z1585 91),Z6980,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2802 u120 120),Z7846,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3823⟩,⟨⟨Z913,Z6224,Z913,Z913⟩,⟨Z2011,Z7149,Z2011,Z2011⟩,(R u121 Z2979 121),Z4348⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4802 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1196 u85 85),Z6725,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2367,Z7385,Z2367,Z2367⟩,(R u56 Z3284 56)⟩,⟨⟨(R u91 Z544 91),Z5159,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z6887,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z7624 u21 21) u85 85),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3577⟩,⟨⟨Z724,Z5954,Z724,Z724⟩,⟨(R u80 Z1642 80),Z7024,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u56 Z2861 56),Z3879⟩,⟨⟨Z934,Z6372,Z934,Z934⟩,⟨(R u34 Z2134 34),Z7207,(R u34 Z2134 34),(R u34 Z2134 34)⟩,Z3105,Z4482⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4522,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u27 Z951 27),(R (R Z6401 u21 21) u85 85),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z2150,(R (R Z7215 u21 21) u85 85),Z2150,Z2150⟩,(R u121 Z3132 121)⟩,⟨⟨Z247,(R (R Z4827 u8 8) u72 72),Z247,Z247⟩,⟨(R u56 Z1214 56),Z6731,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2378,Z7397,Z2378,Z2378⟩,Z3300⟩,⟨⟨(R u91 Z557 91),Z5175,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),Z6896,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7654 u99 99),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3603⟩,⟨⟨(R Z749 u16 16),Z5965,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1654 u94 94),Z7030,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u56 (R u52 Z2866 52) 56),(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4602,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,(R (R Z6443 u21 21) u85 85),Z1016,Z1016⟩,⟨(R u108 Z2258 108),(R Z7260 u99 99),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3180⟩,⟨⟨(R Z324 u8 8),(R (R Z4856 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6761,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2430 u103 103),(R Z7531 u99 99),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3341⟩,⟨⟨(R u80 Z602 80),(R Z5376 u36 36),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1506,Z6920,Z1506,Z1506⟩,⟨(R u56 (R u52 Z2660 52) 56),(R Z7720 u94 94),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,Z3661⟩,⟨⟨(R u80 Z804 80),(R Z6068 u99 99),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u101 Z1890 101),Z7062,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2930 121),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4751 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R Z6584 u99 99),Z1109,Z1109⟩,⟨(R u37 Z2278 37),Z7291,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3239⟩,⟨⟨Z455,(R (R Z4891 u8 8) u72 72),Z455,Z455⟩,⟨Z1357,Z6805,Z1357,Z1357⟩,⟨(R u108 Z2467 108),(R (R (R Z7569 u21 21) u85 85) u99 99),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3413⟩,⟨⟨Z665,Z5595,Z665,Z665⟩,⟨Z1523,(R (R Z6963 u21 21) u85 85),Z1523,Z1523⟩,⟨Z2758,Z7807,Z2758,Z2758⟩,Z3746⟩,⟨⟨(R Z878 u85 85),Z6160,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1957 u98 98),(R (R Z7105 u21 21) u85 85),(R Z1957 u98 98),(R Z1957 u98 98)⟩,(R u57 Z2949 57),(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4783 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,Z6704,Z1148,Z1148⟩,⟨Z2342,Z7341,Z2342,Z2342⟩,Z3270⟩,⟨⟨Z507,Z5099,Z507,Z507⟩,⟨(R u91 Z1389 91),(R Z6853 u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2516 121),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3495⟩,⟨⟨(R u80 Z698 80),Z5796,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1596 91),(R Z7001 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 Z2807 56),Z3839⟩,⟨⟨Z922,(R Z6249 u94 94),Z922,Z922⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z7171,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4430 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),(R (R (R Z6408 u21 21) u85 85) u94 94),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2170,(R (R Z7222 u21 21) u85 85),Z2170,Z2170⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4833 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1228,(R Z6737 u94 94),Z1228,Z1228⟩,⟨Z2382,(R (R Z7493 u21 21) u85 85),Z2382,Z2382⟩,(R Z3312 u120 120)⟩,⟨⟨Z567,Z5181,Z567,Z567⟩,⟨Z1457,Z6901,Z1457,Z1457⟩,⟨(R u52 Z2604 52),Z7661,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3620⟩,⟨⟨(R u80 Z754 80),(R Z5986 u94 94),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z7037,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,(R u56 (R u52 Z2870 52) 56),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,Z6469,Z1027,Z1027⟩,⟨(R u108 Z2263 108),Z7266,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3192⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6771,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2435,Z7541,Z2435,Z2435⟩,Z3357⟩,⟨⟨(R u108 Z606 108),Z5405,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1510,Z6929,Z1510,Z1510⟩,⟨(R u37 Z2703 37),(R Z7771 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3668⟩,⟨⟨(R u80 Z813 80),Z6090,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u101 Z1898 101),Z7087,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2934 121),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4756 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1113,Z6608,Z1113,Z1113⟩,⟨(R u101 Z2307 101),Z7318,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3247⟩,⟨⟨Z472,(R Z4911 u36 36),Z472,Z472⟩,⟨(R u27 Z1367 27),(R (R Z6810 u21 21) u85 85),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u80 Z2471 80),(R (R Z7575 u21 21) u85 85),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3433⟩,⟨⟨Z670,Z5641,Z670,Z670⟩,⟨(R u27 Z1559 27),(R (R Z6969 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2788,Z7817,Z2788,Z2788⟩,Z3758⟩,⟨⟨Z898,Z6185,Z898,Z898⟩,⟨(R u37 Z1962 37),Z7115,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2956 57),(R Z4214 u36 36)⟩⟩,⟨⟨⟨Z187,(R (R Z4792 u8 8) u72 72),Z187,Z187⟩,⟨Z1181,Z6714,Z1181,Z1181⟩,⟨(R Z2351 u38 38),(R Z7362 u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3276⟩,⟨⟨Z511,Z5116,Z511,Z511⟩,⟨Z1394,Z6862,Z1394,Z1394⟩,⟨(R u52 (R u34 Z2544 34) 52),(R (R Z7606 u21 21) u85 85),(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,Z3550⟩,⟨⟨Z704,Z5860,Z704,Z704⟩,⟨Z1621,(R Z7008 u99 99),Z1621,Z1621⟩,Z2850,Z3861⟩,⟨⟨Z926,Z6269,Z926,Z926⟩,⟨(R u121 Z2102 121),(R Z7177 u94 94),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3040 91) 121),Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4562 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),(R (R Z6419 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z2203 108),Z7232,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3158⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1249 u120 120),Z6746,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2392,(R (R Z7500 u21 21) u85 85),Z2392,Z2392⟩,Z3317⟩,⟨⟨(R Z589 u44 44),(R Z5198 u36 36),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1496 u94 94),(R Z6906 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2645 u99 99) u116 116),Z7673,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3637⟩,⟨⟨(R u80 Z759 80),Z6000,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z7044 u99 99),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u56 Z2875 56),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4666,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1038 u116 116),(R Z6509 u94 94),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z2269 108),Z7271,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3201⟩,⟨⟨(R u1 Z411 1),(R (R Z4869 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1329,(R (R Z6793 u21 21) u85 85),Z1329,Z1329⟩,⟨Z2449,Z7554,Z2449,Z2449⟩,Z3375⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5441,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1514,(R Z6948 u94 94),Z1514,Z1514⟩,⟨(R u37 Z2714 37),(R Z7784 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3691⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z6102,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u101 Z1903 101),Z7093,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2939 121),Z4078⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4761 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1133,Z6620,Z1133,Z1133⟩,⟨(R u101 Z2316 101),(R (R Z7324 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3259⟩,⟨⟨Z481,Z5072,Z481,Z481⟩,⟨(R u91 Z1379 91),(R (R Z6817 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2475,(R (R (R Z7580 u21 21) u85 85) u94 94),Z2475,Z2475⟩,Z3443⟩,⟨⟨Z678,Z5677,Z678,Z678⟩,⟨(R u27 Z1570 27),Z6976,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2799,Z7840,Z2799,Z2799⟩,Z3809⟩,⟨⟨Z909,Z6202,Z909,Z909⟩,⟨(R u37 Z1972 37),(R Z7142 u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2976 121),Z4320⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4797 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1193,Z6719,Z1193,Z1193⟩,⟨Z2359,Z7372,Z2359,Z2359⟩,(R u56 Z3281 56)⟩,⟨⟨(R u27 Z531 27),Z5135,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),Z6876,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u34 Z2560 34),(R (R Z7611 u21 21) u85 85),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3570⟩,⟨⟨(R u80 Z712 80),(R (R Z5902 u21 21) u85 85),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1632 u16 16),Z7014,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R (R Z2857 u103 103) u120 120),Z3873⟩,⟨⟨Z931,(R (R Z6350 u21 21) u85 85),Z931,Z931⟩,⟨Z2117,Z7186,Z2117,Z2117⟩,(R u108 Z3094 108),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4582 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1001,(R (R Z6438 u21 21) u85 85),Z1001,Z1001⟩,⟨(R u108 Z2252 108),(R Z7242 u94 94),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3173⟩,⟨⟨Z317,(R (R Z4847 u8 8) u72 72),Z317,Z317⟩,⟨(R (R Z1253 u72 72) u120 120),Z6752,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2406,Z7509,Z2406,Z2406⟩,Z3327⟩,⟨⟨Z593,Z5318,Z593,Z593⟩,⟨Z1502,Z6914,Z1502,Z1502⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7680,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3644⟩,⟨⟨Z765,Z6032,Z765,Z765⟩,⟨(R u108 Z1862 108),(R (R Z7055 u21 21) u85 85),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u56 Z2879 56),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z6572 u99 99),Z1095,Z1095⟩,⟨(R u108 Z2273 108),Z7282,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u65 Z441 65),(R (R Z4886 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z6800,Z1353,Z1353⟩,⟨Z2463,Z7559,Z2463,Z2463⟩,Z3382⟩,⟨⟨Z640,(R Z5464 u36 36),Z640,Z640⟩,⟨Z1519,Z6956,Z1519,Z1519⟩,⟨(R u101 Z2734 101),(R Z7789 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3716⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z6137,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u101 Z1935 101),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2944 121),Z4110⟩⟩,⟨⟨⟨Z141,(R (R Z4768 u8 8) u72 72),Z141,Z141⟩,⟨(R (R Z1142 u85 85) u94 94),Z6668,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2325,Z7335,Z2325,Z2325⟩,Z3264⟩,⟨⟨Z497,Z5090,Z497,Z497⟩,⟨(R u91 Z1383 91),Z6824,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R (R Z7586 u21 21) u85 85) u94 94),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3463⟩,⟨⟨Z688,(R Z5758 u36 36),Z688,Z688⟩,⟨(R u91 Z1586 91),(R (R Z6983 u94 94) u99 99),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2803 u120 120),Z7848,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3830⟩,⟨⟨Z914,Z6229,Z914,Z914⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7151,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2981 121),Z4358⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1200 u85 85),Z6726,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2369,Z7386,Z2369,Z2369⟩,Z3291⟩,⟨⟨(R u91 Z546 91),Z5163,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),(R (R Z6888 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2589 u116 116),(R (R Z7625 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3579⟩,⟨⟨Z735,Z5956,Z735,Z735⟩,⟨(R u80 Z1649 80),Z7025,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u56 Z2862 56),Z3880⟩,⟨⟨Z935,Z6382,Z935,Z935⟩,⟨(R u34 Z2135 34),Z7209,(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u57 Z3106 57),Z4486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22600 ok22600)
