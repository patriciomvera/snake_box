import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s39843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 57349) (lf 57349)) (node (lf 103914654638235) (lf 900827139132686376) (lf 103914654638235) (lf 103914654638235)) (node (lf 103915996881045) (lf 7822257242551085383708) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794259) (lf 990906279244038224) (lf 1794259) (lf 1794259))) (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (node (lf 10625756967207516209176) (lf 109964249792584) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311931) (lf 9297996775047603634216) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175128777) (lf 8117234002149041668108) (lf 16175128777) (lf 16175128777))) (node (node (lf 114909770817673) (lf 3211631) (lf 114909770817673) (lf 114909770817673)) (node (lf 15503581351) (lf 1144000076923781148) (lf 15503581351) (lf 15503581351)) (node (lf 11806208974138999439392) (lf 1112466082901360648) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 2023669) (lf 5903651739295679725588) (lf 2023669) (lf 2023669))) (node (node (lf 18143619751945) (lf 13087408248) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015240155279) (lf 711652310450946072) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695887) (lf 9933086740) (lf 1695887) (lf 1695887)) (node (lf 16980599005) (lf 130852622024736) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1204363) (lf 3522847) (lf 1204363) (lf 1204363)) (node (lf 121508719730837) (lf 125355869429860) (lf 121508719730837) (lf 121508719730837)) (node (lf 1515687) (lf 963856090218020892) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 5682236760618164142088) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 1269899) (lf 3195211) (lf 1269899) (lf 1269899)) (node (lf 1335331) (lf 138547794247776) (lf 1335331) (lf 1335331)) (node (lf 103916399665325) (lf 837768498280611892) (lf 103916399665325) (lf 103916399665325)) (node (lf 200119438671972) (lf 7674584201973245181964) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 11342766245) (lf 1134999474738790440) (lf 11342766245) (lf 11342766245)) (node (lf 7121298999747529801888) (lf 806222408020246540) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121131093) (lf 8781388850795878055956) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715094446217) (lf 1026904287253135384) (lf 101715094446217) (lf 101715094446217)) (node (lf 1369129474381430824) (lf 783709906099617816) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1080978823225868432) (lf 1071955127940530202) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2089199) (lf 130853695766576) (lf 2089199) (lf 2089199)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 11074084997) (lf 11074084997)) (node (lf 10551816850933027094542) (lf 107214061633582) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 3825639449) (lf 94568604172318) (lf 3825639449) (lf 3825639449)) (node (lf 139652339712158) (lf 6936696422425988169736) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 10773348927598900822020) (lf 1144040762276560998) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9298023808194401632412) (lf 1135012670757371968) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 132507192058031) (lf 8781641047976964751372) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (node (lf 163831125229602) (lf 95667176276014) (lf 163831125229602) (lf 163831125229602)) (node (lf 1646729) (lf 990890333708189708) (lf 1646729) (lf 1646729)) (node (lf 991351) (lf 7674566195271317061658) (lf 991351) (lf 991351))) (node (node (lf 10404369013426501156891) (lf 878300893853155356) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106114751766673) (lf 774711505353768988) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287651155091476) (lf 16577232932) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 3195139))) (node (node (node (lf 11208302727) (lf 3473717) (lf 11208302727) (lf 11208302727)) (node (lf 12819095695) (lf 1035935129162006586) (lf 12819095695) (lf 12819095695)) (node (lf 4228358203) (lf 1144008874627416104) (lf 4228358203) (lf 4228358203)) (node (lf 6778806309) (lf 8781587002582412951560) (lf 6778806309) (lf 6778806309))) (node (node (lf 79724190736521) (lf 3375461) (lf 79724190736521) (lf 79724190736521)) (node (lf 8412526037914533249156) (lf 1080947483117223960) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 8855301942174068244526) (lf 17114341567) (lf 17114341567)) (node (lf 16175194289) (lf 8117288046444081840142) (lf 16175194289) (lf 16175194289))) (node (node (lf 2080563219) (lf 107214867136570) (lf 2080563219) (lf 2080563219)) (node (lf 3288719399) (lf 1135023663994601556) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478226382986) (lf 16577052686) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8523833403) (lf 130852219371546) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537051025421) (lf 85771236081692) (lf 33537051025421) (lf 33537051025421)) (node (lf 1482931) (lf 94568469757980) (lf 1482931) (lf 1482931)) (node (lf 14295834777) (lf 16577429564) (lf 14295834777) (lf 14295834777)) (lf 3195149)))) (node (node (node (node (lf 286727) (lf 3473689) (lf 286727) (lf 286727)) (node (lf 121506572230805) (lf 1026927928699289640) (lf 121506572230805) (lf 121506572230805)) (node (lf 6936804533563976614036) (lf 837755300651417628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846119067) (lf 1071971068510322768) (lf 16846119067) (lf 16846119067))) (node (node (lf 110511187370117) (lf 3506497) (lf 110511187370117) (lf 110511187370117)) (node (lf 106113677910169) (lf 109964249989192) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977629) (lf 9371810772940340330536) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175112361) (lf 6936669403027247153164) (lf 16175112361) (lf 16175112361))) (node (node (lf 7674566190327676371080) (lf 3441009) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 22542605918217) (lf 837756401773658142) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575601) (lf 1112473779482869768) (lf 12953575601) (lf 12953575601)) (node (lf 2007219) (lf 84672327663636) (lf 2007219) (lf 2007219))) (node (node (lf 10330320810210796666888) (lf 139651064135806) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 131404458745999) (lf 9297870665461944008728) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716473473078771784) (lf 990890334245060628) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16980549821) (lf 96768029491236) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 8117414157133615939732) (lf 13087637624) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1466535) (lf 1026906485001322524) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 78074452492296) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 17985404941) (lf 3342667) (lf 17985404941) (lf 17985404941)) (node (lf 811043) (lf 1035953271707844708) (lf 811043) (lf 811043)) (node (lf 106115557138605) (lf 1080962878159061044) (lf 106115557138605) (lf 106115557138605)) (node (lf 200119438671972) (lf 96766418878476) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716705222821) (lf 105564660170816) (lf 101716705222821) (lf 101716705222821)) (node (lf 6912811015) (lf 720652909616037900) (lf 6912811015) (lf 6912811015)) (node (lf 8389566517) (lf 8781442893991406600212) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780617) (lf 107212585238552) (lf 10805780617) (lf 10805780617)) (node (lf 1369155863667154984) (lf 864774699392434200) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 5839151123) (lf 12013797408) (lf 5839151123) (lf 5839151123)) (node (lf 17114718399) (lf 114361826410556) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 738671712145571973) (lf 3309867) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10805829787) (lf 900827139937992756) (lf 10805829787) (lf 10805829787)) (node (lf 8120705081) (lf 8855301933377975222302) (lf 8120705081) (lf 8120705081)) (node (lf 193520556802080) (lf 8781370829800298774536) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 1216014783430770703) (lf 3178845) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 99517413499043) (lf 138551552344184) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592303) (lf 1026937274816561236) (lf 4362592303) (lf 4362592303)) (node (lf 9372026984762366017742) (lf 81373390077966) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516071190661) (lf 107212585435160) (lf 99516071190661) (lf 99516071190661)) (node (lf 163831125229602) (lf 98965710962740) (lf 163831125229602) (lf 163831125229602)) (node (lf 1679555) (lf 806225706689396750) (lf 1679555) (lf 1679555)) (node (lf 2089207) (lf 90170288537626) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 900805696709787676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 132504104607889) (lf 7084306414808068325404) (lf 132504104607889) (lf 132504104607889)) (node (lf 16443482325) (lf 1071955128611618852) (lf 16443482325) (lf 16443482325)) (lf 3318163))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 35736342749213) (lf 900827140743299136) (lf 35736342749213) (lf 35736342749213)) (node (lf 8254873627) (lf 783718700582027304) (lf 8254873627) (lf 8254873627)) (node (lf 16443547813) (lf 5903597691702104670220) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417992841) (lf 3359079) (lf 88520417992841) (lf 88520417992841)) (node (lf 3154452519) (lf 756690508969213980) (lf 3154452519) (lf 3154452519)) (node (lf 12819226783) (lf 1080962874132398132) (lf 12819226783) (lf 12819226783)) (node (lf 1974481) (lf 96766553096206) (lf 1974481) (lf 1974481))) (node (node (lf 10268893319) (lf 109964250185800) (lf 10268893319) (lf 10268893319)) (node (lf 26941189316623) (lf 138548129792120) (lf 26941189316623) (lf 26941189316623)) (node (lf 120960239378572) (lf 1112510063769780238) (lf 120960239378572) (lf 120960239378572)) (node (lf 16980598971) (lf 90170691190816) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477269) (lf 1144021518205829148) (lf 33537319477269) (lf 33537319477269)) (node (lf 1482805) (lf 1135001674567352348) (lf 1482805) (lf 1482805)) (node (lf 14228717720) (lf 13959299123) (lf 14228717720) (lf 14228717720)) (lf 3326221)))) (node (node (node (node (lf 1138821) (lf 3195163) (lf 1138821) (lf 1138821)) (node (lf 88521223348365) (lf 1135014319756378152) (lf 88521223348365) (lf 88521223348365)) (node (lf 9002857884217955877012) (lf 8855301932278463594524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332555816989) (lf 5682227753418909384712) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 6198790635083801870468) (lf 3211591) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106113677893777) (lf 1080980471888609364) (lf 106113677893777) (lf 106113677893777)) (node (lf 11658630518499585720348) (lf 1144006672785539112) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 131956832239784) (lf 8781343810401557757964) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 7674638256168252833928) (lf 3391859) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31338833158153) (lf 1134993977180651550) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559225) (lf 12013600776) (lf 12953559225) (lf 12953559225)) (node (lf 2056371) (lf 6936696429023057936404) (lf 2056371) (lf 2056371))) (node (node (lf 88520954929301) (lf 878294296514854936) (lf 88520954929301) (lf 88520954929301)) (node (lf 1071961176731410574) (lf 864785696656195608) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912724066449) (lf 1112485875318915098) (lf 114912724066449) (lf 114912724066449)) (node (lf 2089087) (lf 130852890460196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3260709) (lf 872488965) (lf 872488965)) (node (lf 1302559) (lf 878304193596047406) (lf 1302559) (lf 1302559)) (node (lf 2023615) (lf 1134992876326813724) (lf 2023615) (lf 2023615)) (node (lf 1135028616763637916) (lf 6493920521460625080328) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 112711552868493) (lf 3260753) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351717) (lf 125357412778084) (lf 1351717) (lf 1351717)) (node (lf 139101174472877) (lf 954865387127341114) (lf 139101174472877) (lf 139101174472877)) (node (lf 69826572574767) (lf 103363488743436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524453) (lf 125355869470820) (lf 12416524453) (lf 12416524453)) (node (lf 1468229559387750406) (lf 806241099718197260) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16980549861) (lf 114359142055956) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 711654512359882780) (lf 1269787) (lf 1269787)) (node (lf 132503030849709) (lf 6198817663272125448220) (lf 132503030849709) (lf 132503030849709)) (node (lf 8043744303020015894674) (lf 936847139521822752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980517057) (lf 120960238452816) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 73735) (lf 3178801) (lf 73735) (lf 73735)) (node (lf 10805829775) (lf 1035935128759353396) (lf 10805829775) (lf 10805829775)) (node (lf 12953526453) (lf 86869472444446) (lf 12953526453) (lf 12953526453)) (node (lf 6778806307) (lf 8117360100739585015816) (lf 6778806307) (lf 6778806307))) (node (node (lf 96217938927759) (lf 3342685) (lf 96217938927759) (lf 96217938927759)) (node (lf 125905692598437) (lf 756688309945958424) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341791) (lf 138550008840288) (lf 4228341791) (lf 4228341791)) (node (lf 1974385) (lf 6493947546356924235790) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 107212988088350) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915460010125) (lf 954865385248292922) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695939) (lf 806234502782550030) (lf 1695939) (lf 1695939)) (node (lf 1693419988264583224) (lf 7674638252865355120666) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1286173) (lf 963877533110681628) (lf 1286173) (lf 1286173)) (node (lf 8855301943827497320592) (lf 756690507358601244) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098999269653364884) (lf 16577331248) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3383707))) (node (node (node (lf 9740205152082650513412) (lf 3391803) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 53330676293663) (lf 1026927930309902400) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844221082) (lf 810740298346299432) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7449927719) (lf 8117206980551277395980) (lf 7449927719) (lf 7449927719))) (node (node (lf 114909770817679) (lf 3539303) (lf 114909770817679) (lf 114909770817679)) (node (lf 6912598055) (lf 837755302262030364) (lf 6912598055) (lf 6912598055)) (node (lf 35738356260913) (lf 102262635233338) (lf 35738356260913) (lf 35738356260913)) (node (lf 1007733) (lf 103363622961166) (lf 1007733) (lf 1007733))) (node (node (lf 10671546503) (lf 9664815200) (lf 10671546503) (lf 10671546503)) (node (lf 4228243471) (lf 6641530511643681980440) (lf 4228243471) (lf 4228243471)) (node (lf 5436465167) (lf 693635714461679636) (lf 5436465167) (lf 5436465167)) (node (lf 9372081034554964132026) (lf 7674638256163890004000) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384602653) (lf 1026907585788018718) (lf 51131384602653) (lf 51131384602653)) (node (lf 64325524299797) (lf 7822203199355556839452) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241869851) (lf 14764703795) (lf 6241869851) (lf 6241869851)) (lf 3260687)))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 121506840682637) (lf 107214867365946) (lf 121506840682637) (lf 121506840682637)) (node (lf 516119) (lf 8412670146501176623132) (lf 516119) (lf 516119)) (node (lf 53332555767837) (lf 6936606350433440595976) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 7379454317793767399558) (lf 3375433) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 864779649745649816) (lf 125353654517856) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557187765) (lf 864786797510000686) (lf 106115557187765) (lf 106115557187765)) (node (lf 131956697792680) (lf 7674566187574735667212) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 5570207763) (lf 3539315) (lf 5570207763) (lf 5570207763)) (node (lf 10920724715757726105608) (lf 900812294115098664) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115288670369) (lf 1112503466297262088) (lf 106115288670369) (lf 106115288670369)) (node (lf 9224480056518695862450) (lf 8781370836397368541204) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893321) (lf 878304192119652376) (lf 10268893321) (lf 10268893321)) (node (lf 35737416622121) (lf 94568201519128) (lf 35737416622121) (lf 35737416622121)) (node (lf 941365585509941392) (lf 936847139119169562) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884563640382) (lf 103365904662576) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 2483134469) (lf 3424553) (lf 2483134469) (lf 2483134469)) (node (lf 18144022421519) (lf 107214061436974) (lf 18144022421519) (lf 18144022421519)) (node (lf 9076653869361316282518) (lf 7822176178857304195102) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139652608213198) (lf 6493947543058389352456) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 7526974222789667537028) (lf 3490133) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 55528894308389) (lf 1144039662764933220) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971869) (lf 1144016571477246010) (lf 139100905971869) (lf 139100905971869)) (node (lf 13503521126143398363182) (lf 120955675049996) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 83418980840616371656237074) (lf 3539325) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11879653513) (lf 139649520631934) (lf 11879653513) (lf 11879653513)) (node (lf 180325276262408) (lf 12013633548) (lf 180325276262408) (lf 180325276262408)) (node (lf 16443547829) (lf 8781587009179482718228) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738740763) (lf 94568470110236) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607919) (lf 7379409283991684235292) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287651155091538) (lf 846775147242684452) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 139654890127552))) (node (node (node (lf 188423) (lf 3326257) (lf 188423) (lf 188423)) (node (lf 105014032031887) (lf 1144021519816441908) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526425) (lf 864785697729937448) (lf 12953526425) (lf 12953526425)) (node (lf 15369789603) (lf 114358336749576) (lf 15369789603) (lf 15369789603))) (node (node (lf 7600770206283894702214) (lf 3490145) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 125906229436549) (lf 837753103238774808) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341855) (lf 138550008840312) (lf 8523341855) (lf 8523341855)) (node (lf 7583965233) (lf 8781343811501069385742) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957885309060) (lf 95667176431662) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103365905588364) (lf 900825488254632000) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925315) (lf 1112492471583473678) (lf 1925315) (lf 1925315)) (node (lf 8523849851) (lf 8117414153830718210074) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521691) (lf 1026927927893983260) (lf 51129505521691) (lf 51129505521691)) (node (lf 434227) (lf 810742501396086812) (lf 434227) (lf 434227)) (node (lf 1761431) (lf 1071955129416925232) (lf 1761431) (lf 1761431)) (lf 3260681))) (node (node (node (lf 92918464454791) (lf 3195197) (lf 92918464454791) (lf 92918464454791)) (node (lf 53330676293657) (lf 1135012668542779456) (lf 53330676293657) (lf 53330676293657)) (node (lf 1126004372998078618) (lf 7084387486198430908456) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108016365720846502) (lf 6493920523659648335884) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 97317584773261) (lf 3260781) (lf 97317584773261) (lf 97317584773261)) (node (lf 15503532199) (lf 85771571429404) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779568176) (lf 109959216627784) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1007699) (lf 130851414065166) (lf 1007699) (lf 1007699))) (node (node (lf 1253401) (lf 126456924602470) (lf 1253401) (lf 1253401)) (node (lf 61027123585039) (lf 6198817661073102192664) (lf 61027123585039) (lf 61027123585039)) (node (lf 1712335) (lf 846775146168942612) (lf 1712335) (lf 1712335)) (node (lf 8389566557) (lf 8117414157129253093408) (lf 8389566557) (lf 8389566557))) (node (node (lf 51131384569869) (lf 878297596123529256) (lf 51131384569869) (lf 51131384569869)) (node (lf 93091568025196665124454420) (lf 9371729701549977747484) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810651) (lf 15972810803) (lf 1810651) (lf 1810651)) (lf 3178773))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 155653) (lf 155653)) (node (lf 121506840682651) (lf 954870334661230632) (lf 121506840682651) (lf 121506840682651)) (node (lf 134702859460773) (lf 837755299040804892) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056411) (lf 1112510068198965328) (lf 2056411) (lf 2056411))) (node (node (lf 92918464454789) (lf 3375425) (lf 92918464454789) (lf 92918464454789)) (node (lf 88521357631633) (lf 1026930679290298440) (lf 88521357631633) (lf 88521357631633)) (node (lf 33539064504349) (lf 9371783751342576058408) (lf 33539064504349) (lf 33539064504349)) (node (lf 16175128745) (lf 8781316788803793485836) (lf 16175128745) (lf 16175128745))) (node (node (lf 114910844559497) (lf 3285391) (lf 114910844559497) (lf 114910844559497)) (node (lf 15503515783) (lf 756691608480841758) (lf 15503515783) (lf 15503515783)) (node (lf 106115691421873) (lf 1112467182413004808) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056437) (lf 6051225691885624573972) (lf 2056437) (lf 2056437))) (node (node (lf 31338296188949) (lf 138548129915004) (lf 31338296188949) (lf 31338296188949)) (node (lf 131404458762415) (lf 8412426949922274918424) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714383) (lf 16577101844) (lf 16040714383) (lf 16040714383)) (node (lf 16980598973) (lf 8117504229121800667168) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1335435) (lf 3178785) (lf 1335435) (lf 1335435)) (node (lf 121508719730829) (lf 125357413204068) (lf 121508719730829) (lf 121508719730829)) (node (lf 1515671) (lf 1080949679992864796) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 5903597689503081414664) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 2617548835) (lf 138551552344160) (lf 2617548835) (lf 2617548835)) (node (lf 103916399599773) (lf 864790096044884020) (lf 103916399599773) (lf 103916399599773)) (node (lf 24428544100) (lf 8117306059743079727116) (lf 24428544100) (lf 24428544100))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 97318121824393) (lf 95669055520814) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 1112467182681440268) (lf 1728707) (lf 1728707)) (node (lf 8121131061) (lf 96766955749396) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268876937) (lf 1026927927625547800) (lf 10268876937) (lf 10268876937)) (node (lf 11216124835161333678120) (lf 810731502253277208) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5839167571) (lf 1112519960179884058) (lf 5839167571) (lf 5839167571)) (node (lf 17114718399) (lf 8117504237917893689392) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 10000375941) (lf 10000375941)) (node (lf 88521357615255) (lf 1135014320159031342) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639541) (lf 810734800788160542) (lf 8120639541) (lf 8120639541)) (node (lf 1144034166482518174) (lf 87970057289736) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 1215997190170861574) (lf 3539287) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 95119098552483) (lf 131954482544752) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808193998979228) (lf 1144019870012129344) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140203907735727) (lf 5682263785514463297550) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657349) (lf 3473791) (lf 86321931657349) (lf 86321931657349)) (node (lf 19998818338) (lf 837768496401563700) (lf 19998818338) (lf 19998818338)) (node (lf 745551) (lf 1112510063635562508) (lf 745551) (lf 745551)) (node (lf 1040503) (lf 8117288053041151606810) (lf 1040503) (lf 1040503))) (node (node (lf 10404369013426366930962) (lf 837755301926486044) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 132504104607917) (lf 6420223628153316507676) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832804051) (lf 936847139790258212) (lf 14832804051) (lf 14832804051)) (lf 3227907))) (node (node (node (lf 10134610055) (lf 3522869) (lf 10134610055) (lf 10134610055)) (node (lf 7010483411371519295630) (lf 1080971125435793466) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094124059) (lf 6641611585233067819048) (lf 4094124059) (lf 4094124059)) (node (lf 7852564517) (lf 8781641045777941495816) (lf 7852564517) (lf 7852564517))) (node (node (lf 88520417992845) (lf 3391845) (lf 88520417992845) (lf 88520417992845)) (node (lf 8412526040113556504708) (lf 83572548370456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325103) (lf 864786794020339758) (lf 12819325103) (lf 12819325103)) (node (lf 16175194321) (lf 8781370833098833657870) (lf 16175194321) (lf 16175194321))) (node (node (lf 5838725143) (lf 105562781081664) (lf 5838725143) (lf 5838725143)) (node (lf 4228259887) (lf 131951059927136) (lf 4228259887) (lf 4228259887)) (node (lf 14832771277) (lf 936847138313863182) (lf 14832771277) (lf 14832771277)) (node (lf 8255135803) (lf 8117504225823265783834) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237069837) (lf 107212853674012) (lf 51129237069837) (lf 51129237069837)) (node (lf 1532083) (lf 1026915283510263836) (lf 1532083) (lf 1532083)) (node (lf 14363033800) (lf 990895284127760444) (lf 14363033800) (lf 14363033800)) (lf 3244301)))) (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (node (lf 103914386186381) (lf 1035935127954047016) (lf 103914386186381) (lf 103914386186381)) (node (lf 9002857885867424759972) (lf 9297996768450533867548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 1112519963803762768) (lf 1810525) (lf 1810525))) (node (node (lf 92919001391241) (lf 3522881) (lf 92919001391241) (lf 92919001391241)) (node (lf 106113677910161) (lf 1135017070347386952) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723839311925) (lf 1080956277062631464) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369576617) (lf 84671790792716) (lf 15369576617) (lf 15369576617))) (node (node (lf 7674638247921714299016) (lf 3457393) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 26940786663433) (lf 864777999537930270) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575585) (lf 806241099449761800) (lf 12953575585) (lf 12953575585)) (node (lf 2056439) (lf 7674539170375017906196) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345598996) (lf 702645114081869848) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 855780697969049742) (lf 774711505085333528) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513262256791076936) (lf 1071955127537877012) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980353213) (lf 103365099356196) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597603) (lf 3326241) (lf 1597603) (lf 1597603)) (node (lf 8117414157133615939724) (lf 138551552737404) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1466519) (lf 1035913684256079900) (lf 1466519) (lf 1466519)) (node (lf 1135028616763703500) (lf 8117206978352254140424) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 147336437276676) (lf 3178833) (lf 147336437276676) (lf 147336437276676)) (node (lf 11208532131) (lf 1080989264223535204) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138589) (lf 1135006073687605300) (lf 106115557138589) (lf 106115557138589)) (node (lf 1957999) (lf 7674638245168773726220) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 97318121808009) (lf 109962706681928) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468229559387799624) (lf 1112477078286237708) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 7852564565) (lf 103364025614356) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416458905) (lf 1134990678310223896) (lf 12416458905) (lf 12416458905)) (node (lf 97318524526761) (lf 1080947480969609240) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 10738393120) (lf 14430150867) (lf 14430150867)) (node (lf 17114833137) (lf 120958896275516) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1105927) (lf 3326251) (lf 1105927) (lf 1105927)) (node (lf 88521357582479) (lf 954870335466537012) (lf 88521357582479) (lf 88521357582479)) (node (lf 3825541145) (lf 900806793335734302) (lf 3825541145) (lf 3825541145)) (node (lf 193520556703776) (lf 90169080578056) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 9961593105864873598982) (lf 3195229) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 125906229436579) (lf 139651063988344) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592287) (lf 1135023665873649748) (lf 4362592287) (lf 4362592287)) (node (lf 8855513644349823500462) (lf 7674512145478718750734) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136316053) (lf 85771571781660) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915728511141) (lf 1135006071808557108) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794253) (lf 1112470481350590478) (lf 1794253) (lf 1794253)) (node (lf 2023655) (lf 7674584209669826576410) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 900827138327379996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7084346957107568115856) (lf 7822176177757792567324) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832803989) (lf 11811577904) (lf 14832803989) (lf 14832803989)) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3473719) (lf 40134926082057) (lf 40134926082057)) (node (lf 53328528793629) (lf 954870336271843392) (lf 53328528793629) (lf 53328528793629)) (node (lf 94905178124558541550665754) (lf 9297942731852075089960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134155788370084) (lf 6493893502061884063756) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 97316511015049) (lf 3408231) (lf 97316511015049) (lf 97316511015049)) (node (lf 6912548903) (lf 94568470151196) (lf 6912548903) (lf 6912548903)) (node (lf 17114325167) (lf 98964100350004) (lf 17114325167) (lf 17114325167)) (node (lf 1974449) (lf 7674638246268285353998) (lf 1974449) (lf 1974449))) (node (node (lf 14429659287) (lf 116557897359444) (lf 14429659287) (lf 14429659287)) (node (lf 61027123601455) (lf 5829873772398985314328) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695823) (lf 1071955127135223822) (lf 1695823) (lf 1695823)) (node (lf 17114816699) (lf 7674584212968361459744) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129505521685) (lf 878307491057238046) (lf 51129505521685) (lf 51129505521685)) (node (lf 33538930286613) (lf 1144008873822109724) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 13960110160) (lf 1794139) (lf 1794139)) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 103914654638229) (lf 1144021519011135528) (lf 103914654638229) (lf 103914654638229)) (node (lf 516153) (lf 7822320292945868685340) (lf 516153) (lf 516153)) (node (lf 68725718605909) (lf 5903588682303826657288) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 7379382255801213173892) (lf 3227975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106113677861009) (lf 116561319755860) (lf 106113677861009) (lf 106113677861009)) (node (lf 11658900736126696767516) (lf 9372080988917983051816) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1080990369708572840) (lf 6493974566855176880140) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 31339370061833) (lf 783718703803252776) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557105825) (lf 9127780360) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859795) (lf 87970862596116) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 107213927677976) (lf 10268893333) (lf 10268893333)) (node (lf 8781505959783715618958) (lf 954857689203769368) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 846775146571595802) (lf 132505178579089) (lf 132505178579089)) (node (lf 1720444884832141422) (lf 8117504231320823922724) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1409359877) (lf 1409359877)) (node (lf 18144022454295) (lf 878307492130979886) (lf 18144022454295) (lf 18144022454295)) (node (lf 1368215) (lf 1144000075715772444) (lf 1368215) (lf 1368215)) (node (lf 9298154428528259072156) (lf 81372987424776) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 112710479093893) (lf 3293521) (lf 112710479093893) (lf 112710479093893)) (node (lf 29139809902627) (lf 1135032459752079460) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472861) (lf 1026922981165400122) (lf 139101174472861) (lf 139101174472861)) (node (lf 69826438291503) (lf 8117414146134136815628) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 11342749833) (lf 131952939237488) (lf 11342749833) (lf 11342749833)) (node (lf 1468229559387799558) (lf 846775145632071692) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 16980549845) (lf 120956211920916) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673631771) (lf 878288799225069596) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783081) (lf 774706007795548188) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 936836691409895456) (lf 1744981) (lf 1744981)) (node (lf 17047716080) (lf 130855843250256) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 1543626759) (lf 1543626759)) (node (lf 12819112095) (lf 1080971125033140276) (lf 12819112095) (lf 12819112095)) (node (lf 12416622761) (lf 783720904437121064) (lf 12416622761) (lf 12416622761)) (node (lf 6913024035) (lf 8781442887394336833544) (lf 6913024035) (lf 6913024035))) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (node (lf 125906229469349) (lf 94568201715736) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 125355869274212) (lf 8523341883) (lf 8523341883)) (node (lf 7584211025) (lf 84671925010446) (lf 7584211025) (lf 7584211025))) (node (node (lf 7822230220957885309074) (lf 107213659177000) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 846773498580074636) (lf 102264245846074) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794255) (lf 792711603165724686) (lf 1794255) (lf 1794255)) (node (lf 1693419988264583224) (lf 8117360110635189665818) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 18143888236565) (lf 85771235885084) (lf 18143888236565) (lf 18143888236565)) (node (lf 8855301943827497287824) (lf 9297915703657241051164) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1761367) (lf 936847140595564592) (lf 1761367) (lf 1761367)) (lf 3178761))) (node (node (node (lf 9740205152083657170950) (lf 3506491) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 35736342732825) (lf 1035935129564659776) (lf 35736342732825) (lf 35736342732825)) (node (lf 1126004373065261234) (lf 810740299956912168) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 13208400242012121219110) (lf 8781289767206029213708) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 114910844559503) (lf 3178861) (lf 114910844559503) (lf 114910844559503)) (node (lf 11342766243) (lf 864776900026302492) (lf 11342766243) (lf 11342766243)) (node (lf 35738356162593) (lf 1080969471202164800) (lf 35738356162593) (lf 35738356162593)) (node (lf 958563) (lf 8781496933888400261134) (lf 958563) (lf 958563))) (node (node (lf 14429708439) (lf 13087408224) (lf 14429708439) (lf 14429708439)) (node (lf 7449600047) (lf 7084252369413516525592) (lf 7449600047) (lf 7449600047)) (node (lf 909391) (lf 738671706172063764) (lf 909391) (lf 909391)) (node (lf 2072701) (lf 8117360113933724549152) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1035935127282958366) (lf 33537050976269) (lf 33537050976269)) (node (lf 93091568025198314593337380) (lf 8855220867485170778140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586587) (lf 14765416540) (lf 6107586587) (lf 6107586587)) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 121508719763613) (lf 107215270019136) (lf 121508719763613) (lf 121508719763613)) (node (lf 93696104730989123072213014) (lf 8855392004271011168284) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057693) (lf 76974940848136) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 7379454317793767399556) (lf 3424585) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 864779649745649808) (lf 126456924258400) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557187757) (lf 95669055127598) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040943843) (lf 8117288045344570212364) (lf 16040943843) (lf 16040943843))) (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (node (lf 10920724719606218145800) (lf 954855489643642920) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953526449) (lf 990890333439754248) (lf 12953526449) (lf 12953526449)) (node (lf 2007157) (lf 90169885884436) (lf 2007157) (lf 2007157))) (node (node (lf 88520954912905) (lf 878307490654584856) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695688745) (lf 1135001674298916888) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855378520966094717072) (lf 936833392875012122) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 14093884496544902529086) (lf 8117414165925346115632) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483200005) (lf 3457321) (lf 2483200005) (lf 2483200005)) (node (lf 34636831121423) (lf 1026916381881040942) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515577) (lf 756691605259616286) (lf 1515577) (lf 1515577)) (node (lf 119861130412190) (lf 84671522357256) (lf 119861130412190) (lf 119861130412190))) (node (node (lf 7527046280383705464964) (lf 3359063) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 55528088969221) (lf 1080990367493259366) (lf 55528088969221) (lf 55528088969221)) (node (lf 139100905906333) (lf 954868685662224448) (lf 139100905906333) (lf 139100905906333)) (node (lf 13503584177088541343790) (lf 130851279847436) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 83418980840616371454885892) (lf 3359103) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416524425) (lf 810743600102408238) (lf 12416524425) (lf 12416524425)) (node (lf 1712329) (lf 9396215820) (lf 1712329) (lf 1712329)) (node (lf 16443416757) (lf 6493974574551758274586) (lf 16443416757) (lf 16443416757))) (node (node (lf 50031738707987) (lf 107213927710748) (lf 50031738707987) (lf 50031738707987)) (node (lf 132503030849681) (lf 711654509474201628) (lf 132503030849681) (lf 132503030849681)) (node (lf 1531274456545771540) (lf 11006271524) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 17047617728))) (node (node (node (lf 319495) (lf 3375413) (lf 319495) (lf 319495)) (node (lf 10671579279) (lf 878307492936286266) (lf 10671579279) (lf 10671579279)) (node (lf 12416524441) (lf 1026915284315570216) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 120955406614536) (lf 15504007331) (lf 15504007331))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 6641602578041397330052) (lf 864774701003046936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575611) (lf 139649520484472) (lf 12953575611) (lf 12953575611)) (node (lf 1657386792661942320) (lf 6493974567954688507918) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1237015) (lf 107214061830190) (lf 1237015) (lf 1237015)) (node (lf 103365704188044) (lf 1135012668878323776) (lf 103365704188044) (lf 103365704188044)) (node (lf 1925339) (lf 9529876494) (lf 1925339) (lf 1925339)) (node (lf 8389615707) (lf 8781496940485470027802) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 1035913685531148316) (lf 15944730714125) (lf 15944730714125)) (node (lf 483379) (lf 837764099160358940) (lf 483379) (lf 483379)) (node (lf 14430150857) (lf 12616958003) (lf 14430150857) (lf 14430150857)) (lf 3293449))) (node (node (node (lf 110510650499207) (lf 3277117) (lf 110510650499207) (lf 110510650499207)) (node (lf 10625612834976808796184) (lf 1135014321366990912) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1548349) (lf 7822257249148155150376) (lf 1548349) (lf 1548349)) (node (lf 16175128805) (lf 6936642381429482881036) (lf 16175128805) (lf 16175128805))) (node (node (lf 114909770817677) (lf 3309933) (lf 114909770817677) (lf 114909770817677)) (node (lf 11745419427) (lf 1080949682140479516) (lf 11745419427) (lf 11745419427)) (node (lf 11806208975238779568160) (lf 126451891093600) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1007667) (lf 8117504219226196017166) (lf 1007667) (lf 1007667))) (node (node (lf 18143619768341) (lf 131951060148336) (lf 18143619768341) (lf 18143619768341)) (node (lf 91277957943850287122137102) (lf 774706007527112728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040730831) (lf 1112492471986126868) (lf 16040730831) (lf 16040730831)) (node (lf 8389566525) (lf 8781496943784004911136) (lf 8389566525) (lf 8389566525))) (node (node (lf 85837127663781805736280084) (lf 878300894658461736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916265447589) (lf 6862999529118679597084) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853203) (lf 15973376110) (lf 14832853203) (lf 14832853203)) (lf 3195157))))) (node (node (node (node (node (lf 286725) (lf 3375385) (lf 286725) (lf 286725)) (node (lf 86322065875085) (lf 107213658783784) (lf 86322065875085) (lf 86322065875085)) (node (lf 134702859460757) (lf 8412553052910864777244) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794203) (lf 1071971067906097203) (lf 1794203) (lf 1794203))) (node (node (lf 110510650499205) (lf 3408193) (lf 110510650499205) (lf 110510650499205)) (node (lf 106113677910173) (lf 1035937878545055816) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 864783495485456424) (lf 68723570860085) (lf 68723570860085)) (node (lf 15503794345) (lf 5903651734897633214476) (lf 15503794345) (lf 15503794345))) (node (node (lf 114910844690577) (lf 3309935) (lf 114910844690577) (lf 114910844690577)) (node (lf 8486285992611741450374) (lf 94568604368926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575613) (lf 806225706286743560) (lf 12953575613) (lf 12953575613)) (node (lf 2007267) (lf 6493947549655459119124) (lf 2007267) (lf 2007267))) (node (node (lf 31337759285257) (lf 138551552508028) (lf 31337759285257) (lf 31337759285257)) (node (lf 131403519221903) (lf 8855148807692109463576) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 936847138716516372) (lf 1712209) (lf 1712209)) (node (lf 139105067049149) (lf 8781587015776552484896) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597579) (lf 3211553) (lf 1597579) (lf 1597579)) (node (lf 6936696433977169445004) (lf 126456924831846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 2023609) (lf 85769960816668) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 6493893499862860808200) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 147336437276676) (lf 3260747) (lf 147336437276676) (lf 147336437276676)) (node (lf 303139) (lf 139651063988320) (lf 303139) (lf 303139)) (node (lf 139100906021037) (lf 963869287847215156) (lf 139100906021037) (lf 139100906021037)) (node (lf 24428642416) (lf 8781388846397831544844) (lf 24428642416) (lf 24428642416))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 11879653543) (lf 98967590404148) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 806225706555179020) (lf 1859779) (lf 1859779)) (node (lf 8389566565) (lf 7674638249566820237332) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393365) (lf 1035935126880305176) (lf 12416393365) (lf 12416393365)) (node (lf 1369155862660497448) (lf 8855247886883911794712) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 6107603027) (lf 1112492472791433248) (lf 6107603027) (lf 6107603027)) (node (lf 2089151) (lf 8781587024572645507120) (lf 2089151) (lf 2089151)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 11074117765) (lf 11074117765)) (node (lf 88521357615247) (lf 878304193998700596) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543145) (lf 837756398552432670) (lf 4362543145) (lf 4362543145)) (node (lf 53332555735073) (lf 7674566185375712411656) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1216014782356905990) (lf 3391835) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 99517145063587) (lf 1135039060579942512) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 109962706485320) (lf 1564735) (lf 1564735)) (node (lf 131407411994799) (lf 6493920524759159963662) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (node (lf 19998916654) (lf 864790094165835828) (lf 19998916654) (lf 19998916654)) (node (lf 22146662478) (lf 1071955127001006092) (lf 22146662478) (lf 22146662478)) (node (lf 974951) (lf 8781370839695903424538) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 878304192388087836) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030833297) (lf 6641584557038233780252) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916693) (lf 990890335318802468) (lf 14295916693) (lf 14295916693)) (lf 3260675))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 1318945) (lf 107214866939962) (lf 1318945) (lf 1318945)) (node (lf 8254890043) (lf 6862972514117985091624) (lf 8254890043) (lf 8254890043)) (node (lf 1603345245797105700) (lf 5460875833932270125068) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 97316511015053) (lf 3457381) (lf 97316511015053) (lf 97316511015053)) (node (lf 8412526040113757855876) (lf 1134990678645768216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325087) (lf 1080959575597514798) (lf 12819325087) (lf 12819325087)) (node (lf 16175194289) (lf 90169483231246) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893331) (lf 107215269789760) (lf 10268893331) (lf 10268893331)) (node (lf 3288719375) (lf 9664659552) (lf 3288719375) (lf 3288719375)) (node (lf 14027432077) (lf 1112503466699915278) (lf 14027432077) (lf 14027432077)) (node (lf 17114833147) (lf 8781587012478017601562) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569883) (lf 1134992877333479452) (lf 51131384569883) (lf 51131384569883)) (node (lf 1466531) (lf 1080958479038808092) (lf 1466531) (lf 1466531)) (node (lf 14363033752) (lf 1112510066856788028) (lf 14363033752) (lf 14363033752)) (lf 3260685)))) (node (node (node (node (lf 1161947396767268868) (lf 3522841) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 121506572230797) (lf 1080971124227833896) (lf 121506572230797) (lf 121506572230797)) (node (lf 9002857885867424759956) (lf 9371783744745506291740) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332555817045) (lf 1071977669606621276) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 110511187435657) (lf 3547567) (lf 110511187435657) (lf 110511187435657)) (node (lf 88521223381137) (lf 1144024269602144328) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311901) (lf 92367030583336) (lf 68723839311901) (lf 68723839311901)) (node (lf 16174882985) (lf 7674539165976971395084) (lf 16174882985) (lf 16174882985))) (node (node (lf 7674638256168252850316) (lf 3482023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339370061861) (lf 1080950781652107294) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115557171377) (lf 846775145363636232) (lf 106115557171377) (lf 106115557171377)) (node (lf 2023651) (lf 8117261028144852451348) (lf 2023651) (lf 2023651))) (node (node (lf 10330428900450345598984) (lf 878287699444989976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1071961176731410598) (lf 756688306724732952) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1513271052884099144) (lf 806234503587856410) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 139104664395965) (lf 114360215797796) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 139651064365182) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564839) (lf 1080949680529866780) (lf 1564839) (lf 1564839)) (node (lf 995415378645057692) (lf 8781289765007005958152) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 95118293082253) (lf 3211601) (lf 95118293082253) (lf 95118293082253)) (node (lf 15235063971) (lf 1080989267981631588) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472885) (lf 864793394579767354) (lf 139101174472885) (lf 139101174472885)) (node (lf 69826572574823) (lf 8117360102938608271372) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879653541) (lf 116559776448596) (lf 11879653541) (lf 11879653541)) (node (lf 1468220762757857286) (lf 806234502648332300) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 7852564533) (lf 8117414150532183326740) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393353) (lf 1135014318682636312) (lf 12416393353) (lf 12416393353)) (node (lf 106114751783085) (lf 83570937561112) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 16577200160) (lf 14295916691) (lf 14295916691)) (node (lf 17114833089) (lf 130854501072956) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1006706695) (lf 3440943) (lf 1006706695) (lf 1006706695)) (node (lf 10805829783) (lf 1026919680415924276) (lf 10805829783) (lf 10805829783)) (node (lf 8120639529) (lf 954849990474891294) (lf 8120639529) (lf 8120639529)) (node (lf 1859683) (lf 96766150443016) (lf 1859683) (lf 1859683))) (node (node (lf 87420906365063) (lf 3277149) (lf 87420906365063) (lf 87420906365063)) (node (lf 99517413531813) (lf 702645114417414168) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 131952938975328) (lf 8523358271) (lf 8523358271)) (node (lf 9372026984762365821102) (lf 8117234003248553295886) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117110136348821) (lf 107212853870620) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318390243469) (lf 864793392700719162) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925325) (lf 806229005224329230) (lf 1925325) (lf 1925325)) (node (lf 2023639) (lf 6936768489915630878746) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 954848892238331932) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8855301943827497320616) (lf 756690505747988508) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443416725) (lf 12013928496) (lf 16443416725) (lf 16443416725)) (lf 3514795))) (node (node (node (lf 9740061028098481635332) (lf 3522871) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35736342749209) (lf 107215269396544) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559963) (lf 6862999535715749363752) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892455) (lf 78074720927756) (lf 1892455) (lf 1892455))) (node (node (lf 114908697059465) (lf 3424615) (lf 114908697059465) (lf 114908697059465)) (node (lf 3154436131) (lf 783712106733486108) (lf 3154436131) (lf 3154436131)) (node (lf 17114325151) (lf 864793389479493690) (lf 17114325151) (lf 17114325151)) (node (lf 16174948529) (lf 8117360104038119899150) (lf 16174948529) (lf 16174948529))) (node (node (lf 10671546515) (lf 116561319952468) (lf 10671546515) (lf 10671546515)) (node (lf 61026184060943) (lf 6198808653873847435288) (lf 61026184060943) (lf 61026184060943)) (node (lf 663631) (lf 693635709898276884) (lf 663631) (lf 663631)) (node (lf 16846250171) (lf 6936768493214165762080) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477261) (lf 900827138461597726) (lf 33537319477261) (lf 33537319477261)) (node (lf 31339638464533) (lf 6641611578635998052380) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241869907) (lf 13959618640) (lf 6241869907) (lf 6241869907)) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 121506840682645) (lf 107214062059566) (lf 121506840682645) (lf 121506840682645)) (node (lf 466967) (lf 900805693824106524) (lf 466967) (lf 466967)) (node (lf 68725718605853) (lf 6051162634893771505672) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 7379454313395251101828) (lf 3293511) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7084274890716363292816) (lf 1135023667417153620) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11658900734477227950108) (lf 810743601981456430) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 126459139653800) (lf 6936696424625011425292) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (node (lf 10920724719606218145828) (lf 837761899331797032) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953559217) (lf 16577003528) (lf 12953559217) (lf 12953559217)) (node (lf 1859763) (lf 7674566191972782178324) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929289) (lf 878297595049787416) (lf 88520954929289) (lf 88520954929289)) (node (lf 1071961176664227982) (lf 94568201322520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178546321) (lf 12013748250) (lf 132505178546321) (lf 132505178546321)) (node (lf 14093884496544902529086) (lf 8781587017975575740452) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 2483101701) (lf 2483101701)) (node (lf 18144022454287) (lf 900827139535339566) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023591) (lf 9372080982320913285148) (lf 2023591) (lf 2023591)) (node (lf 1135028616360984732) (lf 7674512142180183867400) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 112711552966797) (lf 3342673) (lf 112711552966797) (lf 112711552966797)) (node (lf 55528088969251) (lf 1135032463510175844) (lf 55528088969251) (lf 55528088969251)) (node (lf 103915996946589) (lf 102266125090874) (lf 103915996946589) (lf 103915996946589)) (node (lf 13503584177088541540430) (lf 8781496932788888633356) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 83417800140907063963435012) (lf 3441021) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716705222793) (lf 11543904376) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 1112492471449255948) (lf 1646665) (lf 1646665)) (node (lf 16980549813) (lf 130851816718356) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738724379) (lf 756690508633669660) (lf 50031738724379) (lf 50031738724379)) (node (lf 97318524493969) (lf 6862900449926877265948) (lf 97318524493969) (lf 97318524493969)) (node (lf 51132995624981) (lf 1112510064977739808) (lf 51132995624981) (lf 51132995624981)) (node (lf 139654890127552) (lf 130856648556636) (lf 139654890127552) (lf 139654890127552)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 2617368583) (lf 2617368583)) (node (lf 87421577519247) (lf 107214464286772) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416622745) (lf 810742502201393192) (lf 12416622745) (lf 12416622745)) (node (lf 1594330349893869602) (lf 103363220307976) (lf 1594330349893869602) (lf 1594330349893869602))) (node (node (lf 96217938911367) (lf 3375457) (lf 96217938911367) (lf 96217938911367)) (node (lf 125905424130181) (lf 783709907710230552) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228243487) (lf 1135032461966671972) (lf 4228243487) (lf 4228243487)) (node (lf 7584210993) (lf 7674539167076483022862) (lf 7584210993) (lf 7584210993))) (node (node (lf 7822230218758660702340) (lf 11543904395) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103365905588388) (lf 102264246042682) (lf 103365905588388) (lf 103365905588388)) (node (lf 1695883) (lf 792711607729127438) (lf 1695883) (lf 1695883)) (node (lf 206716307161144) (lf 8781442897289941483546) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 18143888236557) (lf 107212853477404) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855301943827363070096) (lf 9371702679952213475356) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1540295949585891350) (lf 1112503468981616688) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3211529))) (node (node (node (lf 9740205152083657170948) (lf 3522875) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 53328528777241) (lf 1080971125838446656) (lf 53328528777241) (lf 53328528777241)) (node (lf 9224227824150620029082) (lf 9297969753449839362088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911075) (lf 5682263784414951669772) (lf 16040911075) (lf 16040911075))) (node (node (lf 88520417976457) (lf 3195245) (lf 88520417976457) (lf 88520417976457)) (node (lf 11745435815) (lf 900805697045331996) (lf 11745435815) (lf 11745435815)) (node (lf 35738222010417) (lf 105561170116672) (lf 35738222010417) (lf 35738222010417)) (node (lf 958547) (lf 114358739402766) (lf 958547) (lf 958547))) (node (node (lf 14429642887) (lf 125353990381668) (lf 14429642887) (lf 14429642887)) (node (lf 7449468943) (lf 702645111196188696) (lf 7449468943) (lf 7449468943)) (node (lf 647183) (lf 806234503185203220) (lf 647183) (lf 647183)) (node (lf 8389615709) (lf 8781442900588476366880) (lf 8389615709) (lf 8389615709))) (node (node (lf 51129237020685) (lf 1134993976845107230) (lf 51129237020685) (lf 51129237020685)) (node (lf 93091568025198314593337364) (lf 783712105122873372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255135771) (lf 14764925020) (lf 8255135771) (lf 8255135771)) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1335431) (lf 1335431)) (node (lf 103914386137229) (lf 109964250415176) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515699) (lf 954848890963263516) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 7674476113383164837896) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1155211) (lf 3457353) (lf 1155211) (lf 1155211)) (node (lf 864779649745617040) (lf 131954482479200) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115557187741) (lf 1080959579624177710) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846282987) (lf 8781370831999322030092) (lf 16846282987) (lf 16846282987))) (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318121824421) (lf 92368641196072) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953526433) (lf 1112510063367127048) (lf 12953526433) (lf 12953526433)) (node (lf 8389599349) (lf 7674584206371291693076) (lf 8389599349) (lf 8389599349))) (node (node (lf 101715631349909) (lf 900827138058944536) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446959) (lf 6641611576436974796824) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080978823360118928) (lf 990890334647713818) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114816751) (lf 114361021104176) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 9463472261) (lf 3506473) (lf 9463472261) (lf 9463472261)) (node (lf 10551681742394114621454) (lf 1035935128356700206) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 4362543157) (lf 837764099294576670) (lf 4362543157) (lf 4362543157)) (node (lf 139652608213150) (lf 7674539163777948139528) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 7527046286980976582794) (lf 3408215) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10773132748219717271556) (lf 126456924405862) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7084401006900703232156) (lf 105564659777600) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140203907735787) (lf 8117504218126684389388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840616371656237060) (lf 3383707) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6789194545579406164104) (lf 900815592649981998) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399305) (lf 16577036300) (lf 14027399305) (lf 14027399305)) (node (lf 1135041811574325428) (lf 6936696432321592819738) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10404224882845128286226) (lf 783712106397941788) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106114751766697) (lf 8855148809891132719132) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308438262509879316) (lf 12013830180) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16913400000))) (node (node (node (lf 9597689991) (lf 3391797) (lf 9597689991) (lf 9597689991)) (node (lf 12819095707) (lf 900827140340645946) (lf 12819095707) (lf 12819095707)) (node (lf 864792845361676440) (lf 1080958479844114472) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8634112179769926238370) (lf 130851011411976) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7600842271574581174410) (lf 3539297) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8412526040113757855906) (lf 954846693550620696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 1144052855360962684) (lf 12953575599) (lf 12953575599)) (node (lf 1974511) (lf 87970459942926) (lf 1974511) (lf 1974511))) (node (node (lf 2080579607) (lf 107214464483380) (lf 2080579607) (lf 2080579607)) (node (lf 846773498580074636) (lf 1080973871396290632) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794187) (lf 12013649934) (lf 1794187) (lf 1794187)) (node (lf 8389615675) (lf 114359544709146) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025429) (lf 1035935127148740636) (lf 33537051025429) (lf 33537051025429)) (node (lf 417827) (lf 864785696924631068) (lf 417827) (lf 417827)) (node (lf 14430150809) (lf 12617932860) (lf 14430150809) (lf 14430150809)) (lf 3326217))) (node (node (node (lf 92919001325703) (lf 3309885) (lf 92919001325703) (lf 92919001325703)) (node (lf 10625756950164884652056) (lf 1144021520621748288) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026805) (lf 837761896110571560) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023753) (lf 81373255860236) (lf 15504023753) (lf 15504023753))) (node (node (lf 114910844559501) (lf 3342701) (lf 114910844559501) (lf 114910844559501)) (node (lf 15503515811) (lf 85771571626012) (lf 15503515811) (lf 15503515811)) (node (lf 11806208975238779502624) (lf 131949449314400) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 811091) (lf 8781587005880947834894) (lf 811091) (lf 811091))) (node (node (lf 13745439023113) (lf 131954482741360) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524477583) (lf 6641539518842936737816) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448463) (lf 9932529684) (lf 14027448463) (lf 14027448463)) (node (lf 8389369917) (lf 114359947362336) (lf 8389369917) (lf 8389369917))) (node (node (lf 88521223397525) (lf 878304193193394216) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916265447573) (lf 8855247889082935050268) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846135515) (lf 15972884590) (lf 16846135515) (lf 16846135515)) (lf 3227925))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 155655) (lf 155655)) (node (lf 103914386186389) (lf 1026913083346157608) (lf 103914386186389) (lf 103914386186389)) (node (lf 134702322458773) (lf 8855274910680699322396) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569883) (lf 1071971072536854608) (lf 14698569883) (lf 14698569883))) (node (node (lf 92919001325701) (lf 3440961) (lf 92919001325701) (lf 92919001325701)) (node (lf 88521357598865) (lf 1080973874818842696) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570860061) (lf 9298023796645367906344) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175112393) (lf 6493947545257412608012) (lf 16175112393) (lf 16175112393))) (node (node (lf 6493974569610265067656) (lf 3342703) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1384489) (lf 810734804009386014) (lf 1384489) (lf 1384489)) (node (lf 106115691323553) (lf 806229004821676040) (lf 106115691323553) (lf 106115691323553)) (node (lf 2007251) (lf 6936669407425293664276) (lf 2007251) (lf 2007251))) (node (node (lf 31338296188937) (lf 139647641542782) (lf 31338296188937) (lf 31338296188937)) (node (lf 131403384938639) (lf 711652312061558808) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 1112503467102568468) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980549853) (lf 8781641058972081029152) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1335443) (lf 3244321) (lf 1335443) (lf 1335443)) (node (lf 8117288054694580748428) (lf 131954482970736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564851) (lf 1134992876326617116) (lf 1564851) (lf 1564851)) (node (lf 121510330736797) (lf 6936615357632695353352) (lf 121510330736797) (lf 121510330736797))) (node (node (lf 17985282052) (lf 3293515) (lf 17985282052) (lf 17985282052)) (node (lf 319523) (lf 1035953267949748324) (lf 319523) (lf 319523)) (node (lf 139100906021021) (lf 98967590010932) (lf 139100906021021) (lf 139100906021021)) (node (lf 24428642404) (lf 6936768482219049484300) (lf 24428642404) (lf 24428642404))) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (node (lf 11342766217) (lf 102266125287482) (lf 11342766217) (lf 11342766217)) (node (lf 6912925769) (lf 806229005090111500) (lf 6912925769) (lf 6912925769)) (node (lf 8389566549) (lf 8117360107336654782484) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715631349897) (lf 1080971123154092056) (lf 101715631349897) (lf 101715631349897)) (node (lf 1369155863667154990) (lf 864774697781821464) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6107619411) (lf 10737836064) (lf 6107619411) (lf 6107619411)) (node (lf 17114816751) (lf 8781641067768174051376) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 11074183301) (lf 3260715) (lf 11074183301) (lf 11074183301)) (node (lf 105014166282395) (lf 878307492533633076) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362543129) (lf 864777996316704798) (lf 4362543129) (lf 4362543129)) (node (lf 193520556802128) (lf 8117288043145546956808) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 1216014783430647814) (lf 3490139) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 125905424130211) (lf 1144046259834699888) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592315) (lf 116559776055380) (lf 4362592315) (lf 4362592315)) (node (lf 140203773452463) (lf 6936642382528994508814) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525703317) (lf 83572548526104) (lf 117108525703317) (lf 117108525703317)) (node (lf 19998916642) (lf 900818891184865332) (lf 19998916642) (lf 19998916642)) (node (lf 1695949) (lf 1112519959240359948) (lf 1695949) (lf 1695949)) (node (lf 974935) (lf 6493992588950267789338) (lf 974935) (lf 974935))) (node (node (lf 6862900449933387776138) (lf 878307490923020316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106114751733905) (lf 6862945485923151052828) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510330785941) (lf 1112510065246175268) (lf 121510330785941) (lf 121510330785941)) (lf 3293443))) (node (node (node (lf 747680011046158471) (lf 3408183) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 18144022470681) (lf 1135014320964337722) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341787) (lf 7084333443002902364200) (lf 4228341787) (lf 4228341787)) (node (lf 15369789605) (lf 5682236762817187397644) (lf 15369789605) (lf 15369789605))) (node (node (lf 114908697059469) (lf 3506533) (lf 114908697059469) (lf 114908697059469)) (node (lf 1368103) (lf 711654512695427100) (lf 1368103) (lf 1368103)) (node (lf 17114325179) (lf 95665565466670) (lf 17114325179) (lf 17114325179)) (node (lf 132507191877809) (lf 8781388847497343172622) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671562903) (lf 109960827592776) (lf 10671562903) (lf 10671562903)) (node (lf 7449485359) (lf 138548129792096) (lf 7449485359) (lf 7449485359)) (node (lf 14832738445) (lf 990890333842407438) (lf 14832738445) (lf 14832738445)) (node (lf 16980599019) (lf 8781641055673546145818) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143888187405) (lf 1135014318951071772) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466515) (lf 94568469954588) (lf 1466515) (lf 1466515)) (node (lf 14362935448) (lf 1071960077420576828) (lf 14362935448) (lf 14362935448)) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 1106053) (lf 1106053)) (node (lf 121508719730843) (lf 107213658980392) (lf 121508719730843) (lf 121508719730843)) (node (lf 9002839869819446395028) (lf 864776896805077020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057755) (lf 5239505895649074839560) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 110512261177481) (lf 3162439) (lf 110512261177481) (lf 110512261177481)) (node (lf 106113677893785) (lf 116561319559252) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810909) (lf 1134999473396580392) (lf 68723570810909) (lf 68723570810909)) (node (lf 131956832239816) (lf 8117261023746805940236) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 7674638256168252850312) (lf 3359091) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 26940786647049) (lf 86871083253790) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171361) (lf 9127223304) (lf 106115557171361) (lf 106115557171361)) (node (lf 2056419) (lf 8781343814799604269076) (lf 2056419) (lf 2056419))) (node (node (lf 10330428900450345582600) (lf 878288798956634136) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1071953480082833550) (lf 783720903363379224) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1513271053890756686) (lf 806241100657721370) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1139548161054572732) (lf 120957285662756) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 8117414157133615890572) (lf 878300895061114926) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564823) (lf 9372026939125384740892) (lf 1564823) (lf 1564823)) (node (lf 1135028616763703452) (lf 5903624711100845686792) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 112710479126669) (lf 3244369) (lf 112710479126669) (lf 112710479126669)) (node (lf 15235080355) (lf 125353654681700) (lf 15235080355) (lf 15235080355)) (node (lf 106115557073053) (lf 900822191598796858) (lf 106115557073053) (lf 106115557073053)) (node (lf 62129856897071) (lf 8781442889593360089100) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716168319113) (lf 11543904352) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468229558850879494) (lf 1112479277309526028) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 7852433461) (lf 8781496937186935144468) (lf 7852433461) (lf 7852433461))) (node (node (lf 6789122479188201341064) (lf 1144021517937393688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318524526737) (lf 1080947481506611224) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 936836688792412192) (lf 14430134419) (lf 14430134419)) (node (lf 17114734785) (lf 8781641074365243818044) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 1543577607) (lf 1543577607)) (node (lf 105014166282383) (lf 1026927929504596020) (lf 105014166282383) (lf 105014166282383)) (node (lf 8120639513) (lf 1080950779504492574) (lf 8120639513) (lf 8120639513)) (node (lf 6913040483) (lf 7674638242969750470664) (lf 6913040483) (lf 6913040483))) (node (node (lf 96216999387271) (lf 3293533) (lf 96216999387271) (lf 96216999387271)) (node (lf 95119098552453) (lf 711652313672171544) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228341807) (lf 11543707744) (lf 4228341807) (lf 4228341807)) (node (lf 9372026984762097385646) (lf 8781316789903305113614) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6641530511650192507012) (lf 86871083409438) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915728511117) (lf 900822189719748666) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679499) (lf 1112473779885522958) (lf 1679499) (lf 1679499)) (node (lf 206716307161204) (lf 96767358402586) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618172539877081226) (lf 954870333855924252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8855234388183685070992) (lf 8855193845887406506012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134705007206549) (lf 11812134960) (lf 134705007206549) (lf 134705007206549)) (lf 3547567))) (node (node (node (lf 9740205143286557491204) (lf 3359035) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 53328528793625) (lf 1026926277485690944) (lf 53328528793625) (lf 53328528793625)) (node (lf 138001394393243) (lf 7084360464600666636328) (lf 138001394393243) (lf 138001394393243)) (node (lf 7449927779) (lf 7674485122781442850828) (lf 7449927779) (lf 7449927779))) (node (node (lf 97317584773263) (lf 3457383) (lf 97317584773263) (lf 97317584773263)) (node (lf 6912532515) (lf 810733704497758236) (lf 6912532515) (lf 6912532515)) (node (lf 1581121) (lf 954865383637680186) (lf 1581121) (lf 1581121)) (node (lf 16174948529) (lf 8781442890692871716878) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429642899) (lf 117660831580246) (lf 14429642899) (lf 14429642899)) (node (lf 3154436111) (lf 774704908015468568) (lf 3154436111) (lf 3154436111)) (node (lf 7449747535) (lf 806229005626982420) (lf 7449747535) (lf 7449747535)) (node (lf 16846119099) (lf 96767761055776) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129505521677) (lf 107212987695134) (lf 51129505521677) (lf 51129505521677)) (node (lf 33538661720085) (lf 7084333436405832597532) (lf 33538661720085) (lf 33538661720085)) (node (lf 8255152219) (lf 16577593424) (lf 8255152219) (lf 8255152219)) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 1597573) (lf 1597573)) (node (lf 103914654638221) (lf 107214464712756) (lf 103914654638221) (lf 103914654638221)) (node (lf 516135) (lf 9298059818845317169180) (lf 516135) (lf 516135)) (node (lf 68725987057749) (lf 6493884492663606050824) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 7379454317793297612932) (lf 3342663) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 725166411895472272) (lf 1080981571400237142) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11658900736126696718364) (lf 837765199745728558) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 131956832010408) (lf 87970325725196) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (node (lf 10920688686960707141640) (lf 864783497096069160) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12953559201) (lf 936847137911209992) (lf 12953559201) (lf 12953559201)) (node (lf 1728691) (lf 8117288049742616723476) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 878300893584719896) (lf 10805780631) (lf 10805780631)) (node (lf 1450033) (lf 1080958478770372632) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118984) (lf 16577151002) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1720444884832141374) (lf 8781641061171104284708) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1409392645) (lf 3375401) (lf 1409392645) (lf 1409392645)) (node (lf 34636831121435) (lf 954870335063883822) (lf 34636831121435) (lf 34636831121435)) (node (lf 2023575) (lf 6641584558137745408030) (lf 2023575) (lf 2023575)) (node (lf 17114521759) (lf 5903651732698609958920) (lf 17114521759) (lf 17114521759))) (node (node (lf 6346382602072256233604) (lf 3391829) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 55528894275619) (lf 1144039659006836836) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905971885) (lf 1135009372222488634) (lf 139100905971885) (lf 139100905971885)) (node (lf 13503584177088541540398) (lf 114358605185036) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416589993) (lf 138550009004156) (lf 12416589993) (lf 12416589993)) (node (lf 5436416009) (lf 9395658764) (lf 5436416009) (lf 5436416009)) (node (lf 16443547861) (lf 8117504222524730900500) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673615379) (lf 878294296783290396) (lf 32437673615379) (lf 32437673615379)) (node (lf 106114751783057) (lf 7084261378811794538524) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327672045589) (lf 1071955128343183392) (lf 64327672045589) (lf 64327672045589)) (node (lf 17047716032) (lf 8781641085360360095824) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 122887) (lf 3309873) (lf 122887) (lf 122887)) (node (lf 10671579287) (lf 1135014320561684532) (lf 10671579287) (lf 10671579287)) (node (lf 12953526441) (lf 837764099965665320) (lf 12953526441) (lf 12953526441)) (node (lf 15504023779) (lf 8781496930589865377800) (lf 15504023779) (lf 15504023779))) (node (node (lf 6420178585566483398790) (lf 3440993) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 125906229502117) (lf 810731505474502680) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 131952939040880) (lf 8523341871) (lf 8523341871)) (node (lf 62129856716849) (lf 8117261024846317568014) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957683957892) (lf 13087637648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 96768634421388) (lf 1135009370343440442) (lf 96768634421388) (lf 96768634421388)) (node (lf 1794243) (lf 1112485874513608718) (lf 1794243) (lf 1794243)) (node (lf 2056315) (lf 103364428267546) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477275) (lf 1026906486276390940) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466419) (lf 783720903631814684) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 990890336124108848) (lf 1761491) (lf 1761491)) (lf 3227913))) (node (node (node (lf 84122371432583) (lf 3178813) (lf 84122371432583) (lf 84122371432583)) (node (lf 53330676293661) (lf 107215269593152) (lf 53330676293661) (lf 53330676293661)) (node (lf 1126003273486450842) (lf 9371756729744811786280) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16040911015) (lf 5903624713299868942348) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316510998665) (lf 3244397) (lf 97316510998665) (lf 97316510998665)) (node (lf 11342766215) (lf 954848892573876252) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 1144019866924875840) (lf 35738221944865) (lf 35738221944865)) (node (lf 1007715) (lf 120955809267726) (lf 1007715) (lf 1007715))) (node (node (lf 7895918115861830975622) (lf 125357412974692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 61026049777679) (lf 8855139800492854706200) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 806241100255068180) (lf 7449731087) (lf 7449731087)) (node (lf 8389615677) (lf 103364830920736) (lf 8389615677) (lf 8389615677))) (node (node (lf 51131384569877) (lf 107213927809064) (lf 51131384569877) (lf 51131384569877)) (node (lf 93091568007182266614972436) (lf 9297942725255005323292) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12765696388745191374874) (lf 16577691740) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3391763)))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 1597575) (lf 1597575)) (node (lf 121506572181645) (lf 116561320181844) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564857) (lf 9371900838335818137628) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 8781280757807751200776) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 1171595) (lf 3162443) (lf 1171595) (lf 1171595)) (node (lf 864779649611399312) (lf 13087211616) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 139101174472891) (lf 95669055324206) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389533797) (lf 90169349013516) (lf 8389533797) (lf 8389533797))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 92919941079177) (lf 1080956279210246184) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953460897) (lf 1071955126732570632) (lf 12953460897) (lf 12953460897)) (node (lf 8121131109) (lf 8117306064141126238228) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780629) (lf 107212585041944) (lf 10805780629) (lf 10805780629)) (node (lf 62126769446953) (lf 8855220865286147522584) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080978823360086160) (lf 1112510064575086618) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2089211) (lf 120958090969136) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000343173) (lf 3522857) (lf 10000343173) (lf 10000343173)) (node (lf 10551816850933027127318) (lf 1080971124630487086) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 3825639465) (lf 94568603975710) (lf 3825639465) (lf 3825639465)) (node (lf 139652608147614) (lf 6051252706886319079432) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 7527046286980775231620) (lf 3424599) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10773348921001831055364) (lf 1135033563021803622) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9298023808194401697948) (lf 1080969475228827712) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 132507192090799) (lf 8781587004781436207116) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959808035) (lf 95667176079406) (lf 3959808035) (lf 3959808035)) (node (lf 14027399305) (lf 936847138179645452) (lf 14027399305) (lf 14027399305)) (node (lf 2023543) (lf 87971265249306) (lf 2023543) (lf 2023543))) (node (node (lf 10404368998033204142098) (lf 878297595318222876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 97318390276241) (lf 711654511084814364) (lf 97318390276241) (lf 97318390276241)) (node (lf 1531287650685304852) (lf 11006828580) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3424565) (lf 10134560903) (lf 10134560903)) (node (lf 10671546511) (lf 1026922978950807610) (lf 10671546511) (lf 10671546511)) (node (lf 1531963) (lf 94569275260968) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 8117504215927661133832) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574514024582) (lf 3309923) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8412490009117514285188) (lf 83572548173848) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 810743596881182766) (lf 12953575583) (lf 12953575583)) (node (lf 16175194321) (lf 7674566188674247294990) (lf 16175194321) (lf 16175194321))) (node (node (lf 5838675991) (lf 102264246198330) (lf 5838675991) (lf 5838675991)) (node (lf 1433647) (lf 116557897007188) (lf 1433647) (lf 1433647)) (node (lf 1925259) (lf 9530433550) (lf 1925259) (lf 1925259)) (node (lf 8523833435) (lf 120956614574106) (lf 8523833435) (lf 8523833435))) (node (node (lf 51129237069845) (lf 1080971123422527516) (lf 51129237069845) (lf 51129237069845)) (node (lf 417811) (lf 954857689472204828) (lf 417811) (lf 417811)) (node (lf 14430052505) (lf 12617441340) (lf 14430052505) (lf 14430052505)) (lf 3178765))) (node (node (node (lf 110511187370119) (lf 3326269) (lf 110511187370119) (lf 110511187370119)) (node (lf 10625756967207516225564) (lf 954873085252239432) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026781) (lf 837761897721184296) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504023721) (lf 7674512144379207122956) (lf 15504023721) (lf 15504023721))) (node (node (lf 97317584773257) (lf 3162479) (lf 97317584773257) (lf 97317584773257)) (node (lf 11745419399) (lf 1134992877669023772) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238511067168) (lf 806221308240166920) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 111830139851395718072385586) (lf 8781641049076476379150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143619768329) (lf 9664815224) (lf 18143619768329) (lf 18143619768329)) (node (lf 131403519221927) (lf 7084261376612771282968) (lf 131403519221927) (lf 131403519221927)) (node (lf 1958095) (lf 12013699092) (lf 1958095) (lf 1958095)) (node (lf 14020088513050675216444) (lf 120957017227296) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88521223397517) (lf 878307491728326696) (lf 88521223397517) (lf 88521223397517)) (node (lf 101716973625493) (lf 7084387479601361141788) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853147) (lf 16577839214) (lf 14832853147) (lf 14832853147)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p39843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ac3d789e10e821c742278751123a249c49e88db10ca202c20d818d05ce01a41c5810b137a165c17482f1136a1a144ed49838a2e1d524bfc09f2139257e29d85988faf246c3eb49599e9a3a1c0fc8f52929f1d5428b809d06b225524a3c38b06021b223aad05d013a027c3aa810d0f5e42f23aac75520ba218c01280a11e76257c23181b31eda432c4a54755804a027c76d894f14f241743d0895906ea3dd2012c9470eaa260c01282650f5a41724b1c09f013a42f40864755813e0274132810d004a431c85e402592c64324012826513ea028404f855d0aaa18e40b9826309ca13144c3895f12fe1d0c3b084490f2e1d5483ed07d1275258e4b190c984ca027c04e90c90219434635290a98fda2a8649688f494f3028404f90a893eb00944d5c55d0aaa18fa012c0251356099485e402584ca027404f810d004926ae4a382650142027c3d58a79154209c44d5905f13e9433e04e809f011a041a866c17304c5251e132894721931ba485e4025804a258a863c7af20bb15740508555013e18fc31c85d920b943062e58224a17b153c04e8555013e42de2cb859d0a7a041a4a3c265013a027c0868971218e42f4864894704de42dc86084df0a42432e2578954a193431c04f809d04ca04344b887730aba153c82685dd0c5625ac30b8f9ea09b15742aa904d09c218e285ec09f013a099408687730aba153c4a586312179431e04f809d04ca04343b98963004a1eda862c33305b542f6050809d217a3a1c0f78f5288d70f6c0d9846aa1870f6c23550c18142027c211841f04c542fe0458106a17b07540ec8eaca177220c85cc93d127542de132809d013e04344a750b5822e06fa859c0a5000606fa858c6df0b2d42be0df90ad9fae1f7a855c5cb0c5942a6274838b0866098a853c89312361fba445c57500ae02a47ed80c482cb222c4468938804b099405080250046004400c8555013e429c31b84ed04c605944b88279128d429e4a7827112e1217e491885e90df24f443749ab954209e44d550a58e821d52851c4e9071522ee0b188baa143078c784509d89ba4272205c73108ae0f8425682d30815427e7898e7d03aa3c22830d06107e9427617a83b30715426e2aa854f213314ec2cb50978352024a831c3d90e46418a84ac1a90531424e2e18718a0c71d042219062a1230084008908f833e053a846c4eb0d95422e04e8358a113052c31648bb8e821c847e7875320fa22ea7f6c31508363fb441b5087847e408620d9021103942160fb8e8ea0b3008c0089065081e12a416f5043a0b2410a83bc2e920f5218e27390768f9f1f3c43143f587b20fd2840c91f116f24cc45b50598256028404e905901420274840508383be3cfa840c1e703a607ac747507f87c212b42288735081941f649e891ca0f71134834c74120d141e6833831a9077243441d5077814241d61f1876b08f141ce443907192462482837c18d20db1f34493441187c21042835c6c3071d243e05083e3121d41a618d875320cf20ec4868924a0cb0f84228840ca0c71d4c1f99061a0ae247a82fc16709da098a82ec4df04c5416682c81f5208b077c74250438142027482190449e0f3c1c0f18f2ca0b71f3c44550458142027482d5043a086411282dd0431e194166050809d1d363c5c0ed8f42900f248c403490f89b611c2477c90d11dd1f463e8890f0dfd415e499885ca0ab1f44432841aa0a7221c41cc923107123a649e88e8a0a3062c20d8fed1009242e486890a9e0307bc780504fa0961b2a826c55d0aaa028404f802500460064008863b02ca0a24131504b8cee10e2824c739081d411e2a081a9012d411678081ef1ce9410e8208e7703b23a02820c1e303aa3c5a3e6c7cd10153f261f18fc8a07f0f8c3a4876b0e3140f61f0840a881f0f84207503b8346025a7e4c76b1f9140e62a08094872324f445d438f871e10b41c8503785560c123ffc9030ffd40d62ff81c888130f842045033979231bc2418c78a0630f8c3b48476a05f0f8c238502d8e661e3a815c4c909fe106c7f68882a05304840e450278422409604e80430171408e28d8509087121362b38043043e02e21bdc37b08362134810c92310d1407e22b845b053940761a680ba909f1d0c26b879906f6250c486884ea0371e84366855b0c7105960b381650c7615740165019813e036a80bc039202b029c809c3a520231f844968852a01f116c7e5500d92562102805c7e52013240c46647c98f922122803c19b029d40164698832a00724b4421500186da031a7ffc0c71fab3f544214ffd8c0a15827fdc05100e13fe61b383429fef0ce404a4ff58baa1bfc45e8ff3926624427f8c92b111d3fbe36a86a29fdb24f44324feb86be1b441e74fe9865602527f3c18104f93f96420892b0fbd3f8e02b80c69fc30ccc04a4fdf8af6166a7eec84106853f6e3ef8fd992561faa0cac19508713f5e495880e9fab24b43f64fd391f6234c3f3482f923620ba2d0c57d01b5167e2cf85470b41106620a841909f53f4630b87270efd236646d88d89f9f168c2ea413f827e050c0164fcd8afe1b3a7e5c74b05f210e27e4c4e708f13f1e2c180de858f0b1c16a802c9f8b132c13884fe9f871d243638fc1860219e27dfc0ad051a08ba7dec3bf1f7702b41ae4325866e0c9421c4fb9887a11f427c42cf8c9e19ca161c2c3059e00b23a7c7410e9d) (ReplayFast.packedGroup 6 0x474e2b383970ad646548a5c5730ada3eca860c7730ae615d42b690c123463bf2860d14b0ee615cc2b683970ad617e4318862b232a430475f5195a32a096c88450c1872e15ac7c284f721ee1f9c4698857074e0d7c860910ca2971dcc2b985750ada15ac2a691d31cde3bf476f87a103da452c05451d38ee615cc2b691d323463afa8e9c5730ada468c1cb856b0a863e1427b81ed21ee1f9c3ef88d31256215c40783a706be4434118825b218e3d928e8c7a10dc6152c2a6909d22f61b2412683011ea946062b185f9230218aa8e7c8f5125a22b28a5c7e711a6215c36e87b922961b328e6c35f074d465604f910904c246528e5c77323454726050824921e91fee3ea8075925a1fea039c075000201ca8e3c53b0bd1471612d822aa38714ec2cf51c1885e14828dfc563237b15ac84cc6e92131226e491889aa3771b8c3d085970bb618e28dcc91b0ff946de08b81c2a36b41c446b48bf924622fa8d9c2f5071946c62ed863aa30317e412880f10c76176c8c051af81be006c0e791ad87c611ca8d5c09f00ba03b406c51a98226469e23981cea34b060485a827b101e24ac41151a38f42468636e87b2a33f01740709018a33b17e4318519b80ba00f40708094905722044155199a2121e843188639041a05cc13184df0f6d465e8c98560a32b17e43d0862b0c721d342d585c90f6e148420e91930ac2149438c902f0ee1464e34e869b0e31443604f910ca21f443c23188472323204c0e0518f9eaa1ef28c6c4810689462e007801d06b20b7a860c25b218146262b59108a30f0d9c1d351858ad6458a8c1c117026946062b18598a2ff1ea431f517d8e0a1c3c3c7517b8dc645e63d086cca2ef1b8c8bac35917c945ce37191718f421eea8b7c76908e545b62928718a2d705e40365169874e214c8b3c92d21d945960c0806ca2c71b7c84c51618ac617fc855514f83fe453c05c515fa21e45443524879925a21e28aecc8108fa31d28adc4590a414566231910f0926455e420892b10ed3f762a18fdca2ab0ffc0aa51539eaa0a728a8d00d11e5453e2a581c8a16b150c85a514d8336024a8a5c35f09de0e9a8a4c09f01e2094406c801b01ba152c2b1863f09d6067c11681cf07c6451e3b58472a28b039c2b29143817202f40228354a2831b8c2b19098a27f036400780b8a27b117c1a2513b8aca039c2b5895ea27316cc31151378aca257a89ac8f9092644ce481887aa2631a9447c890310f644be2318492a25b22043f4512b83c202a2894c5f90ace449e10f90aaa24b1b743ce86cc9053240c414511fa23e1a92891c853074d4486420892b10a1447e86488f2919724b446550f9801e007487c511d8dba1eea88dc8ed1246250288cc74d053a06ac3db84390e121e3a88bc09f01c643c400780d8a22b0e9c1af91138dba1b32888c35f221f118c1a2510d81ba037c885c05d022144262fc909ca20f17e431f5105813a017407080d8a20707c43105101814243fe0909034a1fb027c02e80e901b143ee0188f9aa1f3125c1f4835905b543de0f680a8a1eb048430281c8a1e733040568b5aa1e3159c04f80e321df086405c50ed91ea1a92875c031014d43a63a687490c85439e2a5854721cb1d343a48638a1c71b8436550e184360a7a86fc3e905c143760188070a1b70d7c1a250d98c361a9286bc1d51316045c85748139206204a86ac5cb044218ba869c0a921971f7c864c92b101e431e23181c0a17b09441248ed6a0431b9436641618382070c0b09021048142ce128909d8f4218fa848c7830f121c627eec8f311f624ac469880f0fce42ca7cdcf27014d3dd63be81f91ee71a947b6cfd301513d56285851d08713d362a4854f1e8f0f9c1f2802c9e4f3f4c3524f05861e0af276dc9871f8d3a9e27787b69cf305e413c80971c730c1c1d44d918ee61a9253cc5cb0bc927d63de86c30f6d2796469885693b71e843d949c384a218ea4d5c33b0342025a4c5c03703ce02924c3c24b049e10e24c1c2eb059d219601b80ab1fa61a8a419c8d311f518f632085530c79202e3ac87430d621e52238c3e1028a1154206402587c611c2010c6e30b3900660108833003207443aa80250aba153c04e86311306067c14c4021813a009400c8865130620cc40581d10eaa00440108987050e053c20087b710c60d5c2604987813a009400c8865130620cc0e88755130d1fae3f5892b0fa5261e0cf829e93073a4c0f18f7290cb20cc0e8855d0a9e172c3194833803207442ae854f013a20cc73c81df0c623ab2419c01903a215742a781e303b618c4793401983a215742a780a1013a3a1c00c8f0503ea18c47a9401983a2260c05080251e76067c050880b08023d1c152809d1d0e0ff41f4875503a2009479d809f1da221946c78d910046006414c8253049a10e405387e70fbe234c49588331fba0af41af8375060e3d5433b83049307028401290911e7525663f48881115322a42a24865813a028474380251e760044010803900623d1c71c8401200d202e0e8855d0a9e202c3188864929f162c487c7e9110222d2405c54f0aba074404e8631121d11c627284708eab15742a7809d0eaa253c14886311306202c432890f921e07940f18ea6921f3ab40f08f9a90cb028404e89589017260c4878755129e0a2c1498291004a153c04e8555013e27944c589b1138605741ed84d10a16)) (q (ReplayFast.packedGroup 6 0x30d473748418aea15b40b085731dfa15ac8848efb0efa1a94479892b1082479c75051118422067c14b4ea18ada15d42b98efd0ad61e8484e855b2226444476a4161892a09440b04e098efa447a0b0c56d092a05842b98e091c0a3a8287cc09f01b2018c03287a11c3a18f43a68f54a1a745646cc4ea18ada027c0b084950ad6038c06e835f222e0e9c429892d11ea1a94701c09f01b2018c032877d1c0638047aa8e1d813e03741c480d900c601943d090b30c7a180c88c48ed924623b2704c09f0ad6038c06c800f0036453c06e835f222e3edc7b2877d22bd058624a825102c130d62a190d282c312540b0809f0ada30d48c48db383a236cc75e81e503ee3a3487a8e7e9b6707440f081f303f236ca624c88110b130d62b5849521fa15b40b08c351c3a46247ba8e5e986b125470490f90ada058404f83970ad63a842b6856b0a861df475e80a921661f9c3ef860511a624ac7b18c351092312287cd18902c13a8687d86a511ea23e4496890310a621ec1d383a906be0c1c18780df21f23a82704c49502c2381627784f58f4244720b0c09f0ae615b475f82511eea3edc0b081d103c207cc8ed41618ada15cc75f856b04a243f47308031014e1f9c46988fb0d46197c3f1891b0ffa1f8449687d50fbe24ac407885721f63dd47db809f072e05841d383a906be0c1c18780df23163e52185c5ab0e3105862b9856d00a2381470482650aea150c27784f5090213c4245913902c2070c185811700da3ce40bc8215053144e67b28203206a0a648ed811302f204d224ac56d092a3ea2898c56d1f513a9e3d08ea6a25f1b745f2511581521f9c46988fb2197472c352491192221bfa863c4631b5f150c8cb4c49901e21760e1800b068d125689c8c490aea15b42a1849509ee36bc118885d1df61df40f886a511ea23e44968903104a21ec46684970926188c1f485b3218e432c765813104f5432e02182050242055a863c5750ada477242ecdaf0ada096c42e81d703e23d8a42ecdaf04b608c427b856d0a86431c8e586a511ea23e44968903104a214c43d88cd092630d442e86229b37118c71e485d89ee125c39784930ada15ac1d383a904f60d7c098919f10ba44bc71e485d887e133c17483d902fe0c3c1fb885d1266219c20d84631b35431e27b85730ada150c7db8f650efa1a9447988f511f224ac4968903101e209443d88cd219606fc24b86230086044c1f485b302aa3e160bc827a9b5f13dc04e85730aea15b42b58edf1b5e3bec77e877d0d4a23e4481887b09261e8431f860523b93b7e0e881d703d207c46d9cf6321ea3cda6d7c4f7013a15cc2b68daf0c0a36cc76f86a511ea23e4496890310a621ec249845f039e006c8e68fc69dbf15b42b9809d1b5e18148e58db389ee15ac7db877d0d4a23d447c892d1206214c43d83a709260d7c22f80df0036073a6d7c56b0ae615b46d98daf0ada15cc8e58db389ee3edc7b2877d226136be35288f5125a214c27b87a10c7e156c88a4c3588c63d8a490c01d05bd125662485750ada150c7c18edf0efa1a9447988f511f224ac4968903101e1f5443d88cd092a08c412d8f4103ca431a24ac56d0ae63e146248f83227202742b58751092a124c23191e71e811d460e881e503ee3d0487a8f14892b15b42b98f850f4213c427a8db318923e0c89c856b0a86188c31085b30c7e181430184950c96235c46a8923127a248449d8799186a1e3c619871b0ea112562b68f4109e213d42b585751dbe441472280511b5e36cc2a182290086118c24a816103860fa41858113000645ac0aa5139989215d42b691391cde3dd477d51398ada31248ef91e509ee150c8f0823104b608ac8f4877d0d4a23cc47a88f911f624ac496890311a6203c412887b119a1f9c89c91d8a3d33af46798f62a3c331248f051e3928a207e46d881ea3c30e5c2b6857323be47842b5910d06b20e248f284f723c608ac8f3c605213947960f681f11d79478e5ee8bb317c21484137845916dd47867db8f751d7d477e7c18f751d3147762318ed4a3b73d9487f8f38a33317e404e845f08c63d0412d9198a3a7075c7465199841a072a8cbc49303823f5c43b50cb8ae615b47b290b51e7143060eb912e9acb23d4496912299e7075c2a190cb21ed31262b985750ada15ac86086a511e623e44958903101e21ec8cc809d0ace31246b28d631dfa3b7c2fc910909ee08c48948ecb03d242d42498ed508be08340e686310052049c3c3919698931a9447c890310f623d44968853104a23cc495880f0ae615b42b591d323ae3124884823104b644a48d284f70ad60e9c1af919f19e546960eb81e91e1533ce249827b08c63c2c0c08e3c989313dc2b58543074e0ea41af919f1cc20c3c7ca8045189208c412d8f6503ae46940df849704f63ce408983e902f2087c0a74c49813a441c06e87ab0f5a33cc6248cbf04d602b460851d78ae615b42b58f85221208c412d8f4122523c540ee90b4a333430435288fb11a61f9c2ba856d233239bc87b8edea333430435288fb11a61f9c8cc88f31256203c2b6856b0a864424118825b23ae43dc74681d7218d47662a190f71d1a075c85a81bf092e09ec73f811307d205e40a951d79d323d040f08fdca33315cc2b68f8521ee3afa860c5730aea15b42b587732182159c8eb8efd0bf246628ebd0c10ee6474a8eac65f0d45) (q (ReplayFast.packedGroup 6 0x7dc73391c91cc9359e0e88e7103c207cc85e8ed71d9a23d605090f490b3158c01046418ad615d40b0847310f613c42b98cf31ace04043d086e31d42165c29a917309de0a2c84e86410ab6174c8bd86c906be19b42ba83a710a62164496888111ea225c35285310efa01447154ea18dc61e842a5909d1ce70a2c3dd4d6783a2158c2fc91bb0c5933ce0e88e7303c207cc0fc8ed91d9e3bfc050824921fd13c60b085750ae611cc43d8ef909e203ec2b58cf29a9b17e431644f189e215d42b9816108e621ec77c856b0f421b8c010859f0a96158c873909d0c7245cc11882490bb60a148e88c1b1846359c6a68d210c2e3a82278c47302c215d42b9887b1df215b413287a10dc63f741458283182230bc61184f10e861e6449d893d11aa192a7eec6e30f4209948b98291052630bc5de8b770e8613640ae8f978f32478c120487b88e605842b5887b03a2398a7c3c1c9003603627c2c24521fd398e0788251052e0a6c7c2859d0b321ebc7314f858a9618fc31d87af0bbe167a7b9c6e323853c8629f859e9d831df4352487b82c211cc078856b226e21ea731c5df0c8121ee2b5816108e621ec481c0f12166152c010487b82c21ba42b5816108e63c8404f80f104a203640318065001e006c8d585730b3a167c2a590e70c7646c4731877d0d4a23e4481887b1d82124c24b845f07d2073c2ef829702aa08b2760c0f104a21674277829b22920a72731ce0d1d82398c87d8773231d3c8607882510ac617e48c0859d0f5618fa78cc05d007e0242787c7a307121b32773d16f0c613b8622c87fda38206ba23ac3e309ca11d2239c1610ae615d42b587fd08e53a0e2b2809d1dcd1ff61cb87fd1d063c3c770856522c53b8677081ed03e239c2770cee103f239a2787c1d1013e3b8c8a28e849dcf039c8a14e859d0a07b40eb81f11d1d3b8e302825b013e07240e5863f22fe0f9c8a34e859dc607e40f28e849dc73a6c0f08f429d0707447418ee71e1e3b8c0f88efe9e1f02742b280e704b644fa773cee703ae07c47b34ee79f0e07947a24e839d063e1c0fc8e9c9d0707b40f88ec08ffb07442b185f90c6218b48dd87fc901f27dc50d839914291ff62fc81d11dce07b40eb81e90ffa35ac7398ed91d9e02740909035039a09748b747fd8bf2027c40780e70ffa213412d8f0e901f027c748880f1d053b9e2fc8ee3013e3b9c74e80e70ffa213412d8f1903ba3d12773c09f03a207840f98f451e32203e12d902888e705844078565230a11ca76ac66d0a6138de3b9849299e71594010485787c611d2407c16108e6203c6798e37072e15ac37190b708e6058437187a110ae13dc2b5854d22f60d7c3d9877322d138de1cb8e36901f11cc0b0880f0ac60e5c2b586e3216d203e76a816108e6096c11885f90ac60e5c2b585430f42465437186390ee616742cb85d30d4a03b4068853511e623ec7e6892b11a619b4407888f0fce14c4054800700a206fc7084ed5a31211ca711c5cb0c55215e23981610aea0e5c42b8e2319e638de12d822b22ed388e7348f751dc133ce1cb856b119b1e84371863f0c0a08ac8ba485788e605842ba856b0ac6462442b88cd1c46158c371853d0b2d23361cb856b00d2041c01048578462158c1cb856b04b6233442b86a511f6234c3f38cf30b3214f47098fdd1c6d33ce07680a91c25215e2b18856919b0e5c2a188570d4a43ec47990c91d09215e2b58773232911ce0b08473186a15d42b988570aca46f242bc2311daa233412d8856919b13dc2a1822b19e61df435288f311ea23e447d892b125a240c469880f104a21ec46687e7092e188c05483e90b663a4485a81bf1d06044c7c2815299e73b046798f669dab08c47718e9d1f0e096c3be8f451d433f743524e09925a1dcc8764db7905209ea61ad1bf02c111ce0b0856b08e6159484c484189ee0e9a239c4730ae615d442088579ce63dd477f484188e605842b988410ad646ac04f86a51ee623d447c8e9d1a8e387c496890309ee214c43d83a70752125c1af8307061e0fa406f8ea5001e007403286e90a760b8434b86670cf121062b591ab013e15cc1cb877d1f0e3b0473184f701521f9c46988fb10ae1a8c1d383a90cbe0d7c183830f01be462c7cb447382c215ac23987fd0ae615d477c47fd8bf218fc2b180e70b3a16648d887ab0c5511ce2b585f902c218fc2b185730aea0e5c4208e731dc613dc05487e70fc6234c48d88fb10ae1ff435286a307521dcc31586310b661e943cf85cb044a3b3c0508e73006e0c1c32f8d6b06b211cc0e78013004e044c16f813b05723b9a420c57310823dcc75d4841908215cc75d48418ad605842fc85630ee618ac31891ab013e18fc2b988411c92347c27b90f70f4a1e7c3f385cb11a6089442b83a706be037c00d91a6908315ac0b085f90ac61dcc31586310c7e15cc01880a90fce1f8c469891b11f6215c3fe86a30cbe027c2fc87a50f3e172c1128841186a0e9c1af91ae986b16cc27b848b1b6e46a409d4841813e0e5c78c84f7074e0ea41af8307061e037c8c58f2082c30584898449584a243e20b0c4950aea15b40b0884104923b5461a81d103c207740f28e6f1d963bec2b385f9215530d62b6857504923b541188543186a382477d4c358ada15d461a82491daa08c42b38219233a1dcc35288f31256203c85a91291d9530d61248ed50462) (ReplayFast.packedGroup 6 0x2fe04e80be816f027405b412987ce04a2206c3e108193f063a58fc08cf31d2c33c465d8a4a197206ec09f01b9036604f80d88b43027c2d040bb813a02ea05cc09d0171036e2c180daa15f15f48d5484d813a2132855c1db022e42bc0555029887206741ff814ea01f1bac3dd44958bfa12527f9c65f05bd1f863f087ec9f0b027c7c24fed8a8e154c3164fdd86fa10e2482c8d31209270e2c085f913853e5e15981349f2b197c43247e1925a1f8259cc0ff0a822ce27a0c04705bd3b7e02b87d50fda22440378071018a031c296815f09aa0ba470147e18fc2029a74cc7d50fda01bc062817904620a5a733c05f1ccd3a0e1c183d29b3703d46cd4e6780c210e270ec09d01f2159c8774e0b925a1f840544e03a1ba01bc6d9c44b1fd9366e04e8567043200f405c4cf3806233ca3eec8810fb933ce61a88ad10f6029261ac5370b192ce60d4809b8672026604c800f0135276e2b1859c9277014486e48498a76179a408c5d91ea911ce2398e671f511fa63d086d109de1eea198c41b0dfe3fcc43342e5866210e216ec2e5002a0b7206dc09f00ca0e1c06d46cf8e621e3a2fdc52108a211640a7456b88a6053a278c255087112562fd871888e715ac04f86cf09e2094406c806300ca03741af84731cce1fa4408909d1c3a1254701860509de366470081e521a5204623986d10ae6381c7058f550f761e943cf8439231e407c3c787050e623f0434847e98ad6027c12880d900c6019402590fd0da217e48849117220e18ec87487a50ba615cc7308e071d7e00c421c80a7203e1fa48c788810ee633ca278c6cf0ad6212473384f103a2395c447479b8a82024a278ce670f36096c7ae879b04b611cc36884f11cce08c44ed8773186a150c4088f41073a443a3cdc79b0ad611cc36884f110921b3c1cb809f01b2003c00d80dd07121e844ed863f0a96181430180b90f7640b4114852108b211440aa479b90921b3c1cb83590f36096c1158aea8f3715ac23986d109e2399c42483970f421aac3cd89da91f70cec21c48498d9e027c23986d10ad617e473384f10f4244244ed863904b61e1c42481d11d0623ec2b380b9002e158247dc8fb03da474a47dce9903c23d02424ce6709e215ac884823108e61b444ed877304b61e84367857304c2212447d8811186a3d7247dc39d09ee46648eb886d868a21663e48814909340bc1cb835915d62ce459386290e86134c3cc8b2d12762cd449e8721123a1d3a278ce6709e1210e20d888d10d91b3e36780e901c6094413288590182027c23986d1072e15ac7338db30ae6210c3d0909d0ab618141ac8f0f205e1eec148829317662fac5b78bdb02ba13443a18f96908715cc1cb85431f6e3afc730877d015200c43f387e90fc2234c440892d11f6212443e88d10faa1a9c311865f0b66210c183839b073e0c3c24b8f9507d20d641a182a105b9210e028807100da14d40bc85e89023431c7a04751925a2042367c56d22961e842b9885908e61b441cb856b13b61dcc7ee80e10ea208c4130825b01a21b34367855b0d3a19b431c878f205a174c39a87310f7613bc290845908ae17a429a8843111f223c0f281f11e81223e7c181d71ec5210e2b688430736223c71e8d9b1b5d223e2b6854300a214c4448888f125a24ac40887d300e2000c0df8f5c8ea315ac23988590ada15cc8a58fdd01c20e5c36889db0ee61e8404f863f0c7a156c30286030ba63c3c36686c90f1e40b41af866d0e6a1cc43dd84ef0a42116422b85e90a6a210c76f87511f05210e2b6884322b238f2421c56d00a214c4448888f125a24ac421885107420c3c8ac83431e960a8402282e09fbb0e5c36889db0f421e6c130825b01a208ac742835917ae0e6c3dd8bc11f0f115c290479b813e443431f8db3071218143018359205e08ac3c78bdb17d62ecc38d874309b21d843cd8be71e7b250477fd0710e9d3b8e2e285cd0e313b362f48699201e1a3a750c6990d2e195c33c4cf391fa225c6794e678db211ca42cc56b0bf22164859914a99e71a9c32f86990d2214d476a48599cce17e423986d10ad6452c3d0910913b6216431c823104b603443b987870f021d3423a856d1d0633cc61a8d990bae464a679c74d0ace36c46799193015a16ac3164e67a29615b42fc84730da20e5c2b587a12212276c42c86390462096c06887730f0e1e0423a83591cce3a0e3a6854d03a218b42d585cb232646946d84e678ada33cc27b8e6721ee431c7464e678ada1f9c469887d0926398e2318f5c99e73d042318daf073a325a61ac4f7218d21663d0910901a21b32278c5731f6511ce2ba84731de213c40e8847302c215cc1cb856b1cc630d474181d11cae33cc42c8d669caf027c302825b1f0d33ce0e88eb51ef633cc0ea85630bf218b47ad859904b646c261ac56b02c213c40e88e6308e615cc0738c3519e63b8c6b3cd671d2a3a240ec8eb29acf359c0ea81ef1eb1359e7bc81e31e7933ce75a8faf03de3dea61ac16101da039c2b584f103a211cc2b985630bf218b4318877323763ad487d8e56919b1f5443dc92d0fc119066f18de5087113c60b0913b08e605842b58641120613c2320cc3508e605841cb856b09e245dc8e288cc89e315cc7d6447388e605841cb84f103a2190404e856501f6450a320c4f103a221ec23981610ae615d42b58cf30c8221646b381f903ca)))) (q (q (ReplayFast.packedGroup 6 0xc9c47d527f835a066421c4fdd81b23f7480c527d88aa103293dc4e3235949e6013811305c20fa409a527781160b8293ac387071210e2939c25f04c210e27eec4e91fb949c612d81ce9fd3010402e80eb1fd149be1af9018a4db0824935c121039949a62b081cd24cf1db48d652658bf218aa931c23101bd4986165802ca4bf430c43a86fe9f2f3e5c3df520783ce481c9155155834a455292ec5731151496e2ea8530a4b319e434852578b06036292ac06300ca10e2929c58101b113c612c84f0a4a3073412c88da917322e4453524f8b4617542de88b7117949368638642a497210c46185d5121a17b430f52498be208d48eb81bea48f00741705245a0aa20dc18d4ffda3263ff2921c1a5032610e2920c45f247f0d1c7f280a8a47b210c461523b9faa032281dc03f207542d611a90b5018948e608b8136a46f048401f92358b96068c0a852338bae16c2918c0570aea08d40ea91f7a3ee03127fec0a11ff948be27288daa45b0134037522b830201ba914c03d01ea02e2913c7ff0fc90ade15b813a813703fc04d51e38082478a912c2c50059488e0a7873b02a143f6074858301b6261c87e51198b064462910c14f02a2487e39d903ca43b09240e4521b8a5e48661af866d0d953ee67dc80a6a2df0a948b75217864a1a5a90ac02705bd481618792051275484e19686989e833d0420641598a5e429c7f1415382b2004c0a95211a1d6233486e47e180621f82907c1ab053d45d61249174a41b091406f46078c0e1c62125c0ef21fe0e1406d824f0496261c192851907a5482e1229174a413138c46d5207919a0292902c8cd21d53ee67dc87dea407160c88252019fb63f8a80dc7e70fbe1f247ec901aa3ff00e415280ab1fca3fe2705cf851c161fb28fec7bf23f71f7c05551f984a243fa8fbcfdb015547d63d0863c9147238c45151f386be0e928f8c0d900c610e28c2c577230947be0d48090a3db160431f4195834e06528f5cff10a5d3fce1508ff2a3d316cc09b51e5808a0d3405b51e3866602428c0c6dd12361e848c051e18f4218e23e3c8330f8d477e0cf85e8a3bb045c0ef81bea3b705b40b8802ca3b33f6406251d790261fc406251d3902615128e8c7ed018947263b986a6a38b032c8dfcfd5068546f639b85d0a377006c04951b7854a0d0a7fec57f1ff946c62bf8560a35f1b9428f9170a3570d9443587ed018d1f2e15287cb115146a61b28fff21d9469e2a380b8a34b219c47951999cce02428cbc38f15d9465643587eca31f0a948c5c343109622a28c4c7c3108922063cb8881128146160269000a303156c364517f83c602a2884c2ad221145ee2a085e8a2ef237c475517583fa44928b9c0ff06720f4a8b7c375068545ae33691698ba614ca8b1c58101b9457e2f881c0a2b307d401b80aaa29f181448d514b8ee6452628f86e5228f1e843dc51458cda1a3a8a1c66d0a6540a60239028a27f17c4433513b8be246da89bc041226d44e633687910d6944de1958090a263117c1a351258242072288fc031014944763d08fcca23303bc1c29018a2270134062510f870a0372886c191033a10e2884c6670cea197287fc0ef070a160c06e50fb8f4e46b215bc2b70f7d43e602680c6a1eb05943bf50ef814e00040634e099c121fb2876c3650689434e1998096a19318fc863c76b09ce46b285ec36d1fc542ce00380c4a1570db435d433584a22232191c323066a10e284ec2311119416602687df1fb2031a820c2510b0243f280ec3652037031c7e7c00906853ee67ec8f8586ca3f8a787c8a31dcf238c3324edb86ca031a701c0311c05395e1f18ee699e7027c76d4c35806e42aa4d5c56d19e5260e2b68c34927b114482c49338afe406a481c57f120524c62c18f0e804315fc010492d8d3a4492495c03f1355248e2bf917a923715fc84e49198b0642ca48bc57f22fd24563a289829227076c8204911813a4072167c745059d19ce3a286728bab1d1c2ea490d8e8e3f3a3a9c7410ea51e5e3a187968f331d0c3cc47938e861e4a3cac7430f290fe61ec83f887e70f641f943f787b20fda47fc4c71f7123960fe8f8491b70f8c8b748a58b02395a446c57f221121d64468874907f223441f4821911a2082406c88d1019220649188a48fef248c3fb47cb91021f2a43fc88110fd212e440884a906b220441a48179102205a401c88110051fd644087f490d724b443547c1925a1f02416c92d105917de46d85f69183236c46048b991b622e240cc8db1031238e48688e4913b243444e48df92662442450c93311410476499811c91a724cc49848c79266238a438c93310e1206e49e881a8cab234c32a487d91a621f23e1c91b0f85224e48d889290cf24ac43347bf92561efa462c92b11fd1bfe48c86fe914f245c37f48a592261bfa451c9150dfd195646f86548bef231c2fb48a1918a17da2a2c8a50a89227e451854490d722842a24869914e1512433c89f0a89106e435841a8fef21a420d47c590ce106a08ec7f7023900363e2800c8f831f0400647cb8f9600323e3c7c700191f0e3e1800c8f7f1efc00650b783fe02e42a581c89fc715d47f1480b89ae202a81ac0a12069072e05081ca838f02840e341cd814207320e7c0a1039d035e04f80d69f8f027c7e340df813e037a23cc3e308f111de1f18476839302840e445b18a4616c205ec09d0179) (q (ReplayFast.packedGroup 6 0x16329dbc72325354ed68388908a76721bc49753b18a82179a9d7c56d0b194eb62ad855327571d2c3a486c8a753013403853a7808e053a96fc3a702c2279496f53a5874e4b647f152cd808e054c0a883e125994e8e7338096a743004c0078176a16315ec858539f8ade219a9cec6d90b1d40863d09020a7371b543525399846218ea9cbc2130a2e0a629cac1e30be206fa9c9c03d01ea024a805d00b0c3d4e462b891128c6b015c297462f8c5e152c31a538f89d20e32943c1d3250d4e360ea80a8a71715942cd53898126025417a927ea4cf096c933801f01b14e1e2be8598a70b088c1a780bca707004c05c4f279e4e02aa9c0c20320694dfe02b852ca6fb1814124863aa3bb17c48ee537b8a2e0a7a9bcc19d0a320a7a9bbc90f0b1d06860d083fd87fa053a9bac7e70fe6029c00080c4a6e7014429651a7807a469c8cf53718b0640629b7c583233d4db61758318a6d71c7c3a7536980d641ea9b3c18d0c964d9640688dca6c718140e55361805a3d1c17d8438a6bf135c3ca424f8712093c06e535d86ce0d129adc567043218b29acc7230ea54d5e3b090c290af136c42b53558e4e18743bf53538eb21e529a8c4cd09f54d3e26584faa69b12e4238534b8e6a11c223ac1c508e94d26265934788921d4c9a2d07309f54d0e36c8982a68315c42c692fd018d46c62fc91b0a67f00e405352e3a5c6260a99ec34d017d4cee2f59314a673011487853378c5a18d42f58773266b219c47986a492230114488533391da22fc998c6730dfa1752997c2a705e20d0a996d1771229218641d8860a5274a4c892532b81de094414e424b8dc2092a994c5f925c14c7e2ff862ca627156c316480990123952893c0632045202640485351f52449c98f52958086087c05f512780a215b4989922b1e56449c7d592ef11563f6443385eb0be23d5c10288f5224a4a54778522b806648aa989c0510ada1f4c3eb8ff1115e14b44c192ef0ba63eac2fc91d926254c9e3029325840a449298fcfa9101214d4758856d263e3eac991d31d121e4bba98fc051240e3cac018856d0b964c7c4c185f90c5a074405287df0da63fc47d6852d2643174c8ec531f80624b7298ec031263707bc0525319a5d2162a404c8091ca947862ff81cc901320248f08f7725ee3e628f0c8091f5215b47bb8f9923c23caa98bc1ab032e10e298ac7730c61478601980f900a214d498a88ad115622bc55087d700de05e443385eb262e3eac10c863123c2364298bc5f11eae07fc1248296a62b260c368851f0f761e84989c6d31f59478636880f91bc2377429a82190da63eb4125851f1de20a7c74c85e110d617ac31651d98afe478289dd1d90fa520264048e54a10f400c43d886b014e17ac00291310399377e0f185f10c3d24ee801887b10d602a405381b5107b00141a34809907a3ac47d4856d0a6a3e644048f57006244ec7bb819f1bb6377c84380ef048a0a5a404cddb1bbe00c409580a7006201443f387df0fc61f247f887d70a5a14bc49d806f02be0bac225818b100a202482a883b08ce0c54988c2a5068d4876302921c907b20f472a51fd854a47f2981c58104a2036241ed3031f5215b429a8f771f323cac7588ddf1bb620f498880ef210f3bc484380a6a62344ec7ab8ddb1bbe3ddc02880a70fc61f5c0378179210e0a5c1228ef0a2773d5c6ed8ddf1eee01440e880a50fbe3fc429685d3210e3bc4122860525c120f66ed8ddf00a2076c08b80a50fbe1f8c43d8fd71fe21efc3eb88ad0a5a0a94153806f00e2162c0af8e030896119c18a913b107a4c3e46c8648a4cf1604933530d84a20a6a985c35f01b9421e02887df0fc63f647f887d721f20314296806f00e20dbc1b881630896421a984c51f260f092414d53058a3e0a7a981c031006639ea980c51f07a94bfe32282350ae24bd42c552fd8fea22d297dc5f125f3219c45552f781f2409a97ac8ab1fb2444a979c1170be21f2a8e8c11723a14bc611a80c4a5df19142c552ed857e20d641a88fca5d722ac2c452e98fba22d2973c7a10afe17e431c52e580a2481e0189206857f0a9415f52e3912622ba970c5810c754b7e459858ca5bb243c05351ed84a247b296dc037014d48f691e85d4a5b33f6442852d786ca3f648068fcf20014b5600d8096a5a718140e652d181ee4792967c575235123d612d88f4a5571ce495552cd823e10e2965c00900e14b26118827aa58f03948f2526386be498a962d1ad0eda1582961c1a30f354b063b48856a51722a440b884b25154afe267837aa57b15cc43552bb9fba4ae612f80d8a5174a2c0df51a5a34a1a8a95bc7dd11514ad64218928a567015c2ba80c4a1db400c87652b18bfe395e81a81cd09ca395a957c54101314ab62f8886aa24f17e489352ab85ae40f2954c7a10d914a9e2c092a584c24412951c36506854a8689881cea45f073491781c8a00315dc800529f8ace083405c529d9fb24a6294dc4430ea54a661ba8fe2a52f10cc1c6527b8eda49ea94ac23122254a4e27281cc9fff0dd47ff916ea523160412d91049007200c454526784b6181406c80dd0ac2006c1c09267039d443e072910ea51f0a948df8fe2a51b2a847f7528b80160d0a944c37522de3f547f152878066013491587d50fa61d447ec90b4a50b08d488951d180ae08d43e091d0a50701b41f4830705b54a062f5886691f7) (ReplayFast.packedGroup 6 0x2adc3c9c4d3292d0046557871d00221e4c3aaceff126900463b980110eaa29bc4318a5f013a11ec2428487144229344eb83590a3e526a3c9c0110eaa29bc557871d1532218c52f875d014202743bf860b0c36275c51084af06b2147c11547558022218c52f8481098e2a643aa89a104f242b45574755953200444318a5f098e1204050809f155e42b4132827120be27c21fcd0b9295d008e2248aae802300443b987b68023008c0088a3a80472adc3ac809f12fe281c01183b9155e0e3c38e844d0d561d4c48e90b90f25008e26e8023076e25d2011c55f0aaa027c4a3838e80232adc3ac8773013a135c5538aab101624fc82b887111a61d5494d8975144200440118359095e0d5c52f8a4d08f6275c15887290efe430c0ef83f8a5370ef45104755940e0e6c94d8754954f135c3ac8aaf0e3a2a9c503844d0ea65316a52891c954f2abc5538f3d26bd2a9e3598683154d530e9db8a4ca9330f144ba4f6d9eda1a9a94dca21078225d293bc7e7014d216e0af818a86371c8c94d401980d60c6a008c863156e52a4559809d06b20d5c23d849b094612841588a6f13ae29342668019087a1ca41f9885b20ae42e4442935309f6004436a8aaa804702741e0949880230f1404e80230022027c1328107153209dc13c89d7134212d493b54c18e3a1d4aa5fc72907e552f639483f4a9671d84263809f29661e5451d86ab075e0e3aa5dc45129731cd481e54b7828a0892a5ac1b313ad52ce358876126bd52c63ae90c2a95f1d643cb54ad89c611e2a55c4e30d994a6e839929aa95302842529030a94f00ec97954a5a1721e5aa51d00d068952863a9949f8efe50f6469891ea47715dc91d916ea68f15dca1e50ad8e3a4d1a0dfc5f1037e42b4054549d8f1618c2a4dc55d0a9e028404e822504560534315549989520d62a4bc7610f2d01563fb941a80a7014c02a87f6a43715d490d5495813a0b341ad54938e760534832549190720c5210dc0a1013a089411681450aba153c22a821b081a4d2c39d862aa91f25cc4b8802c8ffb116414787fca16f09140ff90b70172006c2a380d8a71313a49c4548d874e4044055548b8f4a094c31f54898be2118c0e1885926b9521e22d8438a46b00fc96a9234a90b172c2f45483a6fe22aaa40c0c925b20e9aa3fc1ef015151f602083fb065e0b6aa3dc3a5088a0e9aa3cc22328b151de10680bea8eb0a947fc478d8f1a1c62a39c5f90af218faa38c30f0751013e027806ca8df03c49c3546d840a4092a33d18506da519a4afc56501f615e44af546b86ca51a676d9467a5b20e92a2cc04528b1519638c91930a4a46c2a31c56501f602e2a30c56501f6409aa2fc6450b1d51760228351017507062f884630386002c0e0545b84b20484934545986a202faa2bc16b0c713f9e0f58fe6a8ab01941c6545388b60cf2a28c7810e31513e2b28598a863014429b9430a89b10cc19e5431a862260a88bc58104a2445aa25c455081150f6a1e80c6a53b4a744555449822e01d43a88879026a06f41368490a0a343e4174804d018a00c4037815d09aa4142a23d2f90b11511602982390189510e0d18098a27744ec0375441846205e414c5371870a4dc2a1fc23109de09fa490c00f124150f63f9943b920a1aeaa1cc573280d50de35c884b120d50d61f78b4aa86715c4026858d28634ba403845a180ba1682809d0130151438628990e0a85f1f241a3542d842e0d3c05b41c388c607940e1542b8ace08349f24243824a090c0e4542988a61022a13c217016d509620082daa847081c47a41bf83c606fa9bbd37722b1438e2c1838521c5508611d9112a83f15bc369858ea6ff15d49bf541d8ade1632a0dc9410f2d486e02b8fd91fe2486c063541985be0b7415684030e311516231854510d2204c3e4885ca82f13dc1d454158aca03f4488530b8be207640df434183da02aa0e0cfd7201a07041a082312615504e36c858f2823473c351540fa33e4a949c4537f9fe23f6402b937f018a50362e99398a8174cbc16754098ac6165aa03c0510a5d501631d82870bcd500e2b19098a803036414e806300ca3d529ffc53b27fb1ba42cf53fb820a167a389c7130e0a1742805d00b01554fe622f835f0691170695f83468b77170437a85ba921b058c486418f8c2e1c9c2e04189831e10540c453f7806e029448793aea63f083498f53f58116116c0d753f38ba605e42f253f188ca0cc2828c44b20a14c6698c806ea7df0cb416e53ed862a419c3a953eb815a0d629acc3f720ae4d622dec5a30b794d6648f9358929f253c0524b7187de2dc29f4c2e106a94f9e463891ea7cb00f405c5247801e491a9f1c5790b314f862b786d70b194f7e11a81bca7bb15d49bf458b8ae2162a9edc57d01b14f661108152a7af1c843a953c98ace088c05f4b2b965e161c5954ca1820a00825ecc3e119424f24655848717b14f26650848509062fa2650c3e307c232dc650848f17b533061f183e12791328e6518cc1195611f465b4ca3a7ae32b42428ca2a7af12042458ca0a783052c9e053d58ae2031a9e9c6dd0d314f463c5835ca79f00d46de53cd84364f2e3c5862ea793086c28b878b097d4f1e455858ca78b21ec456858ca78705bc01653c18e76103a37dd0b90e86135c9af86fb20a94efe469893ea77b42e446a502b87320ba481553bb80ae15d406553b98ae2))) (q (ReplayFast.packedGroup 6 0x55fe1a89572aafb000c985557b8b0255daabcc541233555de2a0940eaaeb088c1aa5573843a02daab8c66d2a2555be3ad8330aadb0984a37432f865e0c7c21c47c586c20d8c3e2556b86be46daab4d1930d99559e2a0903a8b9f173c38c44c189de1302ab2c2070399558e27b92deaac34754170555f82ce10e2a37c54128dd47ae455800123d555764829512aab717c40f28544aab317c4a8f555789c60e32aaac6370f6d5496020832f2a49554e01382daa7b310049ec52eda5da1a8a15fc833057e1a8aa7dc58104b653ec0e755518b06479e12d91e6857f1f2480282bf073646daaa5c5f12a9520d641a86a6aa9f1b5499a5135a26a1a9243fc4970d4a21fc47e554d801604eaaa5c1d90c3d552600d8567041a40d406680b8aa2b54543c0878721262aaaaa3c4f10cee54f2aa2c167024a40d2a3bc56728ed550e1c482611f8d550601f81a30242081c0a8553f864e19dc34b53cb841e4f2aa9ec4f101a240daa9dc581281d54e62f8945f2a6f4e7c45555358ace17e4111862caa670d44a125531a3961882753c83313ca1a941d387731d4d0b9619082e4a5f74beca2f552d920254b2a97c7910c7d54b631f87910d7554ae10695298bfe18caa93c677206d54961ff82daa2a345448db5523875254865508852aa3f075c2a2551d89ee118c1d394a310a121c686188710f89546e090820502a154660908207274d545e2ff81caaa2b159c106945aa9d71814a75551386ce1ae2a88c2a105bd503e02e80e1007a503aa87c8c511e5516e318862f0b921252936c5ff28b53d0e2ff926c9e03027c02e80411e8d0f461c080dd09be0f42489c9131e02079c0fa8f429e03244c7808f0ca4c30b64930521580264852a86c3e107ca0b8aa6fc05d29bd3e0e0f681f91f054ae603192b8aa1717c40f186209fbb096c7e38f798036073a78bc0651fb93c4678b81f903ea3c4278bcf7903e63c5aa84c519066e0f5278cc19b1e31541e96e858c8327018c12f85d9023e064c0bb55058ae64dca95dc1ad0b02017407592baaa070f9c1f181ccaa0315bc79a54ff81b209547ee54fd91b60732a7dc01b01b153e61978090a9ef048410380470802055a8a6c05d01d24532a7ac25b01bd516e04f91010412516aa79c84b116953c62c0825101b953be00b802b05b553b62c080dea9d704840e754e98e7240f28f8c98723e1539e3a68173087153963a58690a9c7408c1e654e188020b72a6fc0eb203140ae222902aa3fb00e48fe51d18aea474285ac1d3216949260ec9248a1df15c4877523b86ea48ea0dfc1e3037d4d2638e9348a59f015c96751818afe4602855c6d521553fde29f8ff6a98f00cca634a3b8aca28ea0e1c5f10385537638f8752868300c41a041a1807e068208ec3df023924ce3718932a16f038c85b54db899a52baa16c0f9285918d62ba8634a34f03848d353858ace4e129abc4d326ad093e2c1824ea4671804919510f8b06443aa6cc249229d535e2c0826109d6037a94ac567252951e62b394788b4303b42d054938956524aa5dc4ad29754f0622a93c0a69b1cd49a651098d364422a6ac9010d753d067a082dca9a7150434c54d182063c8291bc209246d533e36a86b8a99b0ccc04c52c3807e4b0a7fbc1031fed0ff60d283fca99707f41238a4d09b60a62846d08d0d9153261238507053550960239424801b1ffc00654c787be0f64a61c181026946268c48346a85f50bc3f351018412440293bc7c924ed52d61ed83dd068d52ce1ee83d900720af2a54c56d0a6e501a9c3c563270d526e100846d048e071aa4cc2490c0a08040e4514d807e45329c7c579281142be07690af271e1682a4bc66d22d218eaa4ac36d202d51be93f8096a46b068c91a5411a8be243ca3f509780ba03a484b501d91563f64456900320394d2e0e4855301b14c7e29d946e9d33013474c52f5828200b294dc53b0b3545b6291916ca4730d9c59e517581ca4dc2845c20511e9417e0c0905d83a648e27efd41113053bfe3278f0e9d0b15bc369858c9acf1b9c7ef4ab7854a1f0a559c60522e92abe2b892f525dd2aae2b3931e954f15c49774a998af21672537c05d01d64dc252fc4a52411293609081c6947703ec2ce4a218bb218ea503c75d0efd27c6050809d13af3a146b349a18e76052c93e421b828a086a4bfc2f10d5e0b3a49ec73b029624f24bac71f12c711343a9401180222882011c44f27ad0046011847b12c629bc5578011128241c44058a07292a530a405c44d2149004605080111566008c23d90311016297a4b1c02308f6258ca4c908a92c70044559802308f602848188a5f08fa293423f89d72696268454c8279088e52545038963156e134c555839f09fe220c85c94b312e9258e05080111566008c23d903114be1eb43d58a6f15322abc555847f098e11f44f8844913ae288452689292696525482d89a1140e09e41cf84fe90c7221c83890a48047218c4b18a6f12fe297c51d802290c7218c8458a2090c7258c537839710c628ee443907113e32abc22490a492c7004455987ad12c6147c82e496380222acc3d68ab71476297c26987b1101625d449f887126ae258c1458291296a27c251dc0a1093e40c2011c4c7153228ec01184fa94770044559827713ae12ec510497f80222acca548a2090c702840088ab32062297c263802309f1202e0088ab30f5a) (q (ReplayFast.packedGroup 6 0x4e1c6f95277a4ee46daa1bd437236d5bae50b82b914455ba601d81e907de04d2b73c3ef05815b96b728e7d00763a7ab72c039006e3c6a8e7d1cf2c9155ce1a7957290b321640de56e3867240e2b70c34f079d5b7e2c092b8aaf30ce4abc52bb81d60ce42a092bb01315b76020969eadb7150434b56d986724abab6bc1db1eb15b562b9913ea70f14f49c34f0d8e9a1792783cf0703c207e47864fe581561e367f291b68f0b1e143c64b2b96562ccab2fc74b0e021c34b2f56d38572418ab68c1ef1e6d49f6b4c8ea088db01349154329a4fa0b6a18ec329063a10e2123c24708da5862859c23521664c2ab67c27902695b369b082ff08715b1e21096c6ad971bb4a68454388c6150ab64c5b3238d5b1e20f8394ad8b147c3de45438a86217225cc03f0346559c00d815509720542b61c2130a260a7ab60c66d0d2d5afe9d596b6ad7b08d498552358a8248d2b5dc401284a009c0d1814ea883510406256b9ad3e408c1ea56b788725a4c1e996b589c21b32a21c54128855ace7ea8344ad5f197cb57569386fe5a4ab09c3e72c255ac61a5969aad5f1baca6956ad840e4492b55c5031ccd5aa628a87bcad4f145427a56a59fc65a8e1af966aad4314541ea4fe98a823fa2b4fc3e107ca0b6ab4ec58104b60362b4dc51527d95a663a58696ad2f14f49f154f98a2a53e2b4ad425003a5872b49c38308715a4607986ed0afa276ab47cfe30d5e18d2b46c53b2c555a2e07993fead130c941e756878bd618c2b41d4e52d054a6e2be929aad0b0c9434c568385c2580e1f09602ad03029c43d88ad0fbe3f642b888cd222609bc2c544c38a2a130ab3fcff10fbd59ae375966aacfb1bac34853f3aa0a4fcc037567b84be59de3d09676acf30d2cb355677a0461eeab3ac0652a4d59ce0f0966eace31bac34c566f88c659b61a3800b037959ae28a83ccacd33f342ad8677204617648ec565582ce06ba8b9d65522e5599e0fc81e11ec54fb619686eb07a9146607794f107020944af1930300ca160428c532b889a4fb228cd31723e21464995543b86be50eab32c6e1079d368e6d08da30871598e1a583ccacc308c49b1565f8cd61a5293ec73924f944ee026913aacbb1d247e6565b8be22562b2cc231037954dea9b8e84acaf13bc24b54fd802653f204dc19b013559561e7851306b5594e0f980aa919b43ac466922c87970d7c1e554e186965382b28c8ad1542592ab1fc5132c7d593e3a487baac9b15c4a83564b8da61a92b24c6d30d45591e2bb8375203559163b987bca037406c053564391b6431c3dc56418ac63282b1fc34b07a958f6b1c87310d3158ee334873505b958e634c86970cae19aab1bc46323f70784a5191faac6b1bacb19c1052385030e1af8231018516762a885490b3958c63338718ac5f17342f4562d8ee618ac849c5c921251d0e3a187450d6958ae3748698aa331004a8c56298a0a589e3d287ba8cab0aa432a4407880e173439e56258da615bca8354d7a9ae441a8f9c30723e546061289180ac47118ca5141a780ba03a40d390fc9fbb18147ee5621841223d2b0fc5411fc158760d190d2a39347243de561b8f221edab0cc2032a2d127e24f88daac2f067c10a862f053252ec0a955d9833e172caec5155808e4552b0ac525055a00b2b09c3e102a958462ec93b0a74317649d0560f8e6219aab06c797277a1922aaec66d2aba029ab05c3fb08b958262b786b8a7b3068c9ec5607834652122fbc119022e17dab02c65f27a55576aae87e6ac07114421c56018db24b72affc5412bfb0ccc9e955fb8ba6178a7f0c0411fc157e632f8698a5bb4b749d75427808a509a9a5c041212d42de9a590b6abef17e448b55f588c64d72af9c19f2be308440a755ef8b02094406f55ed8b9a101c0aa55eb842202da9a5c00f0026038c12281ff269557a60719302852b036400d814f08a20a52af3c3ff02a5509e1a89426abcb17c4aa755e38e9a1d2431e518f86ce463aaf0c211053d577e98b92b922a5577601e8541212d576e47d8195013105960b284faabb308540a84cf3871233ca4e1c51709e9229e45389c2a5f34be42c65381848a4e02aebc9a1081a1cd431754f98f161ef20d3c041034e53e2aeac3270a82539c2f351e381d201740d491e2a307075c0c083ef2305437e15090deaba71b548c355d183d204daae7d1930cea1b22ae6c21d080254cc01393a6ab9715cc43355c988020874022815302ae05e40138073060e54caae3c77d2a9d56f62e295bca7b3172c9ec55c5a122468aae1c2e50d21229e2e993728bef17dc45341c183ca0702ae0c76d08ed56fe2479062ab7b048c91955a59b225692965d2cb057956ee36c9416ab730c1ca18559b8db2566c45655b786ce5472adac30705c156ce88491a3212256c630095af8bae47625ffc46303ae2ffaad6c7870c5556a6ad491a2ab57169c8bb557f808a55faad4c5670bf247642eb94658f021e1ca3255a78b9656962b3821f0c65568e27b9186a4d7081493555a192ea567e4778924ab3b160480c559b9542432aaccc5410d294b0e070805d2585565e2578cccab2b12d417050d38082150486955938b0655daac8c5f1273d4a5e2179296ab1f137c2578520ab1b1504ac5c33323351e6e01e80e100ba1e6aac4c5f12315561e245906290db21b40de5585a0ce0c62ac1c3e107ca0b82ac0c5e10c55) (ReplayFast.packedGroup 6 0xd3c6b9882f806a01441528da71b563ddc7bf83ef03ee1df4b2588f311ee23e480687bf105e44cc81591b69ae7159c1a7803500a2460c05c8d7300264ac28c1c34f006a014478fc20d1ae73ddc2d48f3e84b3247c3a7411da7e603ac08e85371c6610cc12c93f301d6047429b8d731cb619140f586d32af135ce0728ab781d615cc9288581114a1814b78411d81d610cc9f9924d04b2460c71986d30ae601444c188ad116622ac45789051fe21f5c3a194a92a0a19bc6b9803500de05fc7999539023a2ada6b9caa11e3e35cc95e85ed1e1d460e07586d30ae640d49378e5b230607ac1a786eb17c949be36990350ae603ac937820b1cb65bbc32292eaa4df1b4c81a857301d6460a2c4c6d30b11460e3698e5b1caa1626322877d2ca2162281ac05113064ba49154259a49a4fcc21980e501d64e148c185371c9638cc29b86d30ace5bb405c8d151a2249bc00985ff206a073412c91ad0e1e5452b76c20d24df00ec2b98e551c7616a402585290b0249bca1b53ed95e217ac8188630a30710cc2b393f323064cee74288ad15424af499d964aa30710cc9f9924d27da03949c280eb041a3a1445690031c9638ec8c18e54a7db10cc9f9924d27da5bb2b7cc65f2cf95bb607285670da63a1445688ab15423fc4a54866d2dda02e4017964928625bde32f83072cf95bb674288ad200603949c2820d1e363c248c18f2aa7db5bb49f9524d88660d34022832d2d3e49340728dad27d95a6e3be964aa49b03acb4d8e3327e614dcb4d843301ca24442b3854b0a8e4b1c2b986d31d0a22ac7f895050ba63ccca9c924d1e115a6e21980e51222159c2a58547258e0d349f980eb27e25a6cb78ce5b041639543be964b04b653ec47980dd08be403486d569bad3608a2b77ce5b2b2238ea9f8c0510a6e4fc2815c115057a40ac24b45a9854a16a29f9c38108660d34022832d2d3e03946f793edadbe0cb49f6524d8416096c92694fa88674fcc2198eb6abaf1154aeb4f9784b618fa219d3f301d639649f98f311f2e4fccb7896ef0a6a014419685730d5603ac4c587df1fe237bc37586971d4219b421984210a6606bc2e985e6adeb175c2e856f3865a59c2b78d3f31e624b94b77d3f31ef94fb637593ed079e0df481152e18c0a096c97053f3adde4fcc0758e1aa7e75bc4b77853727e639f2b78d6ef1d2d3c3e36996490d4a1d6c3928f0eaddf3e5cb7796c12de14dde3229376ade303ac719898b10f622b40f3832d1d0a14d436986eb1f2a1a62b77c0eb2d82390ab76c05127e15b0629b969180625892afcc11723f956263cf8718917322e42dc55798a2a1bac61187bd09763332919c6eb0f7944e693292330f093de612d82a5236e0d1c1af845f1ef2037a1c0cdef07013e5eb7280eb22723e5c7be8e970da614dc96e4f9781d65b947cb9138a9bf14dc9724f97adca3e5c9f98f312c4a39f29f9c05125ca3adc9f8c6d324564ba4a0e4f978a6e3e5a89cc5731cb2390c7198e1b0da6262c0f392dd0fce3c9c4328535120a1dcc32f86eb0f6644e434745a9822e118c3e18845262104762d4811d117a17529c3c60504b6072295dc7bf0fa648aa006c00d2dd14ae612d94eaa4830484ab242c18d4e0b042429310a307118c98843818702460cb458f7ca30749047c680f30afa4ae48c18e9ea5735a447c7857d01e603ac725931d0fbe572c2f585f125723d22920d68b2481494672d92511ca94ae612d88f529f618fc10390c6a48315cc92080eb1cb200d40288deb0ae63adc05387df1fe2572c2f592b91f6217c47ae858103261bac12d863b0c7e174c3d293730a660c9429a96c0a57303ac72c8eb7006a029c3f187d70fbe3fc402885cb257214d49f952b98b9603ac72c8ff1006a15cc933c0510dd6178c2f485d302f214cc036866d060e1a5a928d5591c7549060728043109a55cc7d88fa9211655647ae438187023da47be8f1301e615f4b488f7f2482460c74b5241a2b21f9c3ef87c92b9655ac2f88a6f01b90e06b458380a3071594319c53b0dda166a1c0c57301d63e347988e5900a23e5c07286331f620e04a538f5d1957082c45243818c663ec407280eb1cb2060401d8ded1bd637a404f8fa907de1df492096e92306044c7ae858125722294b4e825b0c0a499c03280dd039e02d41c088db08722e6c22a8caa8c6703940758e59030200ec6f68de90ace4e147d481e907de4904b749183027a044c7ae85b30bfe08343199251206949061f782a5007620043fc90050f921efc16082bd236e0d1c08c81150cc2198c184831106e64fc27cbcf3101d639640c080511f1a00ec75b81e713161f7c3f195cb0fae46e42f5806d1f2e044c00581171eba490493852778dd657e27fbc44d06293fa63be86249fcb1cd42084a6f84b63cfa1d8c121210d03ae7f48b39076236b407595791a7903ae1d88dc100ba03ac01c85812d3a537c6cb835f03aa3f921d8ca6f076237ec95d4bfb87de118c5fd43b1a576027c02e8dbd01d615cc1d8803f1e8e3d342a894df06be0a947fb8d39109a02e46f982052b1236527fbc35f1b7a00e493b43b187c20174075809f1b7a35fc7fb8deb270e34e401e8f471e9a1b4c2a880bb233e0d3c1d88ddd07de294a9c3c05d01d64c0c2c08da929be262c3c6c35f0f193fde6bf8dbd00ba4e1c69c803d1fed4e1e2d0835f01d646dc3e487e722b2))))) (q (q (q (ReplayFast.packedGroup 6 0x18844d995b91b3a341c29b8aa6936737cc55389b30a6e341a4d9c2051afe1914a7f8fe71a2118860428d3900f61c4438480f71b2a56e40e8820504161e3c6f98d7f0c8a232441183e129fe377413e877d1fd204c45a5461f854a00ecb7340859a7201ecaac8d9480f715c403d80851a8207642f896510c8a22ac464941f0c42472c6a24085884e10ac0d88263046a15c404281171be617c48e9930a810b027411a85710e221c241f283e307c20f9c30f80f7007a25445848b07005a012c06287ed13623624ab9878f010a378a4d8c5712559187e30f8d891362341230fc2350ae2010c4d98d1b0c8a07642f896511046232413e861f02f216ccb0949b39be626c62b8823522264ab43f64085890a2c4203dc427085606c4131808500f50cde1a68045066d021611a808504460d3c94a8bb303a635fa042c567046a0f8c04280f7109a2c2448884631b7247446bc40858ae202142318ddc810b08d41f18b09010a343488987ed0ea226c45da81d3225235e24d8c1d1043e06f408b8d78810b075c5da80ad187901ee213842b0362098c11a858507c601ec69996c108c60424584407b884e10ac0d88263046a15c42c283e300f602140848cff1612444c0da9194810b074c0428d2480f72b3c213842b0362098c11a858513622b9c4d9810900f62ee45d983c5177a161c5dd4acf884e10ac0d88263046a161420e82211a4a48ec0848cff035e0604567523b8442349411a96dd1b4634b491d888d1a895b761a58d2d23a30a9401d91d0ad8306c41f18d3308c6075c5da8085044959467ec8fd7216556e63029502a9ff0f8c1f38231046a50946ca52e5a9fe03128bcc57f22f1368e19596dc867f36a419f8dcd01d6368cab28d111a724b946bf55658a6e34426d1c33f1b9a03ac1f18da31e86344469c8d950bf2075488f87df1fe203ac6888585070215b402885370a5a4c846fd4da38b0a04746f980eb07c619146888d391bf64c7495c87e51b2a4024a8587730efa37743728515228d0cfe6e683e301ca368c9b8800f067e53ec6bf87110e122134ab9878f1bba5594abcc4631b2955961f18b570efa37ca19fc33f1b994aee2318b42867f03ac215841d025606bc0728da326e2012c1c283e329f634441f1803303022b6456a8d95022e14dc19f92ba9b4703941f194fb2aca08c42c283810b0a55e42148427083a10ac6d1856d0a6e594402195b8aca355e402880e501d6107421583e3035e362c0c0922b15b21f5423187511bce47749c29650aacb039407585850852109c20e842b07c655e4b608da30ada14dc028858101b2003cadc81af2aca362c0c0922b15b21f540dc886aab730394213841d085210ac6d1884d2ae638342f895b8ad8316141c0565187023832ab2d57901d6107421581af159e0604ab255b98852109c20e842b0702379ca8f8da2aaf303ac1c08d1eaacb0e046c5494f806e253aaacc20d258d02162e58084a9f71814a7d54ff8462509630281cea7e7083c9634085807e068cb09407b80f602147a352eb8e52281a924c11724914b1e2ff9502a563088c2b3949ca4df3f4cb244ecd8f4a3b32237c12108de55927f4c1f11fd1499e1af86baa4a307ac75c51e98572592255bc11323d1162629a9276823b162455b811d00860394ab9884d07023dfc928969b1eed4946072884d1efe23ccac8908b1e7d2ade0758381156e390a926d64b106622cc4c14ab78702162429b96911d2d16261c08f7c8867564445543818b1204741c0843300860394ab9884d156d460e0758e5aa28744b405448f98cbe59222c4c589070203ac70d84331cb61914a3f887b115a507a2c4c433070204742b980eb0b1223e429a8e1b1c96344401c85cb014e1f9c41996492c96197c3b981930dd61ef42848ecc91f303ac3698e1b2a0e00e4725458991f203ac72a832d01d6162429a8e1b03da02a43f388331e1f49dcb24458981d6386c36981ed0152243ca0e4433870203ac72c43818866047402180e52ae621342b983810a6e3c3c2c485371d0a22ac7f894a90cda00d43699431060e5be470145899f1e16247c54f0f81ca213402185372ae615cc15892c7040a1b4c74288ab1fe252a43378f0f1f5654e47ab4f0f8ae61b4c74288b3120a1d0c456858920062a847af92bd0be63c3a1c0c433023a010c0729573109a15cc7d88fa90702556496382051eb938de2778e369e1f52d478751338cbe380e3698fde886710ccb608e02a05707547af4f1fa8463a2a701c5371d0a22ac7f89505115a15cc43585a7295219bc3368aa10da634dc69d86a31e1e197c01a95b92cf935ce8a186968867047421983811d6e23e40188573014e1f7c4338fb10be2508c7ae48f9844210041a580470b960cb40ab8027284910ce1c08fa9023a0e5c1588d73086623e41a087e7106614d47d8877d0d4e197cb7944339f5215cc75e955908663a326b9c2b11f5215cc1cb8eb7006223e41a085350fbe1f8c7f887d70b96499a47cc0510ae600c41a087e70fbe1f8c3e48ff10fae52d4a03806f0e8a19c40bf8e0306e611841a248f781ca20be02195728867160412d8605219253aa19bc32d2d3d047608e80eb1c864fcc08e924d08663c4c7b4803500a203942b988f71b5a36a447c882f1efe529c79f820b0dd6145405e80b707aa151c007833729fd23e62b393851e3e02f247bcf6901ca) (q (ReplayFast.packedGroup 6 0x561ab8ec45329715c6e1f08453087113f6280841309f957460c095d0ae332fe41cd8c2ea0c31c8c83093b698cb13242638c64ae2f03849f24ffb806a0c3c7fd4f2d83de079c79652eb890a4baa589d28116250e061328380aceb0c84b3a44078cd2101aaf6c0472bd9585e2e59616aa4f0c84a93558f850a563a855c577215530f610b8c3ca527048494943f78e5e0fdab8ac56327c5276e2bc89daabef094cafb5549801e552278cc0e91e31530622694c09b6301ec6d84edf8aea3b7a96fc58525bd0ade01d82b6a4d30284934544983d25122a0cd583283149e60099278ae2715e484c55e18a3e067caf057118bf24d6ab87c0570f4215fc0acc6cd0d920d7c3368158ae1b03f49ff570b813246ec91082cd029d5c262c180e301b6093c8f8520f8a3a483ab04c6d32c1140862bf9020ae0f2acc7ab57058a3e1ee2b81c0f503525c062a094cca16722b485988aa9d07408c74156ff8b1a4ba491652338ee6147c9195689842247929b8d37100c60e1437083d12d115bf6456860f283d5a060189680a24f4dc406d9126a63315b429b9318adf73fbcb7cd0a921795bce1b69200ade315ec84c531f8ac64c7a6dbcdb70fe15bbe080853f27f946ee00991baaddb429c9ee56e7a6fe1f7aa06c54b0a8e4eeca0693dcab2b565416f56dd8026006c04a4015803a005404a56c1a5c60e32b28c4dd09d20a72b26c0571cd911be304846eac27038442655f381c250aaaf8c1ff245156e63719464aaf34d8cab9c45f26b9558e1b2901aaac303bc08e43499faa0d22859c7511fb242caa7fc05d2d3953f6b4e825b29f60194aab80dca9db1b5476054c98f2641f49db54658bf247643d085d728ca1ecaa40c6d928bb517c9e7c8ad27732a847604b2197a602b4590533d84165162996c05d29d94c2e11a92b290c30fcc430831887ef110409883f6a5f71d14327932ca5cb011c20082e282d3059c0b480d89d133acc73d81df1d114b8e80c84e901b14b6629b856d26452a662b28a98a50303e49c2416f8b5e05bc0944b1f808a4cf2589c20d0bfe159c70e80f90c625324a7e485d963e2c5c1ce8b129097205c425885ca3a701ec6f54da1a5c652a25a0cd5d23a62d043698dfa968315c41f393b9168222b41ba908712763682843c87b0ae202a40e89086a47708c448d51d3a35e01ea8cac215033e46528e8c3e107ce423a8e5d3e10dae22b4a839003238b00147fc5007807e401a8cac5cb02a52cee30283e307ce2cea8bdc66d2301442e1f083e7008657c2877c8b32839432e03d90c587c20f9c02195f2a06b0f941f0804705c1378e0d485e89b93080c9634da38be2472c3114d8d8b6635ae0d4917a9a9b2ce403d4d1f87c60f84289834b097930f61f183e1069e30f2683c5671a99070e08b81c299ff0fbc2318d6e987b144c25e4b3b8492073a445d12107491e36187836718a501ee03d83e507c21b643c68c3d1b7a010444587e710660cccab0488b967630f43c68dbd1e02155c6d4888b01524e340e895031b2930f64458c3d115a21ec8758d10987b01ec36c8c3c8f1b01ec36c888b267e21ec456878d187b55949d7478d80f6222c99f87e710661b64865888b00f62cec6d4878d00ba160406f825b1b2a07548ff8dfa8f1b222c3c6933e9117222c69c4b3b9aba01ec1b28b3a97ff22b4455887b1fb243ba5a0d3410002593259dc58500f60e5c445810d0852109c1c583e116762c8c1ac847b06ae0ac48318b4096e70d9c5b94087810e01f40164bb98b063f1c88580dc976b3f0c34b4b7386ca35aa5adca5308fa298a445cda900f60e5c4458b5b16e636f45da856d1bba357436c84f706ca53fca404b4d80ae2d325dac03d07ca0f841a890c496e700f404e841d07c60f8402e80e11e9a3d1c9f280bb0aa225844ae91052b1e259423e8dbd28ba37725adc2b1111600f403d83971b521b642b68b5b1aba01740708f4d27ca02ec1aa820b0446365497d8df296b70a941b294ff00ae4712445cd11111636f444593cf159e01ea5a6c6d906ca4d025a5c48918d92c4601a94309117027403d83970b0a0f941f0804516b62dcc7a3888b021e03345a682e30cbe2d2c94a8b10969b0e5c213841d0a420f8c1f380ad038e36a46ee8d9509ee2ffa445c07b072e109c20e8b5b0a421c4438483e31b52377427b8b4d11161e3caac957896e701ec5ad8551003e55945b98bb5177235746888c0f8ae240749a14bb980f6161480c8da91bba0d7c36c9562976b155c1cb8427083a148405695031b5236546ee81d709ee271a5b9c09d008a0f941f3802d2aca01ec1f082e305b61a2434586d9150d2d6e02283e107ca0d44171865f28f22c425a5c07b2aca36a46888d7f0db240d2588c07b1b5237cc2b6864528252c267ea91b6959f0c3c5674b078a6e40d2573c30f006a2b3e36c9430936714dc915426b84d609bc1338c0e84d72e9c1358b7291170f8c1f08b45169a12145ad433f9a3e0c3c6e44085a5b2210203dcdcd067e36a46ae808500f60754310c2351115021603d8057010a1884411c0310a6e5a02310c6211a0d021602b807b0ae202143ef8fd929fe0312310c57107c60f9cadc81d101521f7c7ec80c504624a040e74085810a56e40e880a8810b4cfc6c68da3069643dc6c9407b810a15c403d80571fb20f8c1f392e480f701ec6ca4085810a34e403d88231156) (ReplayFast.packedGroup 6 0x1c043a485b092cf086c22a851f12cd25ee1d68f1686fb1bac1be465b83da078479f44f1a3ca02dc0a4944a892b0aac16f437d8cb613c439c84950e161d241be85b18f1e1eca1bec4550cb613c4a748739081a125421a814106fa074410d89a118263fb498993ab0a3e1554930807f0a76019c69a8de103da36b22aac5490aae18b224ac3e108aa196c27894e90cce1ce42aa8495081a050410d81d11342177c31785b128a1155622a865b09e21ce4206814129d20b642aa837d03a2086c46d897b011a27c4216975f017e03942a4806724c127c610d865b08aa13c4a748739081a25ec04682930bbe236c2aa814103a2505416c837d2c065db405f80e50a8e152cbb4863a92f705040e888db033e5daa32dc55503a2236c4d0845507c20f1c196971d289640f40a487010c5e02dcbaf832489e31a44a72855506fa074410d88db08aa5d8c1e78293011a06bc29d814912f613c405f80e50a8e15242a68de52eca019c36692f50cb619e2278c14103a211541f089d7021229340e684f10aae37924bdc4550aaa07444d083e10c5e1cd4a5c8f410556408a2aac51f0aa925ae0cf8955a10a255478381f52dad25568428e888aab0f040e8821b11b6268422a85550a9625540e68141289641fc0d791e50a7a18bc2b449558aaa15342a4854707860ef41e0837d03a211541f0895513ae4794a2594e9207a539438286911bca5adc33c49558aaa15242a383c3075a0ef41e0837d03a2086c4d084550c5e575ca5c814905ae0b2497a807f0d223794b41806709be03722aac3c103a215544aa897112d6275a4b8d1e5204a512a4b5c55503a22684317495583a22684a94821b08aa25544b3c541035d25560e888db08aa0f840a090252ebe34ac60a96028aab074446d873520fe05042aa8f43039a18243c7455583a20f0422a94b923ca0b2416b907f0e6a0f0c1de837d13420f844eb94e50c5a4c4c2ab84950cba3794811437d8aba153c050809d03a22684316851f13ad086e4d0837d0a9e157410d85550526255431689f092ab15541e0837d043626e22aac37d1342153c10d855d014202742aa8967129625ac4aa859b12f618b44b886190b0e3d8c7d481e11d7925561e18954a5a70ba49954f1795d22bdc5768afd1b4b0ba46d24ea18e961a5260bc6790d290df6375837c982b29340e682891e2e5da2609c84d07824a521bec37d0e721c041f086990a120c921bec455081a067c22a903d06fa0cb434c869705ae5d8c1e7437d88aa40f4196837d076e268423893131fda5a6422a840d207a0f8434c86970cce125431685491bca5d943668ea093d3304c60b861718290df622a903d065a5a6422a840d08e240f41cb83e120460aac969976f06fa019497a916d13be272c4df89b70f3e278c4ea89e90d624ed2bb7c455081a068c22a840d028211c4969903d02920f84811976f2ee20b5cb3850679016419c7fb577185560f3c16f82ff129a5d22bb7c47108aa103481e86971bca15442a49099163e0422969c455207a0f8481182ab081a05040a4847111b65dac1e0941505be4b4cbb68b1f0a92379434b52d381ee4b4abb6c10913ae01940e685572e915dae8f292d29e2f154c78b5415a82a4b4e96989d6aed3137cbb057678b621dc438c57658e921384b01576389ba1d2c1809602aec34b4c131575f89be141c52689d6aebb0a3c0a281aeaeb71c040cf840caeab05141175085aeaa421473a81e51d0142160ee9084aeab07cc7834707881a1c1c0944de585fa3792547c61d0c362a3a6f2c30325e936d630e861b16bd351e7fb871d1a8d236e22a84db2eaa148486388db0dd61eca6d2c7212655351e833874e9a871134b9c4d35823a351a695cda51a56350c0f88d349b4b36946f281ed1b6936960f781f91b495d56144828f2eaa136cbad9125205d5d6e2a9972d8aae5cb2bacc4db23594f6e03293daaeaf1da442b575588aa136c206870323595d4eba88af90c2e2bdaba8caff16c218645b3574fae9a3e843698f9cae9b1b6436a8fb2ae972f845f4861717bd5d2693094e8a5eb052497a42f385ee0bcaa26c45b27ea022ca26570b8ec242e41b3935ea0a31f8c3eb87df1fb24142957d37f0fa546ee0d492ae8ad702648dd856b2e151b0e361838cae8f1a742b0527ba9f649ec06e574591f65c8aba1c87b28fd5d062b29712ae7f15f484c572d8a965cb29cccfd910ce03142f59398ae7b15e4a01415980ae15d40ac54878ae240749ce49b18ae208d406289b10fd945fe01e80e1017505a62c1805d01b6024c04a92e302d2521a4acc56d0be225648bf48118dba13d42f3953f10215cee166971c85e70bcc01657398d62135c3a9907d0f315cde17a8392ae6b1cec171526fa4de02a2b99c7a509d218fa989c54d26254b2e01a885310aa20b43eb92caae6300d4036572f8ea2400cb3749439f16118c7a4490b95421a9a3cac4631e7d1c3e381870f0cd51b6e35887950db6242c4a149098d5e1b6c48488ed20e219cc3798752ae5b40bc8d681210c1249a2b95c42d083e0cf2425c84b11f9234642588d0a58b1814992926b04ba4cf496257298c0a4326a7596ad21912d1e1f78b46a39f473ca0f531980a24c6290dd37f0ab6486ab93c5790b2d3fd60af8ff4ae4b015ca53572381320254030927eae4308c48ee53b58b0e202c9da86daa7674ecc861571f8572))) (q (ReplayFast.packedGroup 6 0x1fc39a934d29720ac43c787b10eae1824164822917e2307c60e8c1b17961e4c174844d073652444a0422980fe1cd49a6845529721e3c3ab87b107c20b142188f55056213c426f84c505fe5d9410d88db04520b243048967062f30cc5fa8c2d17a21e4c35882e90736250436d884f10721614060831700d2043a4b3c7210e9e247449290b910761e4c5fc8bd52e320ba47fb4609a69a1154a5c80452e76259a164cc0d18121e5c4a0907126d6202c60282d3178d08a622a94b9269a011405b973b15fa1c845768b0115f6350c574407f80fe068c03f814908aa26844a583e1058a10c47aa822909e25d9410d88db05920cf416680bf0aca2f6c3d9868d0c110b261f082c508623d5403f81490256252c11484f109be5d9446d82c90c7a08a42ef89a12d1a18246008c091806302c602818f21024daa304c60913d225c43ca877d08c6309c3228f5c92e33ea429b8e548c133d7c2318faa872b16c49b542c988aa4aac4b3407f88aa252c1f082c508623d54114860909e20bfca2581af072a15244b88045013a01fc046802d059202da4b8d44b0c120e5422a81af00d2103439c87050e3601141588971016e0b344bdd3d3182d25c605893f517822f9c3a7844d124a20ec18c82e917ad0e5622a81af00d2103438d944b008a0ac404e89bd017e02e41648077072a26fc4f189b705d21d3c226958484530514114494b858a137c10d88db1296152c0e581cf08e205144b88739289626d41ac897a936b02d44bdc3332429252e16284df11b626844a5828f269a11c40a289710e72512c020897b2eaa26f42a0897b136a3efc90a9424937b0b349fa80ba936b5b74a12497b8bfe18aa4a5c8db058a137c9b147678e9e16c683e879289e3074416284df05fe5d9410d88db134213c42d88a4d0ece275c31793131fda1ec43668359129625ec4da89451d0e07b479d49b59d2207b47a2497b83ae078474989451d39252e7cc89451eb63dec0ea8eb4928b1b541b38c9c8ecf07444d0876711b60b1426f85b1149a13c40e8862f127f24fc4a58f7f03ae3d7a49fcfab1eae07647bb4767858a137c0e8976513421d9c7f691068ecf074422a94b9058a137c2d881492eca1d9c16689668ecf5d9417f82c509be16c40e887b1127e1cd43c7876722fa05244a2896786fa02fa4a5c1f103ca3cfa4a2c21b09e21ec422a82c525561a64046853b0d22043c4988678927f074422a94b9013a052481280b70a8e1524955973b0592037434c92f500fe019a2d8c4f1058a137cbb288db08aa512c0d7804103a2575c82185b100ee0744aeb944b26c60df43048955017e0b2401688c18aa2155c31f45b1a89611540d7804103a2575c9b1837d01722552278c50b05890ee60e88db52ea10df62a3854b0c7d0b1622a821b05890bfe10d845509ba0b16290975b2c0508961c592570719086e16285b10c1215242a7845505fe5d2410d8225289605246f282f32cf9089610d82c50b62182417f85490a9e0aac28f83948437086c2ef88db044a16c4304837d06b626f21cac45525ea00b4a258041035d0df616285490a9e11542d8860905fe5d242a383e101d60df480c8293078e0f240d790e725ea408c17e869086fb0b142a4854f08aa16c430482ff2e920ee41d997630d210bfe10d85df058a152c2a382ff00ca5d9431c42ff858a15342a3837d09ba0ee417f870727560e521bec225118224fc15884f106fa0e5c4d08f16927f0b142a5821b0bbe151c46d82250b62182449f835b0c7524fe10d82c50bbe152c2a380cd0c752306278845507c253a481e870120460c0cb3e470789ba0bfcb0144f184360b1411289a1078e0ef4278832d297618bc29d85688c1311540a0870686b70a24bb442c5858a086c2ef8455207a1c041f090230a1253a44b382250c120df4192967d209a37941ad89ba858b0ac4112837d072e268446082c5065a24fa162c94b12ce067c46d8141044a5da404f894508aa0f8497a9749058a0aac81186eb29c9252e4a289670436177c46082b1028208941be839713420cb449f894b136a4bd415589bc92970edc1dc97630d22252c9304945865a0ac4112837d072e26844a28921078225ea4a2c967033e05040a4822511b611549558945076e0ee417f96b92bc60354bb4494593420df411282b111b6259c0d1819f0436177c0a08609128a27340669768939b14ec0848065137b5d9431e4945872e3c5a49fc9b7139e24fc390976326560bac4ee493f937e26dc6d289ce9183259c112837d1342115460e88c10e5630a49558be6918308941be821b0bbe30844de97651866236c60489a1183a24fc26f8bbf121a23044a28792927f0df446d8225043630244de976518661d8461285df18420f6c4d08c1d0b461d1c4f189e1033e050409584552c061d2c3c98c2b127e250445b88df117e16f4327890d0c2e30a45df8c3125565d24169976901aa1ec406683ce937b0df446d8225043630244f189e1134230742ef8c21184a067c0a0812b05564bd40329769177e058c48688c1128a1e4c61987ad18621c9c30b924e936b27344f089b51b4a26f2112c5b104360a3c0a2822912e20894a258567011a24424b8c4552eb918264b88b1f0782512c0a480be8b63028446d845507c2259c0a08145149a3d0c0e6828909be5da42ab86090b62408c19280651bca5d24b3e45b18dd6) (q (ReplayFast.packedGroup 6 0x1c9c3038eb88e4f0bfc57c807e8c3b18748228e768c3b07ac0ec8e7483670bfc03f84ab095a0ee40d9428983be3a1a0d9c07f05120bfc0a0807d095212ac24c8eb9016e02f4009854b039a06ca303c03d016d0bfe22a8293035e01dc04093f5011201f417f807e881f50f450342ff8d321ebc34a874b095212ac24c84ad08f60f8457b850528de1254207871b05fe2f9c5ed876717d50bfe17f8607196a336466d875d0ec2134c4e446078e3e1d3c48f88d30e3e181c66587611961181e48e886f0e3e181c65b8cdd26ae3ccc0e98f7e8c0f247c469876126aa1d6465c42ff99aa33246598cd318b61c9c30e875d089a52820a0c08900fa01fc25484ab093212b422a89f1052605049fa82ff035d086e10d81ef03ea3c4a17fc0690d2a1a64bb187af05fe2f9c5f18bc117ae26d438f907685ff2bdc10dcf7f03ce3cca0a0c9f1014601fc22a814902821004303829301160f1c17f833d022215f410d90988c0f022403f89f108aa0f844a58089029201fc200814113e20a4c03e84a9095612642568455160a2bdcb2f962b080a028c255849907c20444086809f11b6293430384df13c12c165f38be317d22f6c5e0871f0d3e1d742268be50ea61ebc48e8beb2172134c3cb494b8a060f244ec493589be137406b4435865624d20d9cb2715d62c140d98f5e845311540d1894b081d022603f851500fe12a425584ad15ee01fc4f8829308aa02340d784050802022458a85df0a6a01f425484ab093212b459882290f5e10d429d8110886b050486780bf0a92086c6f2869084530a4c21a8141219e02341f087b30452165405f810f0a92152c2a680652ece0abc97a4b31895a1414bb284ef07d2580c68e8dc70f660c3c36892cb075127c603f84ad09560ee4254849908f62cc459b8b3513e21c943aa4b1580fe12b403e84a909562bdc7cf408988aa052404481ae961f159405f4b018a2e01fa57ec5712dfd2be625584ad07712bdeba58af915ee334257cc61d0c36331a303d24108de181a57bc619199527c659b8b27166a1c7450349d993b21a624f4c05d01bd278629283e12c06399c157802c93b33f2c347407d80fe12ac25684550c5e052c03e85fd8a2e06ba03ec07f095612b431793c10952010403e831f863e125203ec07f095612b431793c10082052c25485c30bc227842ae85570bfe17f4094807d13b1278603f84ab095a18bc2ee97650c62151c31c49d99d42506203ec04100fa48924e4d3bf0f2d26fe086807701bd16b60b781290b5a178a4a5c333126b24847f048dba0563dfa395d6d11e290ee61dc975289e3019406c43218b5a174217fc293217d086e2a7854905e501fe10d845500fe10b429082ff033e0c84a2542ff88aa086c03f842d0a420bfc0cf907e88d725f44ad839b12a50bfe22a821b00fe10b4290829311b61cac2358b5708aa086c03f842d0a420a4c46d8b5505fe115410d807f085a148414988db09e22c5243ac75909b25832278c455043601fc21685210526236c5a9821b08aa01fc216852104ca187418b860888d71cac22a821b00fe10b429082ff05120a4c278861d0e4e121c3ae8761126a24bc838886f08d621d410d845500fe10b4290828905262c3a235c4d108d521d630493d70826430c0d98b0289e3115410d807f085a14841498b6705fe1cac10d845500fe10b4290819f0436115403f842d0a420a4c132840d0e3618642788b688e57115410d807f085a148414989a116c2115410d807f085a148414789a10c5e0a4c5af82ff08aa086c03f842d0a420a3c14488db1342186c3958c4d19de13440d984870eba430c7ac8875149a24e4206871b0ec11cae17f861b08aa086c03f842d0a420a2446d89a10e3a1cac149894a92cf1364a57494b8c361c744b1891f11a62d443b0c487140d1cae61c8c7b09a206cc243875d2766281a17fc455043601fc2168521051e0a4c4d08af708aa086c03f842d0a420a3c17f829315f21dcc42782650c2e2bf4278c74f062f46d432442ff843601fc46d8455085a1484149828f13422bfc3d689bf13c10b268da864a80232764008802c858b27244e5802c845302341498595022101fe4a5807f045213c416284c508620bfcbb2821b11b6268422a83e112ce52e415887610de21cac7aa87b1059226fc4f48c2905a60c5a4f4c9a10de20b243958721183e30643c982d312822f2c838880a937f2bdc3908afc8ec3086c4b3907f129601fc11484f1058a137c218976511b60f843b08f550f6226fc0d181110a7627361be972681af017406b49bf937e2bc23b0c4f1058a252c03f82292eca236c17f8967098a086c6048be718661d8422a94b905625cec4e682930f620c5a395c71f0e5630724b3c21b00fe0d644b349e195e2273657e89bf8ece2c024dec3f9123926d65f48bdf17d62f6c5eb8be717821c9cb85891d12c5259e4d084f1129601fc1148bdf058a1314bb285bb109f1c843938c308db742e43c945bb97d22fac5f38f3d295d08a614794b680ff268403f856704524d34932422980fe182c27882c5098a0bfcbb2821b11b6268422a95d70c5e04ac426929529720a4c955973b05621ec41148bc71796259c5e84229845216ec3048c0918661d8418b4609889a4f5a2ddc91f116e16ea114cbf1183e307460d8c19089a1c7cb9c407f89e20b1426f84c505fe5d9446d89a108aa) (ReplayFast.packedGroup 6 0x25646c9433f87f201ec1d186590c220cfa32cc3e107ce401a308c07b0c2212fc3b9964b106622ccab2941c8c2336e41878d0c897f0f8c1f08517097d0fe603d83f90c22084488583a303360cfa308ce0d1eea35121fcc7110e1211ec3c7807b07c60f841fc86111a8219640e8926f0cbe40d46e2835d0572328c1488b248cb31c44384847b0f1e0e8c1ae8bd88c23084488583a3033637141878d1a87f31c44384847b0f1e01ec76088f31eea0fe403d821103fa564469343f997b20e8c862835c8747011c8e842d38152507c308939e836b1b7436883e307c206d46ec8dd30ade01ec1d18f991982145c6eb83f9097e1dcc16943f99f3201ec10b8201042634c46c78d7722b256443ef43a3836a1c44384847b07f219641d18dd70f1e1df443743a39ba601ec10c8358836b1b7436887110e120f846f5807b04ca06d4431847b07460ac432c835d043208443c7875510de236c3be87af050a36241f78c7718e221d461b486f8eaa244c643465987c60f8462b8c5508fa12144898c58874737ec0e8807b0cb20d9c69c847b0e221c2410c878f0eaa0e8c4298aa11d821a8c6e2865f0641196605487e71066279435286590751218e43183671bf5218e6ee886300f6099421484270a2e0e341f183e118ce314c6328c63087a12ec27d8c6b110e1ca442f83f290c701ec21484270562377410b838d06ae314a0dac1b507f30f8c1f089d32066244c1fc8485090e2f121fcc3e307c231b42478bc6836b0f8c1f081b507f231e46368bc70f5e1ec46418c7f190231f43ac8723276e186ca4f43f9836a01ec36e86d110c621bc1fc84cf09a60e8c4299003110a32143d78c90910b46dc831486f8f6224f21fcc1b50dba01ec43183e307c20fe422193b720c6247448f905710de316464384bf149921be36e86d10a2e1ebc6f3886f19262934630486fae1651d489083a287f332144378c8f0f5e24bc1fc8c9090df32143d88bd1191e4bac30d8c8c90c70f84637851710dd06d603d826507c60f840da886318d921be6f38429084e0f841b3838d18c5218e2638c7308920c6e43184fa836b13bc03d8265087a0c6c26384fb110e220c442885f20e221bc85c88d3276e06d43d589e0836b1b742148427083a10ac1f183e1097e379c2b78acf0c824bac9638bd31b2606d4aa74acf991e1d74a5e8a4d2186077c5e04a4d8e520fcc4f8c2b106a90c6e277807b04ca10a4213841d08560f8c1f08c57178e0c6c64084bf149a27c43204a4d89de0f8c03d826506360f8c1f084bf18fe418c158919d0ace0d724f8c3e30c3631f218dc43d0f56320c63f831b26a127863c98c9093a70f8c1f089d308fe2d2a4e9c3e307c22f1423e8bc69393183c4dcd5cb0fbd26d602b897b8aea0db4a34494b8c361dfa49ecc850f561c8c3b38c8892270f8c1f087af0f62324c6408c752992323a46dc3e307c231bc2428c78909f123c965475587c60f848ae865987c60f84240848b18d9182632f85bb8d4642a476d45af9faa4f522aed33f1b7912ae429840fa00646da1dcd1d3187a37721adc5752e490c860229582863f344469c8deb0a6e00c496e42d99aca1aa2169c6a511e6219c2f88b3b1b1d06ee1b28b091f09052626a815d20a901fe0268571014e5a04828921080fb400c152886b0f8206ec1a3407788aa01fc25584a900fa1ce41658077052606bc20082d305b2052418f809f0a0a0c84b0180650b5d0b66386866a85a7145403f42cb80fe12a4255807708aa2c040d7814b093212b41dc8b2d15d62cdc5938b350e421d543b04077835201f403f84a9095612642568077122610041ad82d30596153c2ae949d208626e2169c2d308021ce423d80290a92155ca4e894b039a08a449e89cf13c6279c4e289b7109e182430b840e85970d6c22a807f1226100403e82d9059601dc2828515095212ac24c84ad005a0b2c169873907c2199cb0f85410b7619643d996990b5a049cac446598cbe19ec37486dd0cb2236a2ddd7630d2e1ebc374810d01a216ec17f862f0b86545c09445bb97ce2fa45ed8bb30e3a13442dd46599a7a36b46c18def1bfe079c937435b88aa01fc28284ab09320f8400d805d1cce0d6caf143218a4a19aa03bc07d0e7201fc25484ab08aa0274303803d017e01dc2a48321209216be32c866a864301fc25484ab007a02fc2a4860700ee4f2404e807d0e721004930832100fe100425484ab007a02fc2a684990c0e01dc03e809d0a9249842a5808d0e7212b41f085e30e9a05bc2d781cb0c6e1dc4b18494b8a46152431885d0927b27544e99260922701f422a81a32091236e1f096031cce0c12393c77122d91a4e30292408cb3196497a461da982113483c45fd8e421d3a06bc23101ad125646d8eb8863f043c587810685ff086c74b92511cf908a6489861d1d1e3a040e98e9a81033a2c75c81df1cf901f603e814b00fe11542fe807f095201f4040873b0bc208a20d9c041063d050602280b6810301fc254829300fa052c9fa93c108aa06bc0408495124224f490a9615011a25ea044c08921063c4a044c1d903d63c2203ec07f00fa12a425584ad15ed01f60d9814900fe10040a0807d095212ac75c809d016e02fc2a485651bee3e3c7d881a31cb600d40448acf1f3d02260d9808900fe140c1e383c92c06379434941b3836601f403f84ab09520bfc22a81af0282)))) (q (q (ReplayFast.packedGroup 6 0x1cdc34a4bfb841245825fcc3652ac6001400083431faa3b6a2d0c5a105ea42ba5f8c74d0bcd2fae2a9854b0b312f9e078929a8f970bd43e54be3854256d25ecc25105312f4628b87bc919b076c4668e3b15d2079c0ed8f3f03e607440d485410bce3d5c3c585172aaa4252487c0a7121e4e724dfc9bf267d23360f381db1e7e2ba45e888cd263e3b4a466c8cd03b63d725e8c8cd03b63d7457485630a76076c8588bd9006e01345e88f6097b314ec0ed81e71e7e2ba42b18f4f020a4f8a5eac5eb25792f4e3b9939a97a3029c7ed900095d3076c0fa8f5e92ab19b457448cd8a6e076c5e881f5006e028c0958d9f1b3a25540f38f3f03a22f4c36986d91ece3d4c28a824b119a3b5a5e9c03725b92f460ed81f31eae14dc5e881db006e58047a74bd183ce076c79f803703a2144c05387e30fae14dc4668ed301de43840bc805100dd233605387df1fb215c4026944111992f2e36b950687eb04cc1fa4bc78c2e4baa5e2c21d28b12efe228845705c12ece1af892c96e715242a8909896d3110c8304b678ba219a4b9a4b6189560e925afc73508192d5e2b6853725dd2d56174839b1fed2d4e17886b3059d16e60a2944a877322dc46983b90b712d4626490ac954f15c406292fd154d2d2e19c944296834a7c0098e56967703e4b4444718c0a07220dcc03b037110d62bf90e4802b0cac21a801501320b6c39c8470966315c41ba901b000a00042d78342965b3fbc47988fd1fb244b458ad0010002029a587c121210d278618789e0961314dc9024b0588ae0bd419e4b01851603440834af98af2164c2b045c781a241aa091c123008e088420085c702ad2ba61b39436959f183c9cd488b911651d24dac6d713692936801947493c31b54a3349d38db2014a4dfc7e70f9251d24acc58326e1250e875887b115a4d0a49ed1c5014d24be9c480d887a3406403183cf07a20c72489cae915f60e7c57948db825e062c83693b69153113c38e94a0910b26fc088487584ee186c87a935090df112413b934527ad1f2e274955e8e2f180c31c4711815a08ba37cc1c5004905d60ba93c28abb129c96043b98df21dfa1d1c00501550cde0728910832b0654030805f2bb506560498095064e06520e1c3e103860cdc8ca8d7e866f1c5c6e683a31a720ee419b80f90e220fbc6de43a3897e0e8c38b8deb1b9a55945a043a383860e8c6608ddc874712fc688855d1a72070c6e48d951b9a03bc01983a32c6d1c460e18dc91b2a0f8c1f092ba8abb070c6e48d950e2e37341f183e107720cdc10c81dd17f636f20e1cdcd010e070c28987bd1b9a070c61e8d391be615746bf91590fce20cc28987730e2e37ac27a964b1bf5157638b8deb097e34446e681c3187a34e42898213033e347c6de933f0fbe5b0c14c8fd901de08c49c88d5c838737cc38b8deb1b9a021c38887091bba1e3c3be81c31afe067c8858d3903f202a43f388332c9615746fd41c38efa12fc68881f70f9634e488f87df1fae2cec0e18d948f9737341f0833701f250d46de40fd81fa2a623aac147035d1c5e6e680872c6519062bb88a8866f0cdc6e6455d8a3e451a25fc4bf1b9a35346f544bf9b9a021ca6843e58206359a1ebc3e307ce181493841b9822e0a943e5807d0f861fb442280c503720d1a1d1c35f29e10cfe19f964a87274164875433f906643ba18fc60f2b95021e375808685a70e34a7841fda1d63f4c7f741b5a8ea1f243f990bc810f1ba46f586d10dba06d4344868d010e10a420e833d00f6109c215831f008a54341c6956503fa019c0718dcd247237ea0fec045013a0ac41f283e307c20f9c16189691492297454480ad20c6120c162408783fa0c1c1998dfb00f6021c8208dcd1aba36f4a4a8d38810f01ec6e695dd025601ec1998087042e07fc214842707260f8c1f08b7306aa325c64a894319fe3772043c70902561c5c03d8d9b0ba203d401e809d07ca0f9c05c8549010e17a20fec3331bf615bc03d82d303fa366c8628d77067e0e8a0fec1fd1a710b4e8a68d7e83fb0f5c6e6855d0fce1f7c41989e5120a592c4318d5c836b1b7436881b51b9a07f46f582d31bf601ec25f80e9237512fe214842707ae0e4c25f8d5d00a715bc47988c50e8623f46248fd906da42ac80083a728f613349cf80530ebe506a25fc3d72c92592c32f84bf0eaa190496d87e70fbe279448287c910c651d46a848638ade1d0c7ec836d215640041d3947b0eb21334029941a8eab01ec07a91ba8c830f84690836d1a5a47a41ab8c94897f0104ac144bd8ade4074742432191d6231c33242d38dba37ac6e681b50da20b4c688830f1b790b4e6888dfb063e44cc19041fd9bd637340da86dd0da201ec0fe82d3042a35fa169c07b0dba1b440da8dcd03fa33041f0919500f6362c6bc82d30d4a1a8c3b9865f17b20d646cd83211a0a0c3c6ba42d380f637246b788f311fa3f64896912b1a4a366c6829185061e352499c8d7483fb01ec0fe8d8b2a02362419f83a31a4a3dd46bc84bf0ee6592c47988fd106644b445982d2874701ec1f183e1074635e428b84bf097a1dcc1a8964b1aea184647983f9a01a51d21d1cd891d8223ccac8939f1ade17aca81433f9b1201ec19f8d2503fe085c6b78d790be2571a19fc1d100f63dd40548d790fbe080489f8d6e83fb01ec2148427083a10ac1fc90cb067e084c0fe86411a66) (q (ReplayFast.packedGroup 6 0xa40e78c670399324e29285230e9a1c642ed873c96a7155c2a882490c7d1ca6394871d14a91a2624e894c89a71acc9af43958056005c00f802912ca523c13c8948853b0a741ca87af13110e5614e89850dba0e5426d86890d0605243ac84d32e6e25e44bb895b16a61acc88d935e89a705246494395853a1a243d7898909a62b2455a839514cd134e344829d0f5e26243ac898112ee258426994c526d5324e00f855120324b8c36e91b289935b041c7429d8dba052400f8551053a406497191b2853b259469686dd0d121a3434181490056005c00f80291b9226144bc8969130225dc6e984490ea62474474838f12b60bc426482cf06da149c4b7948f2aaa254413890ad1dba11ec245829b19260a726eccac929ba2ad26e4c68d12d2259434189791a5a149c4c2898112de374c22495550ea62544494905b1f8a25ca696c957059a25944c2895d0562561c4c043ab945634b4513414982920e5c29289850dd60cb44c0871d0e9e24a482d8d750cd6255c39c83bd075625744b2895b087a122c60f4d758c6625f2486c525082e0ba41758dd712b625e44c48fc10d564d4a0a4c9850dd625f44c0871d0f6624344a48d7512d2052433e86338d3e25da0a4c9850dd61ef43d98981072e254c6eb8dd912b6154400f890d1292142428d897d2982247422687410a9218cc66a8559005625e436583050d5e37e40a48dc912a137661d689569baf149417482eb12b63f0c4bc4d759302254c1cb853526d235d4174895a921b261437587bd0a3e146c28a802b0052005c00f948f12a625f44c094c1123e22dc48e83910e3a15242a886331b8e16f44b485872982249c46c8dd68b7b17842ef896d12de185c48685bd12a204acb2a4dd79f521df43234dd38a4a1c6c392871d0cd62ac26e4c7b30e92149429194e70bca468c3cf86790e321cdc3484dc7802e007c81c4dc58d5e2b0227cc4c7090213e2580c0332ba11b0e27586c28e4f138439345a181d616821fac72f07e9171e1db8b0087770eec2e34db981d63952165c293059536d6021951a870f0e1cb3a4d0b897e342a6d2c0311dbd367e06695469b3b1b4ca96400d807600326cac0cd2a79364e19d95d49b1f15d4b874295833a0a522fbc3df0bed362e369953883833f5c0e04d898066530a6bcc0392c4935deaac95149aeb14945da4c1788f625744ab8c17095e04bc4a64d6fadd627da6b3c5570aa235961268a208e4f15642ab843109b61c9a6a8c2eb08fa1cb26a6c4a3218d35261e280ad11093516291873b0ba1349669288cd1d6207747454d259e563c240f08e7c98f707442a48017010202fca2c80b9069e48a463d80e31a4a077c7698e3b1e9e3d742ba901d1305350e2938aba9a831ce43354cc18056005c3988cc09a6b15642a88d3389ba5ad2698c53b2e4d34b634f8a229a57152400b80b9078202fa693c0b906b134967c78f9f03763bda040cae9010134867c685371c95347e39985d08d8314943608fc09a3b398c7d44d1b802e007c8234d0d9f3239541878f8a98df31bc1ba83671dd134167cf83651ded33fe3a4876522d933be30b89d499bb283415c8a5299b700c429b90eb10f63b7a66cce5b0a6e3ec266ac1c323a5334e2ba8bf899a34c2c11a8ccbae5e1fb2658c73712d931ce12d89ef8aae31ca497c017003e1544068892e93d732c44f7827913d527464ee852713a133267ec8ff12d1d0be617c8678998f25e4356898899831cd41704cb98a82044263cca5b138e31e4241973b148d32de39d8410996b14f404a4cb3943611f450b4cb184de09b45364c97942e28642428a2a992716e44ae4c918a92005c05d84af0171323ead08914991325944c2848b12b9321e44b87f51db5320e0a488370629320600582bc88bb4c5c22e4c7f835215049c94c7d860e05e40484c7b842e518a63cc9c714b6121c53d4c778b02027c301974698eb3a3473f81df1d7906269b2818898e700a40e484a3039d08061008c7184924d8a626c7910da21aea574cae921423cca604cc4d181207b40f881e91d0131be7d083651df11bc6378879698db0f041de809898d70e0c810497b8daa25ec1b680012029300660085e88f97116c3e5428995d20a24756494b8e3a1d644a54c6789be0a142904c658262305a631d073183d31860e18da898b713741db8c578526456a42ec4ef0da20e7c42e4c559e2607cc74b40538daa014cb254c4d9e22302473b81f71d3530f63b4878e981330f47968c091d6530f67888e94987303ccab04c378c0a16047cb4c3389be137406e4b0582ba132c82a43b387662c120e2c1c508f130c63b081d909f51576056835689cb0714272855c985712dcb9d4c2989461be22b5c03f0ad5309e147915a984b115c1de85209843089ca078262983f132427c4c1d88a212a4290487383024d6242dc6bb2a1e1a9240cd3c501511bd6227815f10b6201440683911252175437a875283f752c40fd881910e522a63ae88a8983723ec2a093a29833495406f4c17888252f260acef51f3a06ec7c64861a13e233460a8e96811302247998f7f03a63d7a396c72d0572218260ac1d31d1522a630d88a8982741bc3a942cb83220b2a606c74b060210e2605c6c906021b32604c1eb03e239ea18ec439063a40dc17e82da980b132417484452489300e37087a109ea59a48104c018bce17642eb88fb0e32) (ReplayFast.packedGroup 6 0x36c48e886d918ea23346c243bd8292155c29285230aa20c5e8729090853b05242ab8029245e0a72164c5570a4a148c2a883bc853b0a744b5894c853b275c4a6428f88d605240158017003e00a44b6829d04ca140414789a120fe252409589810f62113c4be948f0dea25bc2ed89690b0e0b24852428f805600a400b801f029211ac4b6828f0e660a74256948f0c1625741328317099114060a484b112ad12b600b85230052423c2e8429d829211ac4b68733051e25342a480170172140414e84ad12ba11ec291878b130217442cdc4430256418214ec5250a460eb42cd8719083a0a722cdc42508621482280c549002e0a3c05c846b0292155c29285230aa20e5c3d8851f0a2a167466a896d129a1ccc1d683bda1ca1c621d6c55700521da43c081cd13ad0a3e4ab814908d60a3c4b68147828e1372147c1490f62166c235828f075a25b44a4897d1302256ca49844f2e721c8c4ae428f829212cc1478501077a166c29285231bca148460e8425083a0d7466087190ed216c21dec4b3077a3794612459b82921eb44c44501829212cc2a4850128da166ca4987ad2eae16f64c485b192ba25842d884c88b3711ac4b6450188d605244b684dd8e66127a220c73319fd0a3e142828f04ca0524235896d12922544a498733093e05744ae812b0882062c406892909934edc4c0449f8a4618a42e8447594aa0ae4558446b88d605243d887ad12fa26244c0844d0e425ce43b3895b12c2137424f446b8292254c23587ad05f211d44be8cc70b3a2604390874f123a23a485c84c912ee1a2c0a4802b0052005c00f948f0f5a331c4b485871f65132617c897902921eb44c482cf082e1e6223ac7b1029111ae0a487b112a6115c2d985590aae15240158017003e1544014897d1a6a11ac36486850b3625a4a4785871bd63f2ca2b85e888d71eb40a4440d881a3714563440d8d621acc55d42d189be059cbb0429d884e14820a4c29d1b8e0522112c44d05d641a20a4c29d12a626140158017003e00a44c0844d0e3a1d4c49388d905a225940a4894d291e09dc30d8648829305244b941518ea6247485c94da82930a744a98151044a2614206895b05a225944ab89810e3a11343a9891f11a605244fa87b708d635344b2898112c21d742638fd1215a132494b896d04ca0e54210875488d711ec24090c712c10b464c089850e3a0a744a9844d0ea6247485c822502921ebc4c4896712a21e4c4b089570a92005c168440d873225943d789891302135c226871d137a1d4a168c49b1852349a165c60f10d50a26307886682a3261414e8953044a00ac00b801f0052260422690a5123a247c49490b911a6416c4868d47291e0a243d7898912ce25440a8879312c105464c282250f5e26240a481511f32252c344415185620a740a4847b02a218cc6f3870f08e9054626f80170052114481e84090a42319c39d82cb02a10a260158029002e007ca4782b1053a254c4c0844d130a05244b287b71f8a254427c896105a23224144895685a30ac47cc8cb112ad0a262a480170ed6128423a80b906b9089611287bc84530b5c6a040118022279a112c225045212a44ab42298452089422883e1053a05242928521085a1c9c69a873924b108a64ab829d05a208a40a4828906ba254c4c2895b05620ba46a38980851308941688451045215248138409081a0a24158871b12b64b4c4c042d1844a11441148225053a14944a989850f6626046eb8fc31a8e1a4415894e885130a744a94229930a089414e82d108a2255c25492ab1ae9089614489850e520a7416885570052254c4c0895d12c6247c4ab88d3044a2da4095846b1922145c257849b129a07344b082290c164baa235c289044a25f436c859d1f510896144829d12ae0b4423584dd12ba26140a48559003e154423d8de7090a25848638c2901b20894605838e8513052473182b1130a26044ae850112920a2423d8de71912121461384db12c10a2673182b113022614394829d12a625742808949298224a482d89571b8e11340a485251f322da42de869705121ed44b28fc3183e256a144c5570a9200a464884af093625340e6949d051116f614e8953130a2604a60891f116e24741c8802b002e007c01487bd291e144428b85bc8a030a744a989852982247485c890d0c3a24a482d891f20ae255c226895d029239d47cc8b69182e060428089649ceb052423d83549cc70a744a98985130225749db891d217224346a34e5785d63fda706c6d31d5d37263918dc89bcf26144ae848f1299293e5628a53091629d2319c95312ba0ae44bb42d192a625f41cf8964853b0a744c2863305a2255a3e5c7cb0d3e2ac48318a4e8f97294c8318ac285a30b446ba44c9803e15442644633930a0a7429286330e1219ac6ba46339bce18cc1d9814909ba0a7400b801f1c1a1a2c3e580929c1b261414e8d74802300ac00b801f0052004434f89de9a8314946a04cb18a92005c25180b906ad1f2e17a8559003e154411291b327561f2a319c29d0f660a7431989848c8f0d9c1ba8eea8c6716743a4801f0056005c014895b12fa523c4c0871d0c660be44bc879f0d5e1d3c48e892711d223644bf89770c8e161c34589688c8f14942918e070c8e1c6430b8cb08c6725f42ac85510d9619fc31942f98a4a0be26f3c29d0f79379628283589b93110c9ac4d2d8aae))) (q (ReplayFast.packedGroup 6 0x1eea16bc0230e661cdc2e687bd05262582147c0230a9200ac00b85510b2e18cc37882d70e661cdc39d85c90f7a1ecc17c868f0d3233642708677051e0f1c7e5833d02b60ac417188ff110e127c5648aa314ae236c4f342d78a9215442cb86330de213742d985250a4645b44b78773212211042e887690f0225c43dd812b19b20b6472c84ad0d3258e415888c900d6283c4fb8dc905ae27ea464c2b11352264c6e482d7132d12b627780230aa20c1c22b83c71a5a3e747ae85f103ca188c46788c913ca572c1d08bb31f650b662a485510b2e18cc26e86f122da25bc3c08cd908821eec2918525212225c43b980230a6e15b416c83c71c9a1b64a408a271c8630ac25642d989de008c2a886992c72197c1588973125a0d7c1db8e4d0db20b624b9c6970a4a397493e8fc10da60b9c5068ac3147e0d9c833496f89ba15242a885970de225b68b6879f0f651bc6ab28dea8c67149400b801f012e434c19d833912da19ac2a485510b2e1374011855705f21a3c8d1863309ea1e8431f84df0516474c7e546338046005c014842b085e1bc422085d1244218cc3dd496d8e661cdc8d182f892d715642a8879d0cfe1b224b4c2f912cb1e748d049619bd625842e8c5230e6617443c0916c92c33df47988deb0a9214941d5895d1f62516c47f87bc92bb0eac011860b03d61ef4388801089bb13745f8495b9a862a5a26ec5230e0213742e886ad0a9215440d1859712af345429b8dee89bb1ab43a4874b0e9a008c2e5964f0f662fc426e8d830f160a4c4e88de103d236b2443c88713591ab654385590aa21d2c3a493ab150a2a343568dfe92a737ac8e986d9038525461cc8a3e90eb123443a494d84ea09e44e346898d1226ba4a5ca0d1cae2aea4a4ca930c2e2b22486c0230a92154484c8cb891ff008c1e084af27d5236e227827511b522ee15c8dc88e2312bc3884887934e1a7c4d14619910e2a544f386191545221e5478cef139d108e21191c08b7b152400b85bc88ff29cc23f8a60910727544cf827314d921be2c69167115920362f891aa90130f349048cb31431201601184bb27d5120e0118549021e0e5c86388090f6a291c52d8483138d1ed63da89c108fe29123dac48908fa27123ccccdd15590636223815d031a52cc58288048eab155c2a8879f0c7116f624d85bc8e5b0e7c50d47298a4a583a256c023052212b2393c39b073e28ca37aca0314d60e6451b46f18a4a148c215843721211ac62f8805723551a264ca86b3134918ce14885208c5310fc396461d95962ae452c96d3142516f624e80be8b3b03441c745018046155c2a8863f050e17a227cc74d0bc50be634c82f90d1d139647d8698893f1df43e540b98a4a148c05c448b8116514a235c71d0892318c3a9443d84e24d3a212c4b527d5052e0a58d448777008c3b590c7295a0eec4f743bd860a49fa0b3c1670bcd0eb6aaa85dd131d0e563988cfe8637359c162c8fb1a3507165458a69151211240158017003e00a413b8271058a27b427690a51252416c27c8a5d0ed60712164ca6915022a24224802b002e007c01487b7059209dc1388279058a27b44ce934d09ca292424f8a5d20e623fa164ca8d099a2a2422484ff110642e4443907115121bc43a941518bd229a43d58a8b0a4a148c0a8848b0902292452e873b207d05465408a8914d21eac545899d04f2008c9a48b5113da0eec51a414794d22a0454684cd15121edc224814702a2267413c831a82a32a0454685570aa2054453f85dd0c71054622484cd0056005c00f802927ae21bc48e8929058a42e482d935104e227b42728150828f021c2ab85510592051c1ca934d149211f41de8a5c872b11ec2ab85490056005c00f8029058a18b4244847f1492297439a8c3c828f11ec0158017003e00a40a389a1058a122452442c98a4a00ac00b8523003e00a42f4873317e21c643b48a5d08fa11fc52483ad05890a7617a8696851f149421087a10cf105463c98a5c8293112438e815081730f8439a871880470a3c4b2802302920b24314896d0a4a148c3c387810172257421e829d08fa25841f184e50e3225443a6896f1176260214ec14900461e043c3878b05390b2601181490aae15244a6862d0e661e2c3c080b912ba122414ecddd059102e60a480230f021e1c3c585250a460f8438c842516be02e42e58f0c8173155c2a4934d2111008e0a480170a920a7405c85570aa214043d5846b053a14040a48549002e02e405d87ab13120a3c4b284bb13021cd49a683ad0f1e25244b68757072a008a280c02b0052005c00f948f051e05242ce850112ba0f842d8c73519fe1eea280c28f12ca25f42d88149002e152405d80b90976140423e86d91f510a7614e802b0052005c00f948f051e0e5c0a485b112ba0f8439a8cff201d16c61478965130211240a493b71252416c7e288ff12a22584272894d04ee122427e4501829225844be8a5f073a256a264ca5f14c5127e0a393b70ea61c84525446b8b7a0ef6272863e853b255c0a4829d09760d621d6c14d093d0e5626694c4853b0a3c0a4801700520a741ca829f075a1ccc3c48735244630244c689cf138204c478943ad851e0a741ca829f077a05242ab8551129a4394292852321220eb438c43bd810e16746d8429d853a0a3c2ab802b002e007c0148965129a523c13b83bd010e3734a81897d0b3a) (q (ReplayFast.packedGroup 6 0x127417f89ba880f155c2928551085a1e9433c863f2b32137c39487b6875b155c2a890e502121bac04380230a4a005c291868301160cec19993b10bb2052c60d863f09be13a43db82c50d12424413c835514350c6e4e986a285f3197c9b595990d8229020a4ca8d15162a240a48a68858b2a9454d86b31471052e08487af0f5618dc2f489eb075a267c138899a8217152417c926481030424043814b0102155c2a890e529160c6a040c2c509ba155c2a8814b21ca04240438023003e13e404086eb0dba042c8f695ef04a21e7c3d5835f22da05442ab85510ada14dc72e8d9d10f64cfc96d8d21080e38ca0a8c5371c35020608484f90296137401185570a9200a4375810b23da09443d787ab02a20a340cf89cb0392467404045018ada4dfc9e344f98046052c07184dd058a042436884f90dba155c2a88e5d1df214dca41898289f3008c07c81090d56038c2ab855121ca021c3688555093e13e43c887af0f5618dc637856f0aae15446ce86bb15422414459858d19b23b044b882170532177430c44f98aaa1aac01180e301f2155c2a890e50212021c3688549002e00a431f8501050e0a2c1419555017e1dcc2e8814f0d4a30ac11488f30d2a23143368c6f2c110b1626e85570aa2052c872948b0212021c36880230dd61b747ce8fb30ae6359c1628e5909f20144071849f1dea3ec485e836d0fda4d1c43587910be22d4c7ae45558046155c2a8940489f339642b980230aae007c75b810b21d647b4af787e70f2250ea26ec6e9021112b63ef90ea893f005c01495d904320a3a220c6dd1f690ef636e8f60863b1b747d0428f8aae152431885d10aa9052e0a588ad02121ba47be86dd1f0215cc147823111563f649598edd10d6096c79f85f11efe3fc46d682d7053a390c2e985372a09052e147823102121ba47be8dad010e1b44011801f1306390c16b8f7f02961fb49598edd04be098412d80e111f63cfc74b903b0be230d478942d78212021c2ab8549053a18dc16b862b05f31e043c3916c85af581c08480870ab2155c2928017003e424c2ee85d10ee2025caaa84db1b250a7608480870a4a178c3aa90928297400c550887b02121ba47be86d10dba3e0401189831c861bac7b78dad010e00ac00b8f7f1d823ddc14e85e30bce1d540a5808b22da1cdc17094751ed10a762918dad0212021c29290911efe1ba47be86d11306390c1478017003e1544aaa81730a22137c47d8c1b20761774789861922b230841058e96851f042436e8f810ae61ba47be86eb1ede36b404386d10046155c2a48525003e15441478edd01be0d7c360829d10f618fc31d97330f221e7c3d586bb120a22cc4c18e4301c2300474b85dd034618ac17f80a8853b154400f81090da21bac7b786dd1f021ba47be828f1dba037c1af85730aae3672147c5570aa2015c1b6952f268d063e72685371f3905ae393895114e904ce8a285328263008c015801f01160ef2084c28f0aae152427c85510b2e063c099862b0262008c00f85e30bd21ef43d9816b08b20a4c03b87a50c6e1e7c21c82d719b206bc30c829d01be0424102821d015a215c64b8970853b14947e1829c85af0a3c09885490aa2165c27c818f0266155c31582d70f66178c3cf916d0e361e942f4816b0f7a116421c82e70f4218dc03b80230a4a022c5da82f885af0b5c54f89491f610be62a8801f01be008c045829308b21d3c48f88d305f2145444285bd18de28dc51c8a3114862f1c51742f980d2008c2908397078241ec4fb418f82620a3c3788de323a504ce147813322da1cc42f185e902d63b342ab85510f7618fc22c84df13b104ce291852521221c0c3b2828f0046005c00f85e30bd21eec0b588c108b20a4c03b8c5b09be14841e383c1063a58e2098c28f0a92154453f8a870d5a04c454487210b2e254c8b6813319fe1da4546876714b904ce54081310d5a2a1c24f895322da0a3c53f85570a922a2c315861705f23ec2098ca890e361d3c48f88b7124a238c38d86ad051e29fc098812b0b7e1bf4099818f151504ce0958a890e061c6c38480230a4a005c29180290e62424405c8a8302ae292433288bb056228047de8a1c8263127c54386ad051e29fc01181330e6204c479886d90d3228741df8f228267247c45b828f14fe2a2c099818f831e2a02098c7030e12008c29285230f0e424405c813082670a3c53f80230aae1524315844108f612b4098ca49026604c44e5899d1f7e2872256ca8b150e1ce42564441851e2a2c48f871b14fe0ee430b8a80851f0a3c54384410e661cdc54584ad8d3e2a0a220c28f09ba2a1c24f895322da12b43b48a5d08822a343c9894120e21d542ee8a89133a161e22790a4895b0a3c26e8a87093e254c4b6449f8a9215442cb42f992ca1b4c7da42d79586161c54f428f8a921544147859705ae0be48e98d1b0de10be634c87370bba13743aa916c85b3008c0878d2b02110b5e2a48551051e165c011808b0de2177426e852505ae14dc24f82f905b245b484987330b9a33643de8e330526257472142d98046149429185510f3a0b644b2449f8a4a1cdc335867f22da0cb44ad896b2e9d0b5e2a48551051e165c011808b0de2177426e852505ae45b424f896b0cd619fc196974f12b5127e2a48551051e165c011808b0de2137416b916d0a4a148c17c89690f3a0b66496909118b6) (ReplayFast.packedGroup 6 0x277c529859b011104c623d81310756063c147c4a90f79063e3e58ac920c6295a098c6eb031e3e2409886dd06ce3e420c7c02b003e0204346866d053a0c142ab80170aa200a416f82e12b2a10041fd83510952100c25081cd0dba0a3c0c786b318de037c15987491ba2284c1cc8a7c8567021c040898712190a76040868d0aae00ac00b802906be04c416f82e12b2a10041a884a9080612840e6818f0dba0a3e04080230b2a1b4429a8f351d763ecc46693f6831f02043688535038a15bc0c7941c838b02040118595010e15642ab8def22da1e7c3b8418f8da222cc4828147ac361aea098c0810046165436885351f1a3e2436e856d1f22163433788ad11662a844f289052c92592c1d386bb0e4a1d642668665294a2382096c5250a4636f47c58dc12121042e4ba864f27ce1992084c525002e1c24b4f866a810304243758131021604b404081090da2152401580170dba1ba47d98e591f3a15cc0a38307061e3e340c7835128f24cf416f8fb11eba197c2f891a4831f0424374810b1f3a04b472c808102621b747d98147061e3e3418382650da2152400b8fa909ee063c05f8a1b29de524c21180770bd1063e27b80230aae00a40568367230e54744298f5d200655cc0e641499bde021c01185570a4a148c01487b1212233047d4916d09ee1da450d8a5b015a48bc68e41479bde021c01185250a46051c3d587b121223ea427b89ff14fa286c34180ad14e631e43598a5f1465051e72c80510ae61b440a48fa9028e3e3401a818f00da29343ea418f8a92005c014817903023cc410e80bf029e12a44a68882829339642ab854909ee0ea4429885515421f5c7608fb1031e06040a4418f9cb201442ab854900da00cc0a4ce231e61051e028854928f22f1499e8fb11e623d7401981810be24adc0364131825a020413281090dd204c4011410b825a020413281090046161408581318dd60442085c10b025a020408480230aae152414781311502051c32284410c6202b450e41318dba14dc72e410b8b0a04b4084810b0dd6063a085c58501020424540810b05921eac0a4410b8212008c1e48dd1021604c20a4ca81010207140a4428f8ade020408486d1051e163445688b310d627945408645028e2a2c14e8a88828f04243d587b1028d0a7604081090da21d6c38e874f123a247c85c88d30efe13dc4208a6906d61ebca578a8c851f1614084856f025a020404386d10a4a148c4ab810b19b2517c32294811b1622b44b8886b21222a8c30a89d5043a082c0a5cf09160e38ea085c109010e15642ab85250aa244a414e810b051e17742e890930446052c3b886f90c7d089e111949c825b020408486dd0dd20b5c0968a81044e3ecc3228440844f042437586e905ae2a0409880230aae15441138fb11d0a22b4455887b20064dfc77b80e1127a3ae2113c1090dd61ba416b8a810262155c2a890e5010e1b4429285230c8a15cc1138ef526fe0db485e885110821fb47d482cb21222a2a113ca810c8a042437482d704ca1b44011801f01c23adc0f78f75143a0eb44e58fa9207631cc11341319f3a19147cf412d81020b5c08486e90dba1bac368801f0aa204c42b9812d1f3a3e7ca2f8d8b116622ac7a789051fb20acc61b825b0f22499c06f42b39dd231bc7f1413181020b5c08486e90dba1bac18e8fb3026211042b682b3058a3be216bc5570aa24394084808705ae0a74085863f0bba052a162c645290d0ace08486e90dba3ecc2ab855121ca020404386d10046007c07080df1d760b5c130825f088223ec9bb903b1e6904c608486e90dba3ecc2b685570aa243943758081010e1b44011838f01c224bc75d863f0c76052c0d185dd1e6a042c9bb8440825b15cc2ab855121ca0424034808100460eb40968925113a14e4098835f0d82566432f9649239e23cc55086451fb2367485e82d701a23bda098c2b30212007c1d6903b002e025c2b985570aa243943748265010e1b440118549026219b416287910f5e1eac35a880f1202241c482887b0fea22cc85e945f05f2037c6a4919d1ded0be62ab855121ca008c16b8f331dee4b6c0708eb8858b04242ab855121ca021c00b801f075a025c15981310cf640ec2b986eb04ca1b4401185250a4618fc24e82d70ee61ec4848964b101e0d64479883301c23f6445990bd28be3bda159c017003e0eb404b81ad0aae154487281090dba021c3688525085a1e94b9986790c7e0b14acc82d724e6191432f8df106363bda096c017003e02041d68097035a155c2a890e502121ba43758265010e008c2928523025a0acc21687a52e6618fc31c82d724e6097426f85dd021a1edc40786f5212202b42fe893f13c50ace2ab855121ca042436e86eb010e008c27c86c12b3219a48b6879f0b3a18fa096c017003e02041d68097035a40ec2ab855121ca042437486dd010e149420384f906be1b0417c9599209219ac394871b0e6e1d3c0858a93153e283c55e8a55129214a47d88f331f1e592401d812d05661f1a27cc01f2076005c04b85570aa2439404082650212021c01185250a4604c433d84f90c7e18e424e82d70bba1ec484886f5101e3efc2fe89e3153e09dc53b44f9810e1ebc3cf916d0e361d3c5078a4109bb0e6453b449d8332155c2a890e502121bac04380230ab218fc31c87b705ae177462b80770e7a45b43b885bd0936)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11341758908811f02243a2866d00461564015801f0aa2254c3d987bd0e9214541db83c10d960c145148a2b13ee285481194c1089a0bac35790c702b624746fc8a19099e4152044c66d0ab215445b992a92e9d004633680890262023c36886910da20eac01183bf06aa1b441d58023077e02042ac801f0aa200a4166801112a65d3c9d586c9211a1e74ae1916d19261cf43de85e1184a0a2c0bb40118756008c1df8557002e00a43d987bd09c223fc62b8c25029e03ec14581c91a4a0042047c10b15862ab438f864f011e19944638258811f042c33686910216008c09883ab01120ac40a4839706ba02b44ef8ac5010214d42ab8549060e023c3de8a9d0c6213bc30d8fab1cb6213c1d441498262042c56283ab011219b401185570a9205243488f991f7a1df43188f9e821704c404480810046165434681490dba05940b0810b038a063c5648ab514220a3c38f822505ae493418e418f8efa063a147ca11061e397417c8e58838b042c0b080810046059436e81490d1a021c0988089038a0a3c456887b267e0c5c19f82e701c60c347da8df100a63bda19fc2b106ba386c18789f6862f37447cf849f1d51042e04080230b2a05940b082650dba052434681310112042c0c7877d0ef60714147833f115a0c5c18e41c58102008c2ca80870aae15242928def1f62516c31582910b92424c3db876b03890cfe044808100461654098868d0216052436e816502c2063c3bd877d04ca0a3c456887b061a0c5c72e90eb1d750c5e55096490c9e199447388c711b2247c3a78649153d0c3636e828f116624144f288ab011202040118595029205940b0818f0efa1a3409882e701c63ed46f888631ded063e04085350046376c7cc8fa91f5a39541479691116622ac75889e5120a038c4318ef082c30204011859502ca1b740a4868d0262022401580170222043c0c7816105ce0c3418b82b105be02b4085877d1f523eb472a8f77160e362c79588f51ead042e5648ab514221c7c085431782c20c5c7c58f8d29023da218bc02302220c5c7d48e551a1a2c4218bc0230efa28ac50880ad061e279c0f88e42861b020429a8fb51f563ec47bf84f7075a4b7a173c0230aae152401580170c56172c31885c9015a28a451189f705be1c7c4b1864f08222494b758ee6831f008c04085950222155c7cc82d7063a39347b782f9160e1df479195a71f3d05962a080808263059409881498cda008c375818f144d04c6044866d0ab215440a481311f5a0aee36e92a882632dcc0a481650ee6022433680810a6a0aec098831d02c221ba098c08100462b0c5568a270c9e1c7c3a7891d124a23a44718915059e199450682f10562023c6158a3f1f7a0ecc52f8130857715642a88def1f661b74364879d0f5a431c05c8b5b14e905260b287730112020401182e70b2a1a343d882f905ae3ea40a48f8d06aa288c4fb8a1b05760c3c27b8f9b1cb23df407a8eb68293020401185951bde1a340438cc122da1e047d88ec11eea23cc75b8fd9029242f47be80e31de90be60408535067d0b9e0b280890cda2b0c5568a270c9e1a4438f8c2b14a64edc49288e313e21992164d0992e9d063e1df869082cb19b436880230d222dcc0b2974f077e0ed45148a23142a4dacacf897e82cb1b4433685590aa24aa2098c7b518f102262a485250a46154409881650112063c14e9091056742644a9429d8ab215449d58dfe831f05942a485250a46154436a818f0a2a593c848909919a9063e29285231ba2373484840898f1611ec2ab80291586289c25b84bb094a294c4ef81cd16d204ac63d808882cb155c29285230aa2021c18b41318cda020409882b1031e1a3414e81650dd60c74159830d05f21bac040868d05621124164891d11d242e41de8a09142227e416782e7082e1b0c9a98a12877b1b4448a91510d450c3633681310562063c0b286eb063a0a74040868d08f6155c0148ab1141e29dc5648a290cc62454186847511d623c425a84a111a6416c4f181cd14ca0ef42638c3085670acc26e8a0e85670acc17cca71191e27fa159c2f10732112450494dd2b3e0b3a0b2c29d010219b409882b1031e1a3423d82b306be05945148a1b1456203c23541658d56020434680230562155c2a483c505f202b4637949d075a008c05680810f6e18642f0816518e63f221d6c3671f3d0be601183c506ad0596158847b0046157417c83ad02ca220c4a6827713190eb65078a1113fa26dc50288a913210be653d8a7714b6271c4cd88a914d9059622282f915622a7c56489e314ca198c30d84c702ca1d8217cc44505620b24494905b09f613f420c84c7061e299c4cc8dd318250b266ec8dd30ea50ace33681310562063c36882b305920be404080230b2a0e5c1588535182a46dc07088451cb21f5c7fd42f98102008c2ca86d11d6e405c18785411cb10ace15982d78102008c2ca86eb1f390ace36882c8853b020433681310562063c34680230b2a1b441e487af0dba0acc14e831d1f3a1acc164c28f081e22b214ec4ef05923ecc14788ad116621ec4f2933f074e0ea4187829c859313bc35984ab074d0ace23d8a2d0952187214ec0231d7639740708c6e851f020429a93ae831f0eac0c7849b0f79063e1d5828f00461a441df8081011e15642ab85490aa200a43de88ff0766145c0e686cb0c62426423d974f1586) (ReplayFast.packedGroup 6 0x400c55091b726224af476083730ec621c2114c86b0bda2a8443586a50d4617bc1144225844a2b9c7b74225844a3dba12cc53702b6260a112cf7f044a1aac2b68dab1b4e1b649a18da1115a2a84801886b0d4a1a8ca0585ef0bda1de4327917684531de497d42258db23dfc7b48983115622cc4f288ad20062a847c095911d820d9c1a286a51e7e3ddc1d3845f0ee60d4410584c0838b00c474b418f870a300a0bbc2a5154220b480182c082d70dd42d7916e82cb17a405c85e682c315fc27a87a12346300c28a851b2c765a4c3c785d90e2d056e0268571115622bc7ec87d7018e03149d4922d06e20dbc0ae8db282af03944ac413da79e163209cc585023904c6075811d1c9104b61b3830f1115042e1ee83df0f7d03ee135827104da09a45ba40b98e6e0c2a047c5f121ad023609e80030271020608689e9022100ae00882fd060600b2014c01109d65b32011c5371ff5005e567939e8023020401486810052020401185950da2004429a8a25078a005c7ce856d1b42163472688ab1fe218d42978ee90002038496e8ea8802f004455e808d157e1c7401480810d1a282c22687410046165436885350aae152404784ef0f5e2a6c560801713ba18c430d8fb11be215b42c688b3115627947f883a70a5e1d4c17484d700b24ad200bc7af15822afc38e8023144a0f14040868d141611340158017015a12bc1ae8753123a42e44b389f32b1e1a1c5df408f80222af40468abf0e3a008c0148a25078a02043468a0b14e60e6451e87b707762a6c53084810eba1a1c4b18aa9123e5c7c4698a510efe186c21289dc811b008c0148011144a0f1455e80810d1a282c22686870f561ec45548ac1153625d4494905b011a20144ee408d94e6133413b935109fe11fc1cc8a5f147900a60088081005202343428a24811b00a40088081011a19f4512408d80520eac014801700560b7c04694bb0215023601494e50d22023400b802b05be35bc50b812d1b7a023c8b687570ed228a45168a19276e1184a62408f8052005c01582df1ade04b423d8a170e361ccc0478809072e00a401183b7145227dc9698a14811f008c7c48a29144e27dc50f93b707361cb448f8a1518b6415c1fb8992811b005c01582df0a4a1d943d68fc30172203c1e68d6f1f1100a65b9808102ca00a404780110056005c07d8157011a1b6455d86850cfa05240984157810214d4369857305f235e45618a532b7e2062046c0110292397472680230ab202320a4d4a92cfe43aa07dc08102ca00a404780110a6a008c015801701f622ac7f894a90c6a386c71480e51c9a1b6455d86850cfa04c617087991c9503ee014856d0102059404785350ab2149401580170a461544742858d053a1b644a980fb02623e843d087b30d921a14848867d27d104c601180ad01020f0407c834f01ca120c3dd40fb8046156475d8ea9011b0ebc8104029802200a475b816501f500a6047801102ca008c056808d1efa020429a801700523964028813101ca3e740a488970fba48ac0448f30829337ac6f780810a6a14942919407287211ccae28fb28263008c05680810a6a15642a8810f05b23bd41a6834f1f1a120c0ac92891f65023604085350046023475b80f501f2038c72c8f9d1dea01442ba8c870c6902360408535004600a407d808d01d23bd431a889110f64cfc05492db1f1a07449d38f3081f704c472c408f811e0044040853502ca39640988eb701f6501c44a889713ca1fd40858023015a156427784511a5612a47ce8f852ba63bd47d980e31262148207dc0230ab215cc2ba8fb31dea24c407280e301f504c604085350aae014487587df1fe250e429893211f65023e0118131010215040474109a75e47ac96e408f811e008c088810b0a2e0d62047c2290022008c0b2808f021204c61e0810b87c216c43de4109810214d42ac8e4d1b425d3c0848d8f1dd10426011855901c624c407dcc1d09e9023e2b68011010214d401183970db22b0c5568abb1b4216343a0936b0d0a343c455891d141a3fc422686350a5e38a402d805901c6415472184c509e6307453a408982ae17840a7401f8c8a253a008c08100221a1c00880810046155c2a48525003e2b0c513822914a6110c9db891f20ae0224394866b158a1cdc548808f18ca2da41fa89a70256277cac0828d0e221ef2047cac514a6008c23d8a4f091e0f047dd89de811319b4008801f1586289c1148089141a0bac52993b7124a20ec48e90b911d2197c158866920c6252c04787730d5223f462480fb14ea05ac23e84c881f719b427787ad074e2b1c20684d30dee19ca047ca530a4a148c562848514c640fc3d940898d16020200fc01101021a2c008866d0ab215242a88089003e023c2a4855105660e52047c6c90591007e00880890046007c1db83af02120e543dd401f872e0044044872905621cc433680230ab21544365801f04520f041a5834d01f6023c4fd89ff13f24edc83186af05e2247423e84891d7623a491f82a90ce503ee2ac866d0aa21b2c53b8a5514821abc14e8fad1bf645b423e876914c9023e1758ff7106e20fc4748929276e258c51786f30d5e19ca00fc02b003e19b4182801101121ca41588a2913ee042450a83cd089a0bac1ca86af16aa142428d8a2d053a20dc21c815b0df502260118089072e023c2c287bd076e0f0451489f7142a)) (q (ReplayFast.packedGroup 6 0x3ddc15286a30d4a0d1c32f84811c724f4a0bac0111ede3da499f87df1fb21f9c80289e5106600e436c8f771b5a14d403d8ec1217a4e6cb248f7f1dba1dcc3bb865f013e581c78983ef076219b42939599060e50a41d482bd164a329427782a1010605d43db8ca309ce23ea1d8d33f0fce24142b68039121e1b641b5d6090d6a19241b593bd0f2d0c762b6844501d63ddc76e846b1f020ec423b86d1063911de43d847518aa02a218ec0570ada1fb44488fe30a5e0d7c18e447592762c3c79f43b18ada0ec2235c0eb16623b72222c56d1eee3dbc36c83b1a75e206445681d10cb60ec462a44438db2541a220c0531d2d10d61af96630a061434733952728dd0ca619580412c3e2d2cb6c801d06522482219c03f2d75101e43d90031279100e2c2833307bf0ef40869442877f0074a9243bd80ba58721b7c05702d504c6008926d01a64402029c053080e0f7c09880730ace2444426856d1c8650ac79f8edd00ae3c4c0dc8f6881771b5c2014053877e101c1b78053077a02ec1a7882f0c0e082c79f8f7f0be23c4c02b857110d606e43f68f691fc60cac1af966481770efc203836f00a60ef47bf8f77017636b401e807b0a6a0ce4212c6e12e460e0c28483d2817700f43be8571027a1b4419c80bb069a05668d185412c7902ee05d8b3707aa151c2a687ad02b10efe203836f00a60ef47bf8425069e181c1058f3f0be20efc3f68fe306725a8a212cf7f1eee0eec7c0441788663a12207c6d91d8110363689464880f0f7c07b836e82ef0fbc01d82a5115a22ac416886b02ee3fc415e85ef0bda198c97d863487771b4c1dd929887bf0f7c7b743f7a5324bf474243df80a604c41ef947907ed100e1b6934087ef3b740dd8f6887eb10442dc85c90bd10f7e02983bd1eee1b6402b856d0ace3e1496791ab0fda1e542f58aa1041a364431843dda21235da1e4c66d2b31014e7b783c900a50f467c287ed15421b64a4391ab0c1e1a921e4c3bd078b1b641b28f851d4e1fca029cf7f077a1b642b68f850fda3f6496788ab07b6163c16580531f010efe95e8f80877b04c476e43bba7721fb21d6c3ef082232a21d5d0bd257a1fb2186d1d722bd04c60398585061a03ac09880e522ea003c02583ab1c8e159c4269385253e24447178e411e7e38fc2318117054a00ec8c443ab80e60c3407585850262443c03d83ab1c820d3c17c43ab8ada556c537439590b20d1a1b9d5af23250dc6aad8f3e864318147bc430d86420c341b7920326de08c41af83710ace2134a1593e51e7e07441118f771e261e5408b886c86e30c841b7936f06be480c118803d061a01ec7b78dad1efe1b642b681690a6a53fc79f85f12516219ca2388f321b10dbe0398e42867f1dbc23b4321861a15b40398f6f1f02390c02e803d0642159c426929f27ca3c4c79f81d10446045c7bb8795067e57d2190cf7f00ba0c842f8918f2c3e3da206bc35f01ad0cfe423925310265962190d4ff1e7d0c3603980e11c850b9e1b386d727c24b7c4568aa120064634b254139906a187a039c07305ce04e418683850dc23a5c0a4831d8cda447218bc0510bf2223418b91d885cf01cc09c82e706190c5e11885d3018a429c9b9430d8dc214dc03d8edd1b5a13d42bf8d8f0f42300c185c5090a36156c31f863906fe539a173c0730272039417343058e96597217cd175001e160c07286e112b202ec2a693aa85cf01ec6d68157a24e13d209cc157006a01442b6853702723e043698e85249a380ca188da1115a22ac45787250cc20c2418887451fe21f5c9b9806f02be3b749a092bd02160de42d3956e85b33f64b52413980e604e47c042d7806a01442b68537115a22ac457886b02ee3fc43eb85ed0bde198ca5492fb00e107166d082f10a6e50c457e844b1905055e0ab8073072e01ec6d68dab1b4e3a5c0e286d31f02336c0c78edc838b055c0e242cd8abe1534a324259a4e630620abc1570ace0274039839700f63da41a68911252a03946d68dab1b4e3c4c76e803304b21b4436994651f010b262fc843528c90a7614e943082af01cc03d8f69069a055c3688dad0da63e0416682c91db90b361a6838501ca160c1e842c98a6e0b0619691a309ea363cb1d85150d3a1e3a0adc16302b608fa0abc5370ada260c4558ff126e63f647b480510b0a3dfc0ab8f81023a564476e93412566219c1bc8163047e17b40adc81d117e17520abcda71b5a260c4558fd9115a2a846d08745069a0e5c2b6853700f6055c76e8ec110d6056c9598f770bd617c401982311e7e5ab4789429d8cda5bda039cf6f0db20a7403942b38c9e0c84a05429d838a2b9c14e41c58a6e071496e8e96853b15b429b829d1b56369c7b4934328f2368445688ab1eee19bc5508ff10d464dcc92687250eee199447087d10b4e4af214ec56d0a6e36ac6d38229a686368445688ab1542400c7f886a50d4621aca059373044b1d6c392864f2b5501ce1128f6f0ada14dc36c93431b4222b445988ab115e1d1443d8aa1200627947f887d721d64dcc6948e9b053a00140198e77056608a435286a306864cbc43583a900e61de43ba864f06c617b4223815f06610ace7ec86d9217a3b04ac88e691d2a508c79f429da68622b443d90eb1d3634a42b688ab20061b646d080690b0a0444a1882291fb242f4ac88e691e7e4d7422f94fa851f0a942e091b684d7) (q (ReplayFast.packedGroup 6 0x16561028121245e2bfa2afc0f70abd162e2c5856d1dd23b4c07b83390be2362c77c86e1054a547c8c58ef106be5b822c5c56d01c203ac02e8f4f03b217c492985810462467c1af928a8ac33b940758f8887b719142b6807b29024e74456856107a7400c36c856d054a05d41a383db09921cfc6fe83d31abd15c676985810adf00f4070805d233e44141af8231074a31f413e45618c8a15b49ce85611e924a447724561915a15b4956455f869e082c303442581ee2d2a185c0230abe15847c7803d00f6109436886d31f6a3e7c07b83391bee0c2c29a80950132148c030838324fd109601e807b1bee3e7c07b833925123ed4370856f0a6a10922b7c54116b915860dd8f8e8a131424b13455f80463e3c2b6807b1dee03ac7cf86d91bee0f4c7da947506ce1f245b088b3060e4f8429a919a87a74dbc0b4835f0a6a46dca79858c84ff0ce4135c6e102b1099e2b686d9273a1324456423b821609aa08ac10b051d008e00b802304fe08ec72592891cba005c1338e5503e21df402b89b11c7618140dd8d0f1a260f4c71981150fda129208ac3ef00760a94416900310f21f0415e91b7092e045460241778ada05dc2c543d38c0a0814090922f2345099e00b81bb1c9a1b8402b89b11c7601ec1a7820b1a2a19141338e3303d62f82133c57f0c0a082c04e804302424c9494980bf07fa095c2a6849b209d08ee02b853716ae2abc97f88af04621f5c915823b1e364c9c7a4423b96ae22ac7ec8fe31fe252a417887450a6e15b49b988af0fae22b44658aaf047208ec02b8645006a4ea4916810b0622099c925427f802e008c13f83d28abb0e94002800b0c2618a409d45598efa440a295c7450e8e14aa264d00315420a9435186a5236e21ac1a392ad0cc2198c3ba83630bda497a1e9c5851c9638a41e98e5d023a05d472643d3802e19142b6807b07a638cc26485519c9a566c9ce44c9a2ea443c02594a704b638ea1e9cd150c8a15b41e988ad273a063c72643d3a00615b4152886b068e4ab42f5845f24d638ea13fc53700a22d5c45688ab115e22d47f887d7105652a4915866d0e8a1544264803500e201bc1838311061205fc80186450b0a156413f811d082e1b4c6ad826a84ff09fc6be828e84ff157413f8d5b051d09fe37080e5070a443c871882f07a608c42a684ef28da24fc13f455d9bf20a3a2acd0031b96156420b86d304d515666e5828e8aaf081423ac121252611d22a8cb5700a214dc45787d7245622b47728f1b09fa3e44465864521163d240ec85f12a6113f620b908b1e91008e00b84fd1f1e008c72d807b0a6e15444c18e850da20c2c7da45558afe4eb4872430b8a4613d43d08d8f0afe0c2a2a8c53700ae00d42b688ab115e3f647f8810b0fae3f8ca22942129524dcc9d4874505e20c4442188f11186175437e85a72b9619ca011c02303763942042d0bd06da0212011c53700461f4c3eb8fd9115e4c2c95993431d0a3d4c118914f1f4d152629b83f689fb3e3c27e8ef700f61614293c4f30a4b0e14291cdf7180513f672d80230fae22bc9a18f9e8047008c7cf41c580ae3a1436988ab26823f640e292b289bb05e426e44f980264b52279c11d1f69139e2668ea889bb16cc6da44d3a84646b2267c39b1931133670d8e9f09932d5c9748022898313dc1f78935168912de6e8957a86d7150402e956712560c9c03d819306d505a601e80e102d102062c0805d00f61614183833b064e0e94939835f01020362255c57f014e486c3ef44a995fe3f94577415b8da6015c2b68e85082e4d0445688ab06f24af47ec8ff10bda4acc0ad852c894b48ec959436ba4ea0daa250c6cd01a20df2008c01118ed127e0088af8893b00448ed449b80225b32247c01125890bce00882f289130044780448580223d1a241c011236111de008936088eb0044934446b80223ff2163c011058d11160088560827f004409f42c380220b0a016c011005911063698039267e3e6c3ef887b2dfa572a1efc6d90ada243c05389c91f3507ee0f18f3e82eb15b4a3a918f0f92403445988f3273a183cb2540739b3a0d7c996405380ae51aa00bc56d00a601cc2208175002e390c0758edd08d63e040fd834b06560f7c3f696a487bf21ec23a92db1e2507ee0758edd1b5a01ec7b4933f0fbe3f64241401780e6014c220817500f6390c7b78017088a014c220807302ea390c00b8f6f0db23da499f87e713ca07ec1838e0507510dae03d858524e62ee20fdc44100e6014c0ba8f6f1c86005c0fd8535063b1b74b1e91a2802f161423d856d002e3da4199831d006e0f7c789431d86663e047b786d9014e1f9c41989052c92197cab89598802f3e047b786d90ada00e499f890f1f361f9c3ef88332b96592400b875b0cc61dfc987893683f71b6423d856d275e541c40c88ad000a00dc8018aa10d4a24ec4358343068e18541b181fa82eb15b403d8e43063a14d46d68f7702ea03ac19c8edd06d63e0423b87ed09073f8c23fc35f18050dae3698f0f1eea23f44198f7f225a4dd489592db04623cfc8808f1282eb0c747bb853500f63dbc0ba833306d63e04222c44519a63b72222c333008236b402e83870763550ca37436b8db215b47ba8f7f2c0e315478980a924de00dc3f3865f121e3e6c48295990eee19b41b54175863a14d41ae8f6902ea3e047b7933f0fce1f244f288330db2) (ReplayFast.packedGroup 6 0x11fca4085591c9a4a442f88f4e88ff15b42c2974f28be22b4801858108fe362c2e885fd2522096c10595791c9917f603d8e3b1b2e55da2e8ce5525223d5a23fc58100f639746ff9576886310dc2c0807b086110de028856d002e161421b864516ae22b445788cb0fae26cc23f94810ab217c4279811d1e6a422c7b044f39e46422c7a7447f88fe01445ab88af0fae26cc2c2811d01ca3cd44178fac88ff14dc2b68b5711563fc49b985d300a222bc3eb89b308fe3cd46c592e11e1111fe5ab88af0fae22b480188cb0c8a14dc2b6908b08fe0d44ae485b32a963d3c7b094131ff2197c15092e488ff15b47ab8d8b1f5910de29b80170b0a10dc279847b1f3e0b9c7da44378b0a10dc23f811d01ca5ac47d7447f8b0a5d3c5838f32886f14dc2c28437023a03944178fae886f1614ba78f9f1f6a3eac9d78351115a2a8480191d525ca0a847fc44319cb637dcabb43f9886e10c413190e88047008c006809500f60fe42e88023001a0254736807b08fd16a62d491a288ff17e42bf90e508fe13322e8c5f90b06439403d85d11c36150436e891b2346097c13085ef91f658f218ec9e501020c722e8cae7031e3aa22e0c51b0bb25a4a1fccd2f0f42468c36e92e70afe1e1c3c085d72b9e1c6204ac00d002e3aec74f92891d763a7c369856d0b0a39b469e83811d522b9c70d809511e6214435180810cbe2554acc40958b0a0e041fc8ea880e71604039400d8046003404a4595837639322b0c5611c9513063a890032cd9003603d8017001a165426045bf81ee4f922d8c1d719a116562b3809d09061a6c2bf85f921ca1a748498aab2252162c02b856d03763d3c0dc8f22898301ec6e08567013a17e4241869b0d3a424ca9a862d15561302006c01700f600342ca45af9d925c5c719459d9c9a3744ac98ee8801b159c04e84830d3615fc2fc90e50d3a424c5559535225200342c5859c8b53150419c963c8b3b17e42b3862d03a254d489483550b3a45fc7648ee90db217022cec5f90ace18b40e891291c66393436c85d0801b0144573858b1e463d3c7cc8181022e0a94006459580f63b946e08567013a120c89480110d363c6c84995350b163e241aa86d922fe2c1c725458b8dc20b2225bc6d10591089e36e9464812b008c00b8095096e4a24369856722523c6c5838e4b044e3e2407b942b270a4f94260cf491f16074466842278da617e42b38085044e3e2a25bc0570ada3e4425b8e5d22523cd40dd8fa101ee50ac0dc8f60896f015c2b68537006a17e489492b11e6a3eb49159287030207a43ea8f61227601d41188594812b005c2ce85af0b6213042de85850b7e00ec2c5803d0bde12dc77480f7067215049c280951de2012c2d444b780f6161408e84b68bdf00f42f78ee91da603dc94f45ef823a57cc7a7458b9c9a047471444c1802e16742d785b10b7a01ec2df84c1022e074c0d8858b0c220e5c2b3964b0ee6467411181588b83159ca9a92650b823bc22c5c3970ace162c8bf95752e2d162e01d83970da617442d9858b06ce21148068b61237223cc8f4813a8ba3159ca9a92651caa17063b983ef09ee21fa260c6d3098217fc10685670c621dcc30886a48983159c7698e3b1b2e0384b8b803d00ba150404982230332512c7ab84c12e8916fe03d8e331b0655ec76445bd8b96087c36985670ada4cda2d8c6d30b0a2b9c4c18b07115a16e408e85b11d9116e679186d3130622b42d8caa10b962f54ad245af80f63b946e085af2af6392a2d7c6d3160e44a478d459d80f6167477c8dff2af639722cecf910b3a3cd42b6853700a200d491587d50fa63fc429685d31df24b8403e8f608b3b213477c80e52c263e845738e5c8b2b08342fc8aab156e07222c5d4751c9905667748c6f1de2056476943db9c72466a135cf91023a3b920acc6d72a39008e00b826b02b2008c1ed8e9f00f616542c5459b9a02300a2cacd3d08ff11fc94744cd83763aa21edc02304d613341ed458b8c8a03042c2810d06ae2cba288c6d91c19139e9448e1e899b4a2475d43db84d6005c0ac864500463a941ddd29d283d0c862c0832086171aec3c88c3684d7008c736802304d6005c0ac86450ada03ac7548e9f1a7634dca40826684d7008c736801702b2008c13584cd1c361aac3228b57115a22ac8018ff129521d1474f80351a6e4c6415291b7068e4cbc0c3817f257d09ae2c284e7023a3aea0acc0231d7104e641488b125dd008e00b830b0c8a008c2b6807b07b6162c1dd81590a2209ac0f8945d0da604e42cd41778b2a152ca36413981ee1df419c86050b2a04e419c85412ce2468c38786ce82731df46fc8f3502ee162409c459b8da2191401e85852e9e0d54302859b0a9a02fc2a091a3123613d4633833b2c79166e302917906be3f8c3f8891b09ea20a4a1f45118ada082c2af9289054a3e84302857f0b364bbca2f85350da21e8448d84f52c5218e4a9f851129cd166e45688ab20063f641a392b308be5982135c3db1f320ce4944826b1f59056600b83db00ae26c42b68f4f0672166c7ab928928ba3d8436881588b370ce407b801700ae26c41a792891ec21b84b5043bb9f12015c4d88f490abe3e2c19c80f7007a01ec30283bb1f22246c6e080570462097455385352e45162e162801687b70f6c2b0858b25223ba407b83390c0a157c778877d03e2165476496af0271)))) (q (q (ReplayFast.packedGroup 6 0xeee29b80a3003a1b4c1dd90b701c6380c92687250aa2105c3be8f4f1eae2b9ca1384fc8aa31b4c6d0866f0e8a14dc74288ad1ebe37c47cf8ae7257a19942f985f511450eee29b80a3003a09941dd819f02b63ba429b84171d0a22b455086d315ce3b04279cee51da6546477843bb9dee14dc74288ab1fb246147cf42b385664d0a0b5c16b1f110c2e2c094f485b701440198181077626ca0a5d479008a159c00b82db069a2c7c94a947703a20c2c26986d30296334413e44d39f5a33447b0430b869a4a542b383371df238a49f88ec885b751e402280170b0a0b6c060810f109a4a7c185974f06510c2e06086d918de052ca8e827c85b751e400b858505b6043c426830b1dde38949f88ec486170c2c219c5371c510c2e36c830b08662c1c1738e2c88670b9c767430b9c4e2c1c76342db85b60c2c2c2974f13063932185d4790ada1b649a18e551cba0d9c27b91872a3a214471d88c506150b6e45989e505b61614ba78e4d1f422c1c2dc42dba8f21b6416d84f72252574c79a8b071cb90b6e7d685bd04fb3cac5838e5482731b9488e401d82c2005c09c802304fa00742b6807b0b0a0b6c02b843325de34f429a95fd0cd215a44d88e8b09ba175c235443385b622ac7ec92b3046215b4859914f1d150b6e16d80eb1cd90b6e2b695ff0cbe1914a098ea882c3008c13e801d05b6005c09c80571362386c02b856d0a6e2d5c55788ab115e08c47f887d726e626cc2e98e8b1cfa18142bf864302c253aa16dc0170272008c13e801d05b62d5c70d42db802e04e4011827d003a39b445787d711563fc445682db1c360e14370856d00a252a44d9866d1cfa438c7e6869d255a3a2c7ee87a909a50b6e35582b11d520acc70d4281adb61b146014161ad5a431a09cc02304fa3ae400ec56d002e0584140801d0502058400b813900f61b841a6864505b607c4597843316ae3454247c4f5076e300a219c77d065a22b4455887912163f6432f8fe327de0d7c1f4965707990b6e16d8b572d4e395216dc2db065a1b841a68057008a15b445688ab115e21ac7ec87d70bd63f8c959835f04620f3499284330416072c0e484992aa510ce72a89b31e550b6e02b89b105b62d5c71d42db865a0d3402b89b111563f647f1835f2cd63d5a140c161002e04e402b89b1018219142b6807b05020ccca4382db25de517c7a78dd10a6a1b442bf860529a6246c26e87a10cd254fc2eb90a32ad10b6e2b688ad115621ac7ec85eb09490a0602b89b10ada0a0445688ab115e21ac7ec87d7203a17ac95982311c9a26cc7a793251e450a06322856d16ae4e74726413982c215b400b807b09e6123c00ec0f7122215342a392d103a20cac1a68645008a1b8421983d5275613bc00e91371fc205e429a81390501007600e805f0e0e0b6a247c2f9091e2d5c714448f865a1b8404e856d115a22ac457900310d64ab47f887d70bd638a402889b329523b24769866d24d615fc247854d0aa21b2423d90c68aa301444d994a91d923bc4769866d2a661a4c36582a127f113ce00b81610c8a13cc29a85510c8a15b4199919b1dd24e74456886b255a15ba2a8c5370ada1542159c6d9056513ce0b080170ada4bbc45684f310d64ab42b78f4f25223ba22b7c8b5105622cc4f288ad1542191436c94810d4a18542b8856f1de21b741a8820b17c915be45a882b116627942c1856e89e7058400b856d25de22bc3eb88ad0ba21b649568e4d1dd201444d984f28ba3058400b856d25de1aac2e8959b065117462b692ef115a4ab415882c1056722b455086a30d4a1de415942c19c52422c71d42b391563fc44569003056652a20b0c161008a01ec16085350a6e37dc72d83330ba23e7c07b8433070615722e8c33300ae15b436c96050b7515762a09722858315241a686e1058115265a68f9e82c301ec0b081698a6a14dc77b8df702d2396a0b0c07b02c201ec77b8df72b250586114834d065a0be46b4816084531aac2b68df51be2396c7cf86d90451137630291d888670ccc1a686e101ee0f3a218c6030d3a111217cc34d05f10eee3fd905c84fb008c00b843104fa39b475c8ebb0c8a0eea162c6d3160e39f213ec01704fa10cc32283bb05890ca67918b071c990b1613e8057086626c426e8f61058a3e841a680f70651137602b8e5d1ec214dc5ab8aaf115e08c43eb860513664c9479a443384fa01147da843309ba3e7c1a680f725a20fdc29a96b10029137619986d300ae15b485e836d0fe62414b04866d0c125662219c5491cb509f62b68ef71df2362c13e833308660d3407b83291da510ce2b68d8b1da63ba4a408ef106a2082c219838f18de3b240f58bd6886708141a8843288ff4a4c21c427d8da615b4322941f116a20ac45787d7115a232c6c5847f1c523b4c02889b31d92081458f854b264a08c413e84dd1de109f61968aa129c2573432f81790d4221ac30a827c89bb07c47f484dd04f911fe2b68585021e11fca408ee888ff38a47788051136655fc764443784160d440a043298abe0ca2218c017086e008c21886450ada161475d86d30702362ca0f8ea91d1622cca40825b120a3ac4a1182ff1cfa2c1c70d932d06be1ae4338941f11662794456900300ea2a8475486d3282621ac352855d1ff110de0118eb90863005c21b843108fe161408e80eb1cb911fe322856d0b0a5d3ca2f88ad1196) (q (ReplayFast.packedGroup 6 0x71602b8317022e09f42b685850c1200cc30c8dcf2e9e372c7d0858d2862071445687c1056a380a30cc6090c2715c411446098452005c6cd827d1c990c5e00b83170452026c88b8ec8862f08a400b82191b36159c04d856d0c12387407c802f1c66467418b8e990ee62a84b258f348c1308a400b821904fa159c04d860926763ca2304c0170452366c13e809b1c6215c62b683168adf174c97343db82961b84a3242c184465c5a13ec56d0db2163445989e5115a21e48018aa10ade08a430482c100d209f436c856f002e0b04583809b1e1109f6a3c80450db2005c04d827d09ee56ec173c1d70c250b06114860928f215b436c858d11662794456887920062a842b7861907b63d5c114860928f215b436c858d116627942b7801710820d7c160936f05ce3d82160c39705810f6e114856f0ada1b642c688ad1542400c43c88b313ca22ac7ec86090c3251e403d801726160f6c2b885811bc255da2b8d4791de10f6e2b686d90b1a22ac7ec856f002e4c2c45682291542400c43c88b313ca182430c807b09ee21041ed83970a8231bc6b084630ae10f6e2a083da8c33026c7198e3b28f21b6400b809b03a609f402286d909ee56ec309c3070d46118c32f834721be1242304c56f086115c62fc94790ace0274884848302d6424cae0862d169e02b465742c185823b4a2b7c56d045208642b386d90b1a22b455086a50ee64672029c56d00a5154601980510ada4d0c36c85fd115a22ac4578da11fbe17d42f98aa11fe2042c3eb87450c9e1a949b9806f0e4a3fd2133c04b260508a6051801d027a3d7c04d8f330ada08a401e80f504ce03aca168ef71f56015c0dc83f708c63e3c7da834d164e40c48a44267827a08a47cf8b4d20823bda114c13d1ebe026c7998e5b045203e41338f8f069a509c7d58463164e40c486386eb2e09099e01980511bee37cc2b681b900fa3bdc456824b1d0a3ed2114c13d1cb63e7c9a186d9115a2a8435186a504521c942a88fb4827b028c00e813d04ce03e43048ed307ee15bc7b08f490dc20d342b846098b0a181e1cb8cd50a3115be6cb8585072e3354947928906be300c7b04267827a03e41339427069a15b42b7832b01d6184c2b692ad0fda22b47f18feb0b1915be2b6809b01f2099ca1386070c12099c1a6856d00a215ba304d55b1ca9099e304803d285a03ac2b682670c27556c77842678c1200f4a1682670ada015c30946098c1215b413380510c3215be01980f9255a1f5445680710b1a0c1c2b7461984ce01442b6834f0c27556ca538f8a8c13099c2c2839719aa392c68a84171cba092c1ad8e2884cf026c20b82668c0f556c7954267a35e3cd209ec2670146007409e8f4f0ada105c7d085f110d6556c4568f990b1a1b443d085170f7504f6303856d0db22d3409e8ed31eae15ae071942684cf099c04d80a3003a182430980f51f123d3c0ef91bb0a822bd410b856b1f31184e2b68f891c9a3d3c308c03b00a24bca304c0a3003a2d3430385b92bba3b4a303c5f10ada17f636c92f88ba32b9c71445bda0823b922dcce3b15ce3d22133c5bd04ce026c051801d1e1216e46c18d7f1d92069c20b8f348b7b099c04d8f2301363c24158809b1c66105c159426781363c8c04d856d0db216344568aa1027a1a9443585f10c1e3c0c6b68d7104cd16e65a68f228ae30cb4980456f8da24c0211fc8e907224cc20b1d2b31fc618d49ee84d505e2058c11f9333103915aea148b468ad3065427ec25322a513ce2d88f4e8993366c8788e28813744a404d44318146008a1ddc1ff24390b065a68f4e852b579c96641699f3e1b6402b80c11a0a4d049478535299a3e3a04dc0a3003a084404d80f50c0e066c9bd819b0a8215aa04dc0a3003a026c07c95e08137026c0b482950a6e0f14726429582d2026c051801d0dba0eea0b4c0430146007410891d1013605a410880431dd237442c180e32e12094414a41698086028c00e821123a2026c0b4853708663454071920f2e1105a636c81690ada16344568431255a0b02218c16901361aac27e41698136010c051801d042247440b481750a910eee6c787a10a9a156c8138e73123505d629b8e5a82d305a4114416b8afe10c204dc16b0146007404d857082d7026c1dd80a3003a0844021856d0b0a47440b58e5d2e9e3e8477c80f500ae46ec1838c6f28d105ae07190271cba37fc2a38f19254a0cec19391f082b731bc9a0409b8776028c00e815b167603e4417816b02ea23cc419959111663a1429a809b2222092471d41758da61a943be8db91f164a24778416b82b6028c00e83bb02d614d404d8e5a82d7460c2b4415b8776028c00e82110ada16142b7815b0a6a05ac0ba90b701c6453471d8e4d0be2067cae3937b12e105ae02b82cb1c9a066c07a94cd02d50b2e369856d217a1fb47ec8aa111564e7416586a482eb14d47748433033603d4a6681751dc9056e36980a3003a08447428417116627940ad84c9216e38ec7a78f1923e6469a0adc26502b51326051801d1dd21b4c2b68e85116624143a188ad1542105c7608d5b099238a40cd84f28adf0eec051801d0ade14d472d8f9f229a03d48dd8ef7060e26d22b7c3f71dee410472d43bb814600741dd856f0ae33ed407c882f0ada3eb4aad8ab31ec115be051801d0da648cc926456987ee3bda1ddc3bb1f6a3e8427ecae70565) (ReplayFast.packedGroup 6 0x14dc0388e5d1a1e0254022814b099208640b0409580fa14dc038815b0146025410c8e5d1a1e11440b0c0710ace274c85e964b0fda1dccb4392bc82b701f429a80710146056c6cd80232b1601c40ad8d9b00e2028c011947900f6005c2b3809b013a1b640b08ef11ac23b2488484f703d205a4769816b212649942318773226905a66b08d7682c31b64038807b0ace02740b085f9090615fc0b5869b1f0a1fb455086a507f258b20b0c071041a17fc36c85670c621dcc8688f8482b701f4ab280710ace027436e82c880fb01c4006815b02d201f4af98ee880fb01f40b4800d013616140b090b72e9e0ca400b416182d2056c7268071001a083403e85670bfe3bbc98a82b480fb05a4006807d002e0584309407d82b605a4038800d2ab208342ff8567216e355c03e416980e2003410685670bfe15b431887730db221ba0adc0570b0a05a4ba780c102b505a6038800d2ab217fc2b3809d0afe12dc280416180e237441ee407d8c5a170c2e4846a80e301c403e816880e301c4051822902c2007407c81ff23c90586051801d045242dc03e8ef70a9201f6051807d003904f602b856d07a101f6038970300fa01c40518161008a15b42c280f9285a47940ff800d0a6e05f44b8407d8146058403e80710ada161429b8e4d027a38ec358843301c6556ca138970827b14dc85b843305960f1472e407d80e204f485b81ff00fa5364774838f0ada1b642c688ad15423b047788c6f06a217f4352861517ad01f685b805700fa5364637407d8b0a4d04a6c974e80e301f403881698a6a028c00e85371cb603d40d4803d212e3bdc59c8168817b015c2dd407d814601c400e807d01f214dc04d8195285a0d3c10b803d1c9638cc05e8e3b03be2baa05ec0f9069e085c05e854b0a6e50b401e8d150026144c1cb81c3216e526c1218433064a0f2c9474195967203e429b809b0ada16147258e3312e20fbc0fb877d095207fc0bed55b1c7501f603e80a300e2007429a819501ea00f484b81a918fe46ec6ae8d6102f9065629b809b0ada392c7268e330866038c85b85b904ce529a0bec233032901f60518071003a14dc29a807d007a03d40be8d0b1ba231fc8dd8195035208ce17b805f09f905f6051801d00fa03d436c91bb060e014a03ec0710a6e16547254071801a028c00e90b700e201f477b4071846608dc03e80a3003a2ce400690b71c5201c474294d91df101c601a8051001a42dc04d8ec91ab6357c07c8397036222b445588af20063fc43eb94a900de01c4175818502fa0c1c13e8ef1069e144c1ea828f0da208ea13ec8ad1542356cb4d82d6846f01f41198237001a028c00e90b71dd20034051801d03fe57c42a5950301ea42dc04d856d0db23b242c688ad15420a74778827d2d363be214ec47b07a509f677881f70dba2bea11bc233001a028c00e90b700fa17447744233801a028c00e90b71dca01f6051801d00fa00340dcc1ff01f24c2206bcb391c9501f65a6807d07ee3e8203ed4d9001b026c04e82290ace09f403e81b9001a0114119801700f6035c488833701ee3b0c6a78e21160e1b4436994651db108ce70e90f11da100360dc807d04fa08a47a7800d08623874119802f1ec21b4c701829d1b4108ce70e800f22ea3b4a0dcc1b9008a08a406b8e1d046601a40a582290ae208ce0dc804500fa08a42b380d71222387407b814b0ace244407b80451c3a01ec04e86e11a1251920dcc07d03720fdc7b041b9845215c4006c07d0452028c0068d9b1c75035e03e827d1e9d01f61148567013a01f4132807b01ae08dc3099479066e0b6c1198b0703721b443698ef31ab25192119c567066e026c6a5806904650b6e114807d01ae184ca3c826500f6159c04d809d26164a1c7ec88ab13063a1436885b11e5e35eca32423781ae01f413e82290c2651e47cc83170373075c028856d022e2c1c4d982db00661b4c3ea87d302161f0403a8ff11b124dcca5483f10e8e168c17786530ce623ac46f85f50a89035e114856701ae01f40dc8613066e244407b8d030467099403d809d07b5035e03e82650452028c06b94790019035e30c827d1f3201f42c581d3037208a42b6837b081a547c23185f50be608cc0708fa11d0a22b4455972f01ae528a119c46303a635546a98eef1d0a22b44558aa120065cbca51964b2c920d1c11b823305da1dec32880050dfe51241f58842881b09940a5437b84fa3e6403e858b03a6045c0dc82290ace02742b68e4d08c60dec9b7920306be08c4436437b8d56099403d8d551aae354c1bd840d0b190dee23181d3115a22ac801972f29460d1c11b823305da00141bd83eb2891186603e861384ca10c22c5c27d062f026c79141b980fa099413e82290146008c0dc81c58ace244407b94790b6239520dcc2650146008ca3c85b11f3101f613e82290ada005c6308317022e07149408e1d005e06e430980510b16186403e82a5115a462474284631f59186618b81c50452005c940856704322c7c07c856d1f16077423193ed0a89162e2b3858a8c27366c228d1171c5110260ee83ef15de512c2048451053d06e60e280170452159c10c8b1f062e15b402b86190c2646743b982b503723e42309c6130c3308a400b8d9b0c320fdc72e4619845207142b3827d18c2162e04e858a838b0714114801704fa445c77446098d36424a15ac6d32499))) (q (ReplayFast.packedGroup 6 0x47453c8f3482c300e405387e7106635e40b08e291a2a058a0b0c54102c1063601c80a70fce20cc2c285350a6e05842198d150702058e0c78e5c82c303ac07f827f1df103fe19c8f0e81030fbc0f9808c80b300bc02c808104ca03fc0ac807f80ae00e42b680a72a0e1f7c6648fd91fe2042c31a874500fe058c0ed95f881ff00bc19c80ff007200342b680a72a0e1f7c3688fd91fc60d7c8b94159807215b46bc950702b23972040c5370a6a4cfc3f387df0fc6401443e8fd923724acc59c82312c2e38cc689826500721bacb62815b0ee63954b1e83ef03e60c1c24b82bd00160a8c0c6813480b3020402c409b8496397202cc02f00b2147c27a80859af23be2040c05b005d016629b802f00b2016e1cb81c30a31016659c8e2880ab13bc3de402f805e02147d080551c9a00347548f890a6e35e202ac00d005e3aa47c480851f4201542208f9e80ab3e247d08081002e003475486d30c16150401c8dcf1b9615b405395070fce1f7c3f18833120a46e4b038f23273e5924b2581e70cc2198c3ad80710bee026c294805b00b204ecb0486b507da135c02a40819f423e24820836f1dd101c69cf96492c961d6c3308663013617dc15b402f80e200bc4df80808137169445c40818db20214038802f161239742a0809b0c1637fc99f887b115a1f8c8dc87df1fe23f643f389e5106600e4006856d0b1e065400b96071e6a079c0b08ef9010207140da866d2b32197c15f41c5802e3cd40f3933f0ada37e46fe87e323721f9c3e488330fbe00e40bc86a50d4646dc0e282a5247e219c330866323fa1d742fb41c5800e016409b96e9026a1cbc1f683b90f8906d62a093b10bd2174c2d98533000e04dc09d827907520ae435141618ada05820cace5d0a82182c99f87df1fe23f643f388330352410477c8057018e0da413285e70c92174c46b853311da0b3c351409b810a01c4017933f00721f7c3f3883301350586060805718de031a04dc56d1f6a1b640ca890e805f01c40428f910dae3704006856d1286026c7258ee50a8201740178f8f0b7a005c0b092372ace3d2404090112719058600b8ee51f221b5c6e096e51e36029c0f387e724de279432f80812aba5662017c56d04660f7c00b802f212d026e36b856d00ae42f41b696fb0fda1fcc9a38bff10f62a8495e89e5273a02a4b25875f074e51ec392887480e30214011809b001a3aec006807102c105a636b800d1a6e15b473690bd06360db44da87f30cbe0c1c48283c90d71058670d9041001a06d4736409b801a3a7a042c09b010a07140b08f89267e1f7c7f881691c9a15046e686dd2a7e13d48d192e7111a137cb1e833b29cd05a62b685370ade4dca0b0c00d03be05840b4823b0dba155436c85410dba4cfc3f389e5045108ee2a08dc10db20dacb7280a7063a1f9a114d1a3010258f20b4c00d02c2161408886d90dba468c9e88b3282c3160c0b4854100ba06a4074901901322fc41af830702c236f436c8b6082d300342b6822900722c2436c84430a6a1b740ad835d02d2067ca4241699caa05a471942299286392a0efc00d0b0a08a42a081df021a1b748d193d11655077e114800d0352150477286dd02b617a4b03835d1de2172436c83ad1d91071604d8085038a077c6e68f9f1ba23e2477481610072005c98d86450fca402411d42678462096c0478f4e8477468caa887732a163d3a0efc085013607142b681df04763e3c99f87e713ca150436e84f5234613bcb1e86d91c7108ee8208233002d08de32f84e484671b64a0841df9dee1b646ae8d610a82504404a8016838b077c7cf8e4d0ada14dc9918017038a3ba2114ce2916123b920efc56d0db2250c72d8e4b00724cfc48787e70fbe20cc0ca41c5a2f605220cac2890d49026e0118085001a39b469c8d3d0136058607490fd067646ea042c161010a06547c4933f0bf21f7c7ec84a4832b014c0b0417d8f16468a0b4c1f307de2f941fa8ca882c300342668e9e82b71e2c5e841598da212aa04dcea9001a3a7c5738e1a810b026c0428f8900ae15b499f87df1fb2031c959835f0462052e36e807c8137014c042c00d010a3aa204ac1a910210216006813d03763a8a03ec91b0ab645e2038c00d1d3e2b9c75440538ada2fe2006c0710ace014c03e8045069a0cdc4888e1d28ee03dc00b800d0a6e10cc0e28e3a80fb028c03e807101460864011407d8046014c03885670b7e026c2c280f925022c4c00685371c9625c471d84091c65014e03e80530a6a14dc72680a300e2366c011833323363ba4a3c8f99002e025403e805300e214d429b8e4d0146366c011833323363ba40428fa10ace46743b992992152592a04ac20d09e50216029807d014601c429b8e4d1b36008c8848dcd0b3a005ca3c8f991ba216c46bb8f4e80a701c403e80a3012a366c0119479002e056c29b85350136014c0a5820d0109052eac581591df10216a3c803d0ace16bcb8b838f18de3be40ac8ef102d20ccc27b81e90e0a199c1568bef20ca0b82029c14b00fa056c03880951b36005c051802328f21b6402b80c10a6e026c2b681d1041a31bc2698f85010a1fb43f98f2b1eae01d480189e5120a4b3ca4380531ff2544c2dd8117074e51ec0028d512d9d052e36c805700e202546cd80170182028c011947902b615b463780c70fe627944208ddb02c23eb204ac15b00fa) (q (ReplayFast.packedGroup 6 0x99403d8023001a15b42c2858121ca3aec369811d0246172c1de81511c36044474288b3115624147f893730ba64ca431c87910d760d7c80c801b00ca04f68aa92728247161405d8265001a016475d811d0da600742fc809f00f6008c2b68e7d160e386c02083330a82017404b819902720aac01685ad04b6048c0398359154247540d9413980ba150404b81ad0bf21604872927329ae51ba091d2e10bba4f2a02cc01d0176099403d8023001a16142fc812300b214d40a88d3d00820ccc09c80858dc20a0404241398666010469e80c1021a157448b84df09e9016609180590039048e05d826500f6008c006812302a239b469e838700820ccc02e83b08247007430580bb04ca01ec011800d027a063409c8d2322121b840ac888d02e6048c04d838306fe098c81196431e85048e1a58221024610043c284c2827302ec00e80230272099403d86d1070e1554b3d888c82730074b10838501d6008c05d826500f600342b6858d115a06dc0e28da10cda04e20e2ce191c22075c84e972e831b04f400e860b0176099403d800d031a348c37081590136170427a418d827a063436883850176099403d809a831b04f407580bb001a063473e41b7870a15fc3708387065a598c2868503060a096209ec01d0176008c006856d1d521b642c688ad11662a84801887913ca06dc09e8e6d008e1b64b108eb1282e3a2c27b82e6827b06dc2b6800d1d521b642c688ab1fe222b400e80bb004604f47364195824653dc23785ce827b1004110847b008e15b42958aa10db21aac132807b1a7a34dc09e886b0d460e1c2f981950cbe501c70d8333111a0b849398027034106de0068ea90db200742fc80bb04ca01ec011800d0b0a06dc6918e6b021a39945838e0f00820ccc2ae85411632245c27484df167a0e645ac41b7803a02ec132807b0046003469e8e7d070e2c1c70d804106660174ab6888c831b2c1c70d401d8176099400e413d9e3e3ac205dc13d017646bc00b413d801a3aa409e8c0f002e003405d8d391a7a06d470d413d801a3aa40068e6d027a005c05d8023001a0e1c69e8d39031a39f40cf8047232a08542e595d907fe0a5400d8cf2831b02ec2c1818d268622bc3eb88b313ca1b640288537027a005c00680330aa201bc7458179048a4e041018299003613bc8e6920c832b400c55086a310d61a94a0587250c9e17d48bb413d801a3ae40068ea9027a06520dac541012906560c680bb0d56008c158800d1d520acc75c418d801a39b405d8023002e003469c8d3d034e386a05dc0bb001a3aea05dc017001a02ec1cb8c610a32063429b8b391c3506361fb800d1cd9058600683f71c1d02ee00b800d02c205a400681511d5200340c68051017639b20b4c1691d5106360068e0f097a385a0b0c023001a0634011800d02c2478c70d41619d0a22ac7f881610ada229a0b0c023001a05840c6c5350a6e4d2c70d4161801a144474288ad1542400c75c8ea9082e3b047458eb126ba117c1004159a5ce39c202cc88d25ce08c42e996ed2565008e006802300b23a7a08ac11703ba04ea06bc0ef261900be0cb824d2741008e06b8059004600bc00691af1d75035e08a80d700b200d40288537001a15b469d8d370da63a149a0953728662bf4455837906ee0c447ec8ff125664dcc0ae85a7247904560178059004600341cb81c30a3239b206bc059004600bc00680d71672385206bc02f00b2008c02d802f072e016401181c3001a2ce470784e7251e0d7c2cd4059805e016406b826500f616140ac882304d63b94370811482b305847c7815928fd058672583390bf2056487b898b1f163c6c86a85cb097105667258541072e158402b818c829300c429b805721d605243ef887b0e8a042c6d240d780b200bc00b815900b236fc6dd802f072e336c06b41599dca0e5c6308519002d01fe370809a80e3525c365405980e2016429b882300fd0166017807100b2056402b80390ada4cfc22087e70fbe21ec3e48fd91fe222b49598231032a005c0f792ef2462504429a86d102c20a941a391fd10ce117c08985eb039e16a471d41618ada058472e4195a67e1f7c7ec92b304621f9c3e48057007215b459c82a5068e1efc433845f022606dc2f581cf1c75056672d854100ae15b499f87df1fe2058208ac385013715546014085867231ac60184f5076e5c8a038c059005e01c41328585072e335404d92d91dee02142928fb4813709942c2839719aa4cfc3f387c9010a46dc1af809b01d634546018e5c813735846018ef8810b161408e84411ded01c602c802f002e2ce403880510a6e00e42b680a70fce1f7c3f187c91fe21f5c908940726e601bc18883090e8a057c1cb80391af20452038c585072e335472d8e291a2a110404d40598072029c3ef8ff100b201ec00b802f0ada021402b882300e205642a0816080e300e405387df1fb23f8c1af882300ae14d4038818d031f3454601418d8fbe3fc42b6816080e314d401c80a70fbe3f64959823100ae042c91888230fc646e47f887e71066182c2b685850dd60584a7c8d131c7639744b8910103da01c4719416186721baca6996db2c7219b439b95fb0a65021601c80a70fc61f5c3ef8ff10fce1f2402c807b002e00bc1cb856d031a058402894df2422501c9b9806f02160c4418487450ba605e40bf80850d560a3a042c585010a) (ReplayFast.packedGroup 6 0x3bdc7d58e5b02ea07cc0f681e100622f2c79980171ebe3ed409082452416067ca65857f2e5a071a05dc01d00b205cc04bc01f003a15b42c280970a6e447c4d587df1fe2501c33681b72e9e042c77493232302005a04bc059003e00747268e5b1caa02a43f38833081d016600f801d0046042c05d81f503de07440f1801701fe011c8e880971286067c02c40ff9c66250c79140bb803a007c085856d0b0a03fc084801f003a008c2b68e4d1a221b6405494110fbe005c04b95910175042e7cf89431cb503fe00e856d0b0a03fc084c537264626ac00b89c32e9d03fe00f801d0ada393471986d9006e4ddc1ef80170177270c72e4097808e38a468a8e3b013e091490581212a32154ca4d8191033a021624d8c1880e7067ca8c401f803e06cc039801d0046003413280bb010a01cc2a09606810b007c011832b0a8259c42b68023003a007c1cb84bf00e60214b0e832b01d6150404b805f00c2068c32f80a924de1f7c7ec8fe306be04247b680ff0efa31b427a8fac8213148c7da40ffa8221b44b4c94e2812f3bc477b877d24ee3db2042c073003e008c195834b2d2901ce00f81b30046007c195854124ee008c00f801d00e6079c04280570ada00dc8fb898b0fbe08e43f39231065600dc0858ff11066219443386a70da21d6cb6d866d0caa14cc3a385a70baa22f446f8779114101ce0428097003a007c011832b1e5607b487b86210fbe3c247ec92b30462181448d86eb29a601cc79a4085812e007c00e80eb1d923bc401b81f3014a1f9c419801f01d635841cb84bf00460cac020854101fe021477c4097803e06cc00e801f0212079c6c1809700460e5c25f832b00822cc479a86e1086a043600e856d20363f8c00291be812f007c04b81b28213007c0d980970046007c1a5801d065602a416c87de812f007c00e80eb1d92262c3f388330f92007c0758d610046150407f80971df102ee0f780ba81d348044c540978dca0e5c25f832b00820d2c28a966306be0dfc1c18343054249fca3e93a2803f008c1998097003e0074074819b0212074402c92351f3d01660fc81e300b1042607480230666025c00f81091f3e085491a4109812e00746e8801f01d2066c0118dcd0ada04247cc877d01521f9c419964b036a3e82084d5191e9e596c054409780a6007c074802306663c640cd801d0db2008c02080970a6a13e4aec8ef71eea3bc42008213274d03a6011801f001a100a04bc01d0db215b422193af012e17f48e58001115a22ac3a28aa120063fc435186a5296a502c112852c817707b40ea80bb1f5648dc7ab40bb83464f64a8c8494812f00742b68108812b06a42f3407b805619e2039c65f24dd007e00e8023003e01ec6e68f231ba207d446681f303ce01cc7cf407b80f6014e029801c80f7007c0e880230082007403d8dcd1e463ba46e881f5119a07cc0f3805d1f3e17fc7cc80170486091c074832f23dd01ee00f801d0046025c03d80950a6a4d2c6b08ec91aba23340f981591de101ee00f8097003a1b640e88023001a15b42c2801700f621840f38ec91b06017405d853506663f848698199035a043479a8367080e214c45683a704ee4e72086d2751b3e2ee205dc05d1b06007436c80230ada110c9d78005000222b445590031fe214bc33683330176587c86981ad1b2902ee8989516812f0074011800d05fe025429a934b1d9207d477b4095803a15b4221803702c101ce0c68f98803f00742b6801f00ae01cc7918037014a47dc3ef8fd91fc60d7c11880c1029631ba039c0bb003f008c1998041003a00342b68585003e025429a810d1b9a3ba47918dd1013e01749a58037012e02940cc81ad0fbe21ec0d38fa1273e17ac09c80730556096c2d6802c834f01741998041070e1b7493a946f17721e8c26f87ba821b025429a8023066600742b680a90fce1f7c4198ff1021a4d2c0d490d30096069c77c8fef0cbe179c8b59598834f35746b081b4821b15b400e80950a6a007c011833300d20ac40068585002e01ec0d381c5021a5c04b6e81ad03b605a477c41db9ac2442497391a309ea22342eb90910f025d6463382d0838b14d436c80a910f622b49ce87e713ca010402e8e790666027c01b807b0fc646e44198139055600b4351865f24f1069e03d8333008201a41588ec902720e1c0b48f34812b007c0118333008200742b68585036e37347918ee927ee5d3c1c38138803f0074011801f0a6a069c9a58d611d923ba477b8d5d006e0f7c04a8ef8834f0074011856d0b0a005c03d81a71dd23c8c6e88f9f00ba4ddc869974f033206b413392751f8d069e03482b10db202a4a0887e710661a940b4877323463ed200fc01d004615b42c281b7003e373400b8f231dd237440d3974f27ed007e2b6801d036e3c8c00f8f9e836f1b6440c41b39672005a0c6c159002d05ce0f78123002d05a636b836701521f9c4f289050f920e94a3d95130d764d749b686db106d05868208ec882b3091c0a8c333008215040d490d32746018428783fb08b9048e0fc81f503c65c1c79540bb9c16007202ccf4f2a323e6200ec0590246030400e80bb001a05640a88e8511563f64959930b04623a2c88082c502c1056602c802302b20cac0b487ed15421bac47c94d282d3048c94c805882b3048c02c80c1001a05a202cc00d00b23aea091c00d1cda00742fc80590176))))) (q (q (q (ReplayFast.packedGroup 6 0x960128b2684072884b49420183fe4c1a0fbc047002d078622f90da83bf46fc06341db83ae08d466592f0838f010c07c95ea810343ac0c08080836b0924b0c41a989c604220b8d49902e1022e0ec85f1011506761969678831f21ec3a8957d26350626b63849a821346b43b6810882e31814a7d90c723d905b62d9862482b7335403f408b811615620a8c6050aad05262a5926a8117118c468402786a200f410e84012afe4b9416e80270116053a099c6d529da0db447e8c491081048e5ee80af165103d626d84df29d502de0068eaa81230104197809080b3016404dc00d1f3902560068eb680df5bcc0534059801a01bc02c808718fe017c07a91bb064e15040d4803d17e215a2037c0590da201bc7d990411d6e3bd41b68577165a25ec32f83072b3219b435c8901120e21ec3fa8b1480df1b7402cc00d00b203d404d8059016e06a46cd803d0a8235ac0be8bf1012a1c24399806e816f06a407a803d013a442c813821121ce02dc0b6835480df15043de81b511f605c202ccf9d00b201bc8208eb70266056c0914133a0823ea47d981a904ca3bd409981d12de602a2099c36d0daa04cc0f9818e82671b540348189217a0db436a87ed0fe62a844f2939b00fb12341d3405980de410403e80591d56375409985170a8205f43de96290f1223ec0a8963882673ea40fc813280b34104037838f03520994034805908f6145c0ce8e6f1d7e1b541b68148833b0e3c0e386470daa05266728ce1173e192c22388dd26ce416c20c405980de41041c7835900b2251475f40599f5241040fc819d00b205240e3ccd31df904ce8208eeb00ae3e942b981a91f521df40e38f2500b21f9c3ef88331fe215049d886a70ba6197c09941c7a0823bac5598f510be2450c320419d833a3ce43be8ab301523d943f285f1201236343114189984606245bb419d815205263f3883329d901be820857f0aaa01bc03e87a1024657dc166814882473e8c77d8575033901be4e1806e80fb12fc6b18cd31a7d01bea6c806f0256182c116806f208215fc3d0807d0ab6246c1ac812b0c16048c8b8828b15d501f60a4816902724252037d04100de39fc7928cd31d9501be30595bd0aaa15fc0d490410f4201bc28b8213212a19640a9825323260522037cab3007e06a4132806900de0d640e38555035241040ed807d2ca20e2c214842105ea466203ec07d050a45c20edc29122e1071e5f08b6f031306243254153880a054a0e2c7f52775026e10b809a831b0484b0a818c82db06a49078297053e142c7339199058605b419741b78fda03220dac7bd09c21eca0d9cc9d073232fa0cec19d1d79069e0f48b70833b2fe477d419b8d9604e4825419586ce101c89141918aee4a120c7c38f17e502069138080812b17a4b7a80948213042481780a108890566ae08158803b076400e418da7e606520bac72302e905f60cc961081731d3405c4175830e21ca00ac041002905ce21f8d508033112c00c41718a1614740d493a282d334cc0a441638b5646f20b0c0132aa5048e0918fa882bf057c6088bcf07322fca0afc15f073a0e6c5e4415f97860e7c5f74159a18e52ac81741538b9a054a0a4cc0b07161b32037c06f1f5104e627684e90d99048e0918ebd03ee39fa091c1f903e63cda086c283050a0f52037d66700de3af2085c7eb018d04263b791ac81ff0c1c03640bb807e005a039c3ef03e601ca04dc1a926f5025e2f881e3201501ce640813a80e308c41af8070803b15d402b801c80df07947464059806e594a029d47f1ef9008e1298916803f01741998041070e51ba00ec2350619005e05081210059003600b801d001a250c01880510a6e008c158856d0fbe1f8c43d8ff10fae22b49b9940721ba01bc742844b05d6057c18a823f106d005e00e90eb001b007c00e800d012e007c00b809b0019005e00f8e4d00a6003602c801f003a008c714800d1cba01cc05d8e55002e1f9c43d8833115a5924742832d0b1102ee011801f1c5201cc0068e5d18725ac2039c01f001a39743698e2900b2007401182b10ada39340398e55002e1f9c41987c901761a9206bc2e50d2902ee0b4848726b901ce00f800d1cba393423d86d3003a008c158856d080e05a41b38853115a240435d9609074a51ec1d3941f0ce20c6413b905326a1003600f8e291a2200341c2818e802f4b6c87b912b1c66005c4728e3a801b007c02c8e291c9a05f436c800d0b0a0d6436e8b33066a044202cc01d00460ac402c807312860522039c01f1cb6016400f801d012e007c0398e4d01373444370810d06be026a04bcb311cb901ce011801d003e382c0fc81e303ea07bc72a8e3b1c6601cc00b4059803a008c2c28059072e335404b8537006202ec77b8df701ae03fc08496251f6904260e880ef223243fc12780db003605c4122902915d103fe6fb8585072e33544d586d304963ed206bc0bb1dee161402c839719aa149a05dc01d012e14dc02c8397004615b49918017017607e40f181f501ae3bc476980731d91035e00e8059072e025c05d85370ada4c8c00b81d10246144c06b40bb803a00c4028853700460ac42b6911f0fbe1f8c7f887d726e6501c86e806f05d6112c0af8315106e0e442ea85ed10cd025e2c28059072e335400f8e290a32007c68a8585072e335408e816280b3007c00e856d00b2025c0e880bb1f3e) (q (ReplayFast.packedGroup 6 0x5402980230066013436f853b0185008e011807f99a6026a011c04d00fe1f9c3ef883305920b2c8a585750dc215fc43393990d4e17ac2ec865f00464dfc29a968480ff00cc0534061802a014c0308033009a0f7c29d821b03320292030c2d103ce0184705809a80c300cc1688181009a262c3f187d700da0c1c3ef8fd71fb242d415192070a6a0b2c03f405380c203f41f2801500a6026c165821305ae01342ba91ab259e17c422f83390545014e165821305ae080415182cb0592014c0b5c35b050103f600a806101fa05ac75c8ea9009a15d4a6c880d1d1505ae1ef809481fb58d404a406181fa005403480c102d6080c03040c5a55e11b2030c04d05a20604168806105ae07ac2ba92490546181427a891b09de08c46db80c480c30b442ba806082d703f400a80690182080c04a40fd879603f400a804d0aea0b4403082d724920a8c302818105960b24019857f072205ac3e9846d00da14d41a5416b8aea1b842bf804d1fb23fc49cc937f2226174c29a82310a66245c336921680c30b2c164809d0afe159c1f883d502d60a8c34d8060879702541cdcd391a7a123c7b9420181f215fc302824903fe0804011863f18e2144c87d40c3814e1f7c7ec80c28723095c510434b860e01fa141d6f10a9615341cd42039ee65bc42b2810680ff181437084dd123613d403f85d904ba146c086cc0d0d2d014e07c86e10afe0d34196891123ca54241e7810d0a96080a00ac0151c66014c72d83911c360f2c1c88e1b03ea00dc16e857b0dce0d2c7218ca127f614d414180aa869700dc02b857505ba492498d8e3b0fbe18141a5439187ca0b72029c2dd0af617e40298e1b07961b9cb2094091c8614d4b73898a80a70b742b1857b0aea344468a80fd07e2084c7268e3b1c86014c1c843f1877a2aac1f5c69d0c110f962b296f087bf15ec8a0434b8af64dfc29a8070867307fc63841db8f421b942bf8c0b2ced0186849953503b500560308014837702a40ccc7df1fb20d2a00ac01502d31b7c2bd80c11a6213d43d0816880c3066400ac01501360184669809480c3005402c82d100ae15d4166806105ae4924151809b0a82015c2ba81bb1f0a0a043f784dd0dba0ccc44982458ba635ca030c09d05960b24ad44015802a018416683df0129018659c82d0802b0b24165854101ee00f4370833900c25b8c122801480e315ecb93854b0a9a01c21efc98b035b1f7c7ec8fe306be056e1cb815a80e3015c2ba8fd91fe24acc0388fe283331b9c081857b0a7a0f942a68397097e0ce4b6c81ad033254fcb5f43dd89ee1df424942df822e074c9ef422980ae15d47c2946b017a1fb4183865f20060b7c15092a280c30e5c66a86e106721504b7182292e46018402f8e8282d315340b443db8cce424219fd5c1067e11121e9c311054607943be832707a623cc43b86a50fd2124a1eac09d0ace120a1e9c3652c450e6e2bf86dd0f42246c1cd917887a3546414391248187030cb9343cb99a63932141c7df1fe221ec2a68283243218d21e4c54d03350f162b1848281fb1b9c07e43bd814217fc22243b981f62dac5db817904f209ca07ac043024203d410285fa82731ea42a6854b0a9e15ec24f813906f90ec60dd8298875b2c34581839f16150e6e60590a284e72e04623827317750e5656a80ad171d0e4672a81bb28f2392a1c5c20b06a22f7a1a5d0b10187153437187a11246030c4e641db83b60c42122c34b0489022e04582a282a315fc0a84387a1da1fb21bfc04d06d5077e05181ef092900062bb83752c8e001400081de82170dd4085414d829a328a1bdc37517ed0de695687ed25e10dde02c82dc86d30da401b8e32860b0db436a90ab0d4a51ec1d393512176536a0cdc30503350dce2c184a082cb2fc40b24073806e01ca00fc489003d0dbeb1b831085071fb4448940c80df01bc141436b8aee3ffa08dc11b11bd0da60378e4c834f08341888369034d0d261a480c886d3159c20887350e7654aa1aac05305450cee029828e8217042c23642398dda4e3a029c1d7047100360068052865700343234329801a31d2193c00d1a390c76006872a863700347c14319801a223a18bc00d1a2d0c560068d18862300347d4430d801a34fa184c00d1d7d0bde0068d8485e3003470342ef801a192a176c00d0a710bae0068fa285cf003475e42e1801a380216ec00d1cb10b6e0068de885b300346f642d7801a3ec2168c00d1ef90b3e0068ef4859b003479842cb801a37aa164c00d1bdd0b160068f368587003471a42bb801a361a15cc00d1e490ade0068fb2856b003473042b3801a3eda156c00d1ee10a8e0068f5c853b00347854299801a3d2a14bc00d1b310a3e0068e3c851700347a84289801a397a142c00d1c890a0e0068e4e850300347c6427f801a3daa13ec00d1f2509ae0068f1c84cf00346e14259801a3bea129c57706ea118cb5980c6849f1bbc51d418d81420632125c35f00fd091612283d4841f0bc43fb401581ee4b441a6801483c30c2c107825b03c2545a123c5c92b59091628696aa848724e45034217842e516211fc57f057508ee17a8c18841317fc10484748473118c11a84c10fda4bc40048007072908ce98b85e484531d2c380870d0cd61a42112c5670bfe08345a04215865a5442109c56704324674b8887330bf202742bf848321ca0dca014c7490051) (ReplayFast.packedGroup 6 0xe3c591423f8416465a114c26b086e0a720e2c0c1021e08441098229038a0a62114c09b04261b541a8803d0451085e109809b0daa09fc02283510451084604d85f10756084a0ffc02d0559072e10981c58a82032a064c3650c0a4c9c935823108be0e1c0644135807a0c8c07b9722824f1bac28440cb82de0dd4059802d2006049c06582d0824f181489e926a819702cc1ba9003236e032c135804505760bdc55086050c160d0c1a282a108be04d4188820b06a207340e58125024e09741728b67242a0f6c57b41358efa04cc76086a705721b4432f9212819702cc5508375200646dc03a857701960c443be81330d4e0d0c1a294b50cbe001400582a1054e0aa4232846110d617b41408045026a0fa4171834d013504d60f5813b026a16dc0bd818305b20cc20dcc0330371070e16e855f013506e60c092831b11032e05980c1041607ac1ba9003236e15dc30280150c160d0c1a280090542117c43581cd0396004c093823101961fc4414828106a22d9c5eb838b071e18342af8fe705b906de03482cd013606040e1416f8fda4a620b5c235255a06da059c00101290186090820707fa11fa016c16b005a08fc1bb402d809a05ac1098061000202542a3854b1aca439c00a81c50c7618fc3c8802d0372026cba7836d268d00b62e9804d00d2084c00080950aee153c06082a30be24ab444f87ed11220844299950501f219b429a9111059a05bc01981170f860a840ff842d0a0e019c14d80b3005907fe16583250dd61a5a0e2c16b0462092415185f1038a084a0b5c061002a0004b7785651d76386c02696351d520db436a83ab268e17c43c88e8b04920df2030c0610a76000400a816b1d760184b778e1b009a15e42cc9727020a1b44754836d07564d1c2f585f10f2218fc1248e8a82d7257c030c01500c2026c1bb82110fda2a841098001012a06b44f08311042e0a02030c001012a03e40b58061054505ae0ff93830775018603082cd0002025407c891102d5018600a800104960184126809525ee026a126c001002a092c03094612c6a3aa2125c2b728c23aea030c39700c20e5c5598265049a0ddc151824b042109360008ab304ca518470d8e8b230a092e3f687f31542400c4f289052bea0c12037c0a91fa64e6a000c001002a01ba10dc13f0e621ef41e08af680df084c10d824b006248c42ba804d0af201bc79a8f6117f618147da81ef23ee08c4864424b8496397210dc21b042658d41264283820e4ff2125c24b2d960a0a0e2c375038a4972141c001002a09366698fa084731eec71b87b2818b1004188406f80de0314000821b802a3e02074c6ed1a610316074824b002a086c1418563018a093472e40c5802a00dc9188f61050617fc1258579018a14d411c4283802a00dc9188f6100ae15d40f3824b1f6a4c6c8fb87df0fc608c47f887d70af218149bf863b0a6a174c299866d2d9639740c0806d060e1bb434b40e9802a030463780e8849b040cb4b424b802a000415b421b86ea03a2108c213230a026a037c00100de084a07fd3ff0dd2471c146829302f203fc0af406fac6a084400a80c118de01ba108ccd3002a58d47d0406fae7a01bc2bb90f90fda21ec8ac8f9f00de01343f0900080df084410d80370d5601bc11fcb3905b9086e1088213802a0ada108d635002a084cb7782111ca5084eb77963502560da2108c0371f7101be02c806f056908060fa81e3053905c60779303003605c20fdc0a903361f9a0e3c281061e2dbc2458bc082470c4409182b683870b740ddc281061e0144b9841ada9da0ada0d0c86903370d9c36a883313ca1f247f783a51ff2197c5f1419980860252096c12d0501021604f808482d317c492e41518daa3dd2001c3672912000cb1b41238daa53b4a9095a281fb1b54a7684f72a4503d6188822f09ee2bcc7708acc81434f2c188407f8dc6167a00ac6dd0029017e09c805e80c35bbc02c405f8af61e844a38922803b07bc0fd4015803a028c02f805300be3dccb7881390a9a152c2aa853b003a028c00a80c109ea246c491823f0332095c1db85c72ec604840508c57007e14840a7892b03a2012c0dd405f803a01fc02f801d050206b499f405f872e335400e80150aea017c16e824b0725017e2a0832d2d3256f42bf910903462d2cb0e84f900be57b438c91930f4e1b341c183af01f9014eb78854d0a963dccb77892309ea171c48d401d803a014c06096350505014e00e8053012a270c00a91291566026c1e982d680a7005400e857f033e0e5c0e18095042203e40e392f722224de414f854d21ce0934b4983c30335007600e8169003a00541688095013644a416b8053062213dc0f88061054608d415183110efa0c9c6d7955a80c3054407a82010162048a029c0150086026c060821d03421a4c22f92ce803b0074b86839a803b0054168809522520b5c02982a300c20c9c00e4061802a20bc16582c9091d014e2bf82cb05924c9c12b80610242081416582c900a5080610280f515e506868d184f50962141405f854b03334764866891a81fb068c023832f20760efc9d140a1807e181409080a10afe1a4c10396ad03420f8c24d819a8187150caad4071aab60a62030c1510a9a076a029c6e100860d3c1fe80bf2d260f22011c54b245d005600a802300a639f416686df0a7601c4256405380460f94166402380c2))) (q (ReplayFast.packedGroup 6 0x1c40758059013a0b4415b974f032a13dc050409d8196003403880eb00b20b4415b82a32e9e4e341b381d52b6e1f9c809806f003a0c4441987c9060e1dcc0208fef1ff218bc32f82a12b29007605e8280801b00f404a800d00d20274064801d017b47fc15b401d80e203ac02c801d063602f4aa08310819301c4075809a801b01c4075809b00d2027415b80c901960d9c03880eb00b2003420387e7112224043e48ff900120a042b983330a8230dc62680b2819700f404a40c9807a025415b8069013a01c4075805905a251fc8968169054500f603882c900ba027c01e84852af5031e06382d70ace0b02063c071240608c48ee929105450306ac68070817b07d418e40b9829251b204ec0570565022612d972880f709440cf939680ef205440987c90fca0e8c1a340278066009a038c001059d015e02b807100ee000477682eb01da4ffa03bc00100e203acb65825880e3000414480571ca25a2c71540579cb60b5c017805700821aac02e80ed0b4232d202bc02f0daa0e5c355805701da14fc2d0919b06ae1ba459940578daa09f42a08367236e1f2480687e710a24cfc1d282e7060e466a017c0011ded00560768f20800302e403b8001002a5cf404a4015817a00bc0388311002a015c1b686d50aee4e9496b91a911e612043524071802a00bc36a85670446467470490bc805f159cb898212804714ec0154015804602742b3971301360b2404e8cd500f600bc00a82dc805f1bac093809d0046159c2fc8247005d005616886eb013a008c2fc92b10622015c8948089002a01141a6947700e2094c14e4071813a008c0229477062201c40444015813a008c2fc92b10622159c12391290112104400a82cd00e303041514015813a008c89482cd00460274555820d22520c4400a81e903020a041f781a715de1784aa2807080f7049c2a0817d026900be70e80f9008a00bc03d83252c7103060ee81170302064406087ed00ea1d446c4847d05bd030611a8db7032102f62bc85672131027604e8001016e02e62bc9403004502ce12285e2813b02cc04e80228113008c00a800101123abc0008015061202762b180e8811300547d0970d0425008e044800100463ae2044d74100ed01ee10c93050bc24d6a03bc02305ad01c60d793f5084249f2016c6e90f7500ae3748696804f060409b4023804e5d0401140278046009cb65802d002a00040608ebb1a7234f475485770dd20db40998eb102fa58a4b2688fb200200ac3f9866d120a533a016c023004e5bbc0008e9680571ba4b6d40278002005475d802b0002009c69c80150046182c060857700e2013401688f280e3009c01186ed0a765c9c87380011a72049c2bc854b00c20c9434b96850cae426c8e19635002a030413189cd0c7649f43cf85d70172108418182fd02ca1c6410d81ae80c317640b38a20809b049c376853b2e4e439c2a585792c6a0e44b42865f009a01840d78459239101864248163238d0136376853b2e4e439c09385790a960e4419286972d0a195c84d9635024201ec023963d2c721ecc3de962f0a2a050c86397692e5100b609386ed0a765c9c873854b0af201347ec8ff1222608c431d8a210ba60c946b9402b8002009c69c80150046387c68085770a7658d43768e130af25c9c2a582171c220e44093802b064a5a1434b865f0cda1a9c4798ff100ae45a49cc402b8ee61df43de85151c31009e011853b018200b41414023816600b41688213042e0a8c0e580230622084c01382dd009a0dac140402784260dd40138045069a05bc3be8aa120061a9c1a1865f0429008e1688023004e0e5c1098577019614d416681c3009a042a011c02306220b44044809d0086009c41780f7043a0d3c05f854b0a9a02f49928121039a117c0639293072e335410980150182032c03080712b7a01dc202802a80c3010c10e834f017e152c9498121039a153404e81531b6a053c2e284990057439c23781210e3201840c482f300560abc1e686870cb9031e11882130aee12741508375069102f6109821705320dfc147408985a2022410982170545022601183110086087420080718242084c04480ca8047008c0f882d08047009c109857700e21df41b88205024211ec2128285009a0dac011827e80e303240218027042615dc3be80bd009a043c1ba836b018e01c43f6834d23ca2a848018bd70d4e0d0c1da8ff2821f032402181210efa043a011c34d163e008c5f4410f88f6009c1cb8cd5013a084c00a80c108e2181412e82572ec248bc8d6870b02d502f6109877d08f6010c013839719aa027400a80c1017a0484087831508e2181412e8257245e05ae0c4837a821f03dc0bb40bd842602f401340c9842608142bb8354817b15dc212833a804f084c0ff81c50aee032401681c504220c4410e821303fe1b540608015071e0db42bb82d102d64b5c05e88510cbe0e9c114810f004e0ec2114caed04ee2cfa108c21103ff084c060832b038a07fc09082050c0a07340b7845f20060d120ffc21301820cac2bb828b02d607fa10bc5f10aee0de43208007102e5af20e2c1c50622026c108c2132df253b20e2c02d05a2026c0e2821306da15dc0b581cb0545071604d81c5005a084c4f0836d0aee00540608285021e0b0c0b581eb047e0a3a0e2c02d0426026c1b680150182084410b81c5045207ac11f829906a2) (q (ReplayFast.packedGroup 6 0x11120a4c143024a0034166839705a2005c04a82dd00e20a8c00880a303a602b4111835109760b5c1408149061e2c6c59086171639050e00b809502a601c2092c179072e0b4400b8095001a0b7403882cd0286096c3028155114a0724009812528ee06bc9fa82d7084211540b081eb038d05560a1800d072e0b4400b8095041a082c16b87fd09ea048a0a1c00d05ba014416682d1002e025415180110146074c08b822302860b5c27785f109ea0adcba683670ae64af4ae5812d23161f543fc8045054206e20a9d08b00220874051414f80e203940a5c01701290526a26845b2dbe06ba0a3c2d10286005c04a80110146088c16b800d05ba08741668181054601c45698b93172a185c13891dd16f620540688833072a0e743524143801a005c04a80110146050c16882dd043a0b340c0807106a212bc05682812dbe2b6c18781af08b62c5a0a1c2d1001a0b7400b80950022028c10e82cd0302088c16b839700e2160416482cb0286051c22c9655035e10bc2ec8c1923ea4a5a0a3c017012a00440518223043a0b5c16682a30be20b6416d82c9059632ec2db85b5029243cc0a384a7195a119c23495b10f424244661864d1101052630b8cbc828f0adc2b9954e82872e4c5c884b31736185c5ca40a380220b4415180a3002e025400682dd05a20c44151839702860adcba795b682870c4416884f7054601c40a1831105460b4410f82cd00fb060484e972f104a09ea008c2d10546028c00b809500220c440a3832700fa3b042f8884a828f0e5cba786d106220a8c0388581013e0b241658159064e2bc45ed80b1044e050e16b80f588e6556a008c2d10546028c00880f52e9a04f68d184b109e903d600682dd002e025407a8281061e1b4416883972e9a2f04575813d017e0664166944d03022dba09ec7a100e215341b940f585920b2cad9974c80230b4415180a301ea005c04a801106a244bc16b85f1056e15cc99a877315ed004600b8095072e003416e8071050200d4187813d0f4244bc97686dd179e2bec617972b0162004423c8c070f262504838936b185904f600682dd025a0ada07ac0172a6a0252051c017012a07440ec807d9a0e0b5a00bc071001a028c07a809b00fa0b44088801703a2075445282a2826b0adc04d803100e2029c203912d120215cc92e86bb0bd61e448f6407d82961b440a482b7028603d404d800d05ba00c40a38311027a01f409a806e828f052415b80f50136052c3688143001a0b740188517014e101c3f3890110661a942b98773028d052e0a482b701ea026c038814b0a2e4f3416b807b059a07d40a787bc829705240a180f5001a052c16e414f8ee601ba0a5c09b062201c4018813d026a30dc05590c70fce06d441981ad05ad05260a1800d05ba43ac3f387c929b21b741a283270f4201c42c082511236156c364860105920b2c28b91470cea42420a1c0f5013601c41af8367056e050c128814a828703d404d8367056e0d7c051807105a22ee400b825b03aa0a8a03ec07d068a1204243948c80fb1f2480687e710a201f4055413d88f60a8c19391fa826b01c40fc81f305ae239416640f581ea03160628133823a01c207ac60700e10366a118070818b0adc038838502b5023e01880a50fbe3f5c3f387c900e20e0415b838505920b2c372815700960a8c047819d0621023e0388583013a030c066888d05ad012eaa88070802f003416e911f0fc61f5c13280a3072e04440188017059a0604047805100da0c1c062885d0732012a062c0710fca20a413d823122c5023e00682dd002e0b340c0911f0fc61f5c3f387c906be031400682dd223e0d7c00b82cd0302028c3f2882904ca0e5c08882c9059601c4187828100965d3406c85830f42035488395b301e9012e00682dd061e0a041898307223e1f9c4f28017059a028c4198265072e044416482cb00e2210418896df011e012c90385352b6617a415b81af1fde115432f9246811f060488f87e323721f7c7eb803100e25a7492982a30462045c82e81bd011e362439783f31e4e1f3c12140d9873e4b2492940c580623f3c03640178146003416e911f0fce1f2413283970222005c0078047050255acace8070802f028c00682dd223e1f8c3f387c9200a09941cb8111006201c400b8051018a3fe43e182b70226036c5dc80d9034a45540aa828107d23c1206cc2c9059649cc03840c5801a0b7488f807104ca028c1cb8111002e1f9c4f282c905960a9414080850b06036c5dc9019003604f2042c3970109005e051800d05ba447c3ef8fd70fce1f244f28265072e04441af8343236e0d1400582a10502005c042c2b72e9e568c06281fa802f0b2416580710b06036c1c49243052a005c00d806301aa4554042401780e2005c06c82a3064e08c4110939505ad00060008d60824f000411e412180020902087c0011ab9042e0008ed281f3000477240f780023b72074c0011cd9032e0008ec88193000477840bd80023be2050c0011c5101660008ee8801b00f4038809501d60164168800d03de079c0ea82d7059a48dc151400d807a01c4006809501521f7c7eb87e70f92160c02e80a1054602f404e8463107902f6038800d05920b2c02e8311017a1b44aa187a1234256cc2a0817d0bdd02f6006803d222a0252050c0712aa2003603880eb001a026a04ed63724c659ca006c0cb001a) (ReplayFast.packedGroup 6 0xb44006801f03de005a00fc01f018a026a00fc7e713ca004414082d10026011c042401d80260044168801f059a01c4140804100ba00d43f3947f003a0b5a01ac07101d6026c15b8367008201744f287c906860a8405d82a303aa021200fc03705a2079c03880eb01360044140804100260adc00685b325b61f9c3f187c92372066c7fc83e92a99004e038801300ba004414080350592007a01ad54300e10076164938d01520a8c0f6818d0621004e009801105020b2416595b28027004414082cb00e2004c17c809b003a0b5c025831100e203d4151401d802601c4165801105020c4417c82d1013613dc2c1800d0ace007401a80390b960b3201cc2a300fa0b7201ac0710b06004c2b382cb059200341f583bc803b0c440eb81e905460824166401380220a04168809500260c4416e81ed011d004e16e82d1062201c42c180110592026c088835909ee036c59484231866580c8ad8b2515a605d459a4011856200342d982d105b20b6c03882a50026026c00e82cd0076004404a81e723fe02ac3f387df0fc60d5c3e482bf1fe21f5c8dc834306be0d8c1b0803505ba017401c817b0a8200f40c190550836210c09d889911de230c003811905da502c92d403d87da415444c891d05da4edc662403980e2417418582a2806b0ac40db4011803a004c04d800d006a0044ad88d1f23450046168801d059a0044009809b007600d401c82dd056200342d982cd030201c40db87d500ea400c82e82a32a92078201cc07126de0d7c8db88471026031a01ac035007a0b7201ac2b705625d34096401d8026004400685b305a200742e582d7006a233c04d82b100e2422c15185f103b2188c3b992c323460b7415b974f025900d610e804301360a943e4947506860adc1af86dd22f2153409e80be803b004c04d8011056200342d982d1012a00e406c82a303aa007405587e5201200946d182d6804b172c0064013802201c407582dd006a009415180130f921f9c03982cd11ee029c04a4073804a0a8c00987c90fce01c407582dd05a202c404a81e7223d009603880eb05ba00d4008800d0b660b4401282cd0302074c82e87f90ffe3f5c3f28073223e0252039c07101ca4e14056972105ad0096038800d05920b2c2e685c5032604cc15b919303b5004e1908070802300342d982d100e20c44008809b01d60b7400982d703e200941f781810102023404a87f91fae02b411891dd01150096168831100260b5c0f88011013601c41668025012a039405682a5046201cc1a388471026457c045c0b1054501ce22f80b9064d0096168831100260b5c0f880710022026c07582dd06821f9c3ef87c91fae009402580c305450096008809b011601c2009c0710022026c07582dd062200342d982d1002602541a087e70f92020416682a5068e117c7a18326802701c4008809b01d60b74188800d0b660b44072884d015a0b3411881e907de060404688010ff21f247eb966f044a0a8a008c00d00220b3400980178b960b5a009c31100260b440f88327054a0f748ab83468027004c00882cd211601c2009c011059a0c4400682d100e2025401c81ed01561f9c43e85cb05ae004c15192b908be0f72009c2d105ae07b401c80ab0fca402400685b30be21df4311401186220b4427b82b1001a16cc16482cb00e204ac01d81e907de004416e801302f2005c04a80ab0fce1f8c802887d2372124403981150276117c18382a30226150404c802505ae17fc8f085c30b92073c31380d3077a464c00e402580e2182c1179386802f01c42d980110f360b72009c31100220b741f781e90076023440087ff23721f243f2882700e213dc055827b012a08c49019475056d00461f781e900760c3c0c08011011a0af43ff80090fb201b2008c181106240143ff87db2dd2001cb98400d802e02540388011001a422c009809b029e23dc05683270049004e0a1800d859a0b4400682dd0302004400b80950026053c0588ad3016a051c15b4013859a0b44009831103d2003416e8181002201c400b8095013604940518b6f041a0b5caa8812280270b3400980b502120ada05ac01105920b2c03880b50136053c4ac40b5802202d2009c2d1001a0b740c08011002e0254038825b0c0a32ac10580e50392026c009812528ee2dbc0f582d682130b34168800d05ba0604008814702122b4a0a3c071024a047608e809a8213004400b809500e2039404d80b5824a051a056c0ad00e102c6038825b015b443c045c11d056d00460458011059a0b4400b8095001a01c4092809b069e053c1a683112dbe0a04a2581e9035e0fbc577841f02a640bc1938b42811701c42c082d1002e025484582a30286026c1a7814f069a0c44193884d05020c6416b81c1054a17c43be808b10ee0d1c860884704e24642008c2d1001a0b74166818100e2160400b8095013e004404d834f029e0c440f48acd016a054c19f832715b10046168800d05ba0b340c08017012a02c400880a3015a088c25d8ae515ba0b5c30b8ade8163003416e818100e2160400b809504b618140a988a526c60724058845f00360c2c1af84e3068a0424422933d0fae06ea092c14300e216041cb82d1002e025400682dd024a052412d860502a622949b181c90162117c00d830b06be138c1a28109108a4cf43eb81b682a7181412d8581013e082c05a80ad24f6)))) (q (q (ReplayFast.packedGroup 6 0x2400f95e9260603c40a5401f80ca08ca004c08717ce0b2a001c009002a016c001930301e2410416e95ef06be57a404a974d02690026128932900b6000c98180f120820b74af7835f2bd216cc2c0863b0bd64df41588265016e0bac145803103c602943f187e5237240246ef862305de235c42f836f08f601ec15c8117026e04ec0c294be800709442c0863b0a9618f43d2801f00c60194007932926fa578c00a945529e203c4001807b0012099401083e105e231840fd830c8043145c21c931705ca582a001c2510c7a1e942c0937d002a578c994863b0a96180c00f945520ea53c4078806300ca099418880031eaa4c5c5ec8359205a0534116400385e2318414b830d00060b8200fc065002a038c19b82d2802b270c48191f9066a0b5c04d89190c0a0a8c07a831080130ca446682010589001e2a68014800b0b740508d111a2a007c72e80051cb6158c04f95b8800b0b74050800501ce386c0788e43003e39742be947f0fce1f7c37187a10f923fc4003863f139a18f42ad85350ba6248c364835f0cda0d0c0048530800f0b74050801f1cba00140738e1b01e2390c01a8e3b28fe1f7c7f887a10dc608c406881bf126645e47e680070ba6153433690b10a6a14c2002c0051caa007c72e82dd014215f468a8d11006e396c48186e3004200d43d08a991c86152c2a68e3b06fa386c2cf91d90d9208c40df85350ba619b40c78007112214c201bc57d013e158c1e285f913b65c5434d86bd0c721afc80c85db003644e2002c2dd003e397436f847b003e397416e80a10afa00dc71d815908c600e407980f101ce0d647218e1b0f4207b49c68077247e2f6c3f3800504561f2404e80cd28e500e601b8e3b08c6007c72e82dd014215f44ed8e5b0382079443b87a1047100de00f8e5d05ba00d4050401f8076015c00f82dd014200f470d80e7006e38ec2f880391c9a53b4ae588f2807b00ec02b801f00720544726401f8076015c16e80a1007a039c70d80391c9a03c4721947f0fce20cc7f787c9120a07bc03787730daa007c0208e5506ce0d140ca901309de308c66687b9096a1e4467481730d6d007e05082dd007a03c4721803b00ae039c70d81ef00723934a3f801f0fbd010637482dc807b00f416e80a10afa0104a278e1a808300ec02b80391c9a1b5435582dd014215f45f594fd1c7617c40208e4329e247b41af87910ae64af4a6a40418076015c2f889b9271900f629d82dc80770b742b1973f014100e616e968b014100de2b2857d04b653ec65581a901b900d62be91e6804f1b7c498879d24863b8c8e340258afa039c9c54011810e34c404385650ac6470c01a8025002210a420e853b004e00ac19e868f05aa10ac2a783e7058e019c07883d71b9a0f846d48dfb1a72077c0fd403581e6043a013c715085219e4012c087238615942a6801100a6080c00ac7a106e50046043857908525344790853d002a165c012801124f9009604180791e99007e18f806e803b15946984017ae8201c2009c5730c2100462c9854d00bd00062b185650a9600bc074800103a207e40f781f503c6032407b80cb02160f44080924101f2028422f90eb054a50ba000c00101ee0404050856501d2041402c90eb0fce20cc2b1802f0b2600360298011017a145ca7680c88003004c000810f0aca03a42b1802f0b26099400680a1020e4c743f387e51066402400b91c7091e16cc31185f1009a042a00bc7730efa5aa4064400d8aca03a4081805901521f9c41987df0ac600bc0068001021e164c2c8817d002e01bc05e8139046e1a9a00bc7730c1e468cae580bc801b15942b1802f0b26005c3b9877d0192007408180590f7a0034acb8c22803b0994b548106802f004c2b280e90ac600bc05487e520125b243124013802615940748563005e152c00b801f1236007405e401f89de03dc0f78179046209ecba18824803b005c277856501d2158c01780130b2616442a585470c76177400e810300b21b540ca401d8ae603dc07480a1020e4c7402883c70fbe3fc40594017802603dc2b280e90ac600bc2c9801700b2040c050931d0fce1f7c4199171017a0074b6a810a803b043c02640178aca03a42b1802f002603dc0f7859301521f9c4198011a2e20042009c179021e15940748563005e164c2c8854b0a8e04140808d65033e0a1c0d580590142032c31d803121d607d42ee87e300a21f5c03683072916043407f40118f7a2f4c05e400d8ee61b548d180bc80170b4400685b300220a0400982b7002e025400582d7003a030416e8025178a4cf400f82cc804b00441408017012a004c00e80c105ba0b44062809b06a2002c16b82b7001a16cc0388025015e15cc01382cd030200cc0f5803505464b842ee8b6e806b17c4401905c804f0114038908b08020a8c2f881a0804b0b741a8957f02820b34105801f830200cc151905d0be2572c3fc401d80260adc038811d0026002c168812305ad002e0088281002e02540228013056e00342d982d105920b2c03894790ace0cdc04d974f00160b7402e80e12a764a9cb6f85e10121002e1b3831109ee159c03895d32b6e214c151807520064a7c1a1813100162c04166401785a2005c0f3801d05ba00c400685b300e2447c3f387e30f9246e4013905f0226002c151860504b64a8200bc2cd05a2007416e8017263a009416b4017859a) (q (ReplayFast.packedGroup 6 0x133a01fcc5d18a60e7462c40058086011401f800480af013c2b1800a809f5c4c005404d974e2eac1cf8b8c808f5d04005402980a201b200fc047003e13ac014811f010201e4363868e809707dca8c82ab248501265cb8b91073e2e2a00bc0690099001600b8004808b068c00240438a7e001201fc03f000900ee025800480030044000403580720182003c6e3000d00be02293fc805701148e1402780e61b2a00dc0730d99005e0248092802b3a2c74b81d90929003601c90990a96003c29d86e900121e7c3d9802d0f060034027400380060174b9e8070800701c49ff802700e20114031804b000a000c7f8860b00be00d4ae580510ae617ac2f8805700fa174c299866d0086020c01b80150a761ba4007879f00561a3c014845b08ae05948e3801b0e26081c00b402780e2016429d8012800701c43ef800300c6009c01d804b00ce4c740024027a7fe01c2000c027000100a60148000802b00540004007800e000200bc02f002d00960128000801f003c000401380260002042c0890001020e61b8000810300bc8d9407f9832000203ed2e1000101eea118000803f007c2424079803e0b1a03bc0df000101d6067800080cb019400040738b060002038c02f0135019e0178ea880c700bc7b7405f805e374202ec02f1f3d016e00f813e80b300bc7d04057805e3d3a029c0d50001013e0178520809b00bc19e404b81da0002024c05d0001011607880008087096c000404184aa000201ec0d1000100ee07380008073160400040378afa000201ac01119a900be000968b00170024005402195c22b6c1cf8ad0803f027c000c00100e1006e1dc80fb04e609d413b8b7e80031ba429d80010b3d00660bf804e802f40b47c387bc802b097c51040138dc6001c03f400f8af209843d2863e801b108422b927c800f001c8584003802a000c02c4009802a000c004805880030004b9340098006005c00480e921d61f9c4198013001e000c374800c802f004cb778004802b58d4009400f801e5cf4009c00300e1003e001802e8013005c001c01304ca00246308397084e000c00780e306ad004e004841d0852000c820826518c20e5c19e8427002a003c1c680f105e20c5c3c68266801f0054128858109e20b4a004c00f00060944af180152082160413285d900b600242ee85db2802038c00980190036429449289271252227446c905b05de312c5c082ed00d630ecb95802117b2311c61f835d08f6128c00f4029847610e2010c51d0766306200fc4fb098e311200dc58104a2578c001800f00b600242ee80132802038c1ab8c408033500407182650876006417788d720e2226c00d8b87003e112c2238f55067a321200dc44d276e4dac3a7844f08922e0c38e8b7916fa2dfc2058b8880332e042278c5080270944af18581001e00242ee940101c617642ed805b0006005413280130876104c20a8121103a2084838889b11ba0bbc00c85171eaa487c00f8353276e329a00cc01919ea113c5d34019888e11245d6401384a2578c2c0800f00121774a0080e300b6000c1328013214a2474493892910361f3446c905b05de006c00c815d0242049c26284d909a2132c0d88cf720ea33b200dd40101c6099428e85170522487c1a98ca7172a2f84097815d0315004e00982512bc6160400780090bba500407185db00b6000c00a82650036339c0108cf50a2e0d4c6674021975a05742658121103a207c403889b1112062c00f934f025611ec65b8ceb08fa555c678401b84a2578c2c0800f00121774a0080e30bb2176c02d8003002a099417788d71136007c7aa801a803f10842168c1923660d5c6628b9918be01ac176401b84ca0bbc46a881b0026016c00a801b02421314265838d19c5006e00780090bba099417788dd20b60944af185812802038c02d800302ba007c5d4401384a2578c2c0800f00121774a0080e30bb2176c02d8003208209941af95ef00ca3d54009841502ba006c8528bad17520bbc46e905b003f10f423d835d1731006e493892911b2416c1778019974e4d3c23d835d1729004e26a8013103a208440f90711072237444482ef003e006c40582e9175a33d467c83990031007e838972b2e360cf421d90a519d633d41ec801f09fe33ec1ce868319f9007e3a2820e803732342c38b8c80271354090400980120944af18581001e004c2ef940101c6052a009c0090006005482091df003618142fc82dd056e0b5c166828100260a8a00dc5e900120944af1858129164c5c03295e90295003e12895e30b02003ca0080e30012410416e805b0006179c29a809b012a4814140400f84a218f43d285810c7618049be80032bc6410404f8197262e067c0d5806502523064af4804908ed002612895e30b0203c4a78940100125ccc27580210c79002607882512bc64f6c2c095de80070944af18581013e000c00480f1263e4c0c9ed96df29e2006c007801128023d5414d802123da522c014910d003e407c12786ef2c7e05c411640218bbe2faa00fc0f129e209449ed8015071900261658009000617742e982512bc6005482085812802038c0778005056e026c04a857321d601443f387df10663fc4ae58fef2a0a14cc2f5865f0cda14d4510948b01ad002600a805b0296445c85b856b06220adc04d82d705461df42b995e480070944af185810c7618f42a587a50006) (ReplayFast.packedGroup 5 0x1600586e9000e04ac02284ef000613dc00281a50f761ef43b28017073a007c0148453004209e46738b6919bd00865d08b691739007e0038003002e0e7c27780050f7a1eec3b281a5008a13dcb27812b003e008413b8271006e00b45b6803f009100b62298b69005900de5c3803d15c500b65be803d15ad008600f8007034a107c02284f70256010c5d6845316d22e8a00fc41f008a13dc003812b04f209b40218453003e00f46288b691885007e5b28b691691005e0038005034a011400b801f04f209b4026401f808a2eac5708271007a2e1200bc4ef000a1ef43dd8765000e0694022800309ee04ac014801f08a609e45d28b69175d0016277802d09de001c010800500aa011400184f7003a04ac3b2803709da005c023839d0082339c64d8b691856337a020c0070256011413c8041193e2e3c5b481451929011e003812b002e011427b801d003e09e4020812b19ae2e5c5b481451951010602b801104ca12ec367822b008214ec4ec401f808a13dc67e8b6919d230ac6664017808a005c615801f17ca09dc666401f808a0e745eb82771935005e02284f7003e0e7400b8b6919ce09dc5fa4017802e011200fc045003e2da4674827717f9007e00f8044806f13bc0038021000a593c00880370f4a01fa00fcc2d04ee33f200bccdf04ee2fb2002d64f000a00dc17a93ff005a14ec00b8075007a007a010c055000e000c277964f002201143dd8765005213ac021827704e209e402c8047007a014c02d8020808f011413b827100b2001c00884ef075a011c03a805b80b60bec921405989de244c01e8bbd073e2ec201fc05700b100a602b8045000613bc014827702be00fc02cc4bb0d9e5a32023c04504f209c45c2839f16f1001601d80048087010c023839f009b2d8c01e8c4e808f30ec01e8b1c8087001c008804509de09b4134804d2486019417d805b179a0e7c611402980520e7c1ce8c68805333941cc8c8a800f015c0018007008a010c01880a70fc61f5c3f2900900be099402382ff237201740148399061e1f9c48287df09de01847998d8100b213d479a406180ae000c0038045008600c405387e30fae1f94804805f04ca011c17f8029073e0c1c7ca968c80bf1ba4277964500ae0114132804705fe010c0bc818104f2471c0b68f32800f011400180470dd2010c2778e7d030200cc9ff802d0a761e443de877300a2001c75d86d50ae6017c03691670fa9017e36a839910b50176a638d7c80b3000c03781fd2b9615cc3bc87750bda3bfca6740458012002c02280471d2d0116021800309de43ac3f388330dd21ef43b9939b09ea3e02021c03b27fd00fe01f81b3073e))) (q (ReplayFast.packedGroup 4 0x2092004c003000243ac3f288290012004400b800f00263e040f78019060e006c011927d005a01941808231008d006600880130006003c028800100123e040f7800d1bfa37e402790e721d61f9480487e30fae1f9c4f2803100da00a400c81790302061c3e2804900b63cd42eb85b30b9a00e40208f610c9a17c404b862304de1dd43bc811b037d006e0bc80490ba6014487587df1fe20c1c0358ed50045003e87587e713ca006a000c003007a005c00e8045002200040278013003e152c0218035001e07f4029865f00a9006e36a81fd0042197c18380548003005c015803f009e153400190eb0fc61f5c3f389e5007a0144187803b009a5cc41af86d50302010c01b8027003619dc33a800080770c3c99f90110051001e003804a800b0014ae9400b8076002a00ac05700290036006800a805f00bc00540018002002a012c0250015003e007800a8027004c005403980720212011c0230015017e003816480bb015c17f401d803a002a015c02b0015016e8e3800a80b34ffc0054055ad1a002a029c00705c901360029470809321240054047807201da022c0571d71010e02b8fb48083001c38c403f80ae3dfa01ec0571bed00de02b8f32805b001413d4029800a0e82010c0050751007e02b8f8e802f1ba400540118a76002a003c0110015) (q (ReplayFast.packedGroup 2 0x3f4758800510a6215495687d71d1601ec73e803322c9001600480170022009475d80050005001e00480170022009475d802f1d2e34f40018001060e0c3c011805524fa3a7c32f865700ca10b418080470462003c00681f100ba00540038eb0801b00440178017004a3a5c0168179001a017a007c003251a) (ReplayFast.packedGroup 0 0x16400580110026002400b8011004a01440178e970006000475d8573000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39843 : (runProg 6 (evenMask 217) (s39843,get4 s39843 0) p39843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h35 h38 h47 h52 h54 h85 h98 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s39843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z700,Z4276,Z700,Z700⟩,⟨Z1350,Z5129,Z1350,Z1350⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6606,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩⟩,⟨⟨Z178,Z3613,Z178,Z178⟩,⟨(R Z803 u8 8),(R Z4564 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1504,Z5361,Z1504,Z1504⟩,⟨(R u116 Z2679 116),Z6911,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z397,Z3820,Z397,Z397⟩,⟨(R u91 Z980 91),(R Z4767 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1632 u64 64),Z5956,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u121 Z2930 121),Z7173,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z576,(R (R Z4040 u8 8) u124 124),Z576,Z576⟩,⟨Z1182,(R Z4930 u112 112),Z1182,Z1182⟩,⟨(R u111 (R u101 Z1999 101) 111),(R (R Z6195 u34 34) u98 98),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R u128 Z3187 128),(R (R Z7451 u34 34) u98 98),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z716,(R Z4346 u22 22),Z716,Z716⟩,⟨(R u91 Z1380 91),(R Z5169 u124 124),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),Z6732,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3663,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z830,(R Z4666 u112 112),Z830,Z830⟩,⟨Z1531,(R Z5431 u22 22),Z1531,Z1531⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z6951,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u116 Z1019 116),(R Z4797 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1653,Z6030,Z1653,Z1653⟩,⟨(R u57 Z2949 57),Z7213,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z605,Z4098,Z605,Z605⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4976 u124 124),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2063 u112 112),Z6286,(R Z2063 u112 112),(R Z2063 u112 112)⟩,⟨(R u128 (R u111 Z3245 111) 128),(R (R Z7650 u34 34) u98 98),(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z749 u47 47),(R Z4412 u124 124),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u27 Z1397 27),(R (R Z5219 u22 22) u124 124),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R u111 Z2433 111) u112 112),Z6782,(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨(R Z908 u22 22),Z4708,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1550,(R Z5462 u22 22),Z1550,Z1550⟩,⟨Z2839,Z7025,Z2839,Z2839⟩⟩,⟨⟨Z488,Z3883,Z488,Z488⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z4823 u8 8) u124 124),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6078,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7299,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4140,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1241,(R Z5073 u22 22),Z1241,Z1241⟩,⟨(R (R Z2143 u34 34) u44 44),(R (R Z6364 u34 34) u98 98),(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3568,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u111 Z770 111),Z4496,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u21 Z1449 21),(R Z5326 u22 22),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u54 Z2548 54),Z6861,(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨Z380,Z3775,Z380,Z380⟩,⟨Z933,(R Z4747 u8 8),Z933,Z933⟩,⟨(R u91 Z1586 91),Z5538,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2892 116),Z7076,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4004 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u21 Z1149 21),(R Z4874 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1904 101),(R (R Z6132 u34 34) u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z3118 57),(R (R Z7360 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z679,(R Z4178 u124 124),Z679,Z679⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5095 u22 22) u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2264 108),(R (R Z6496 u34 34) u98 98),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3436,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z704,Z4292,Z704,Z704⟩,⟨Z1354,(R Z5135 u124 124),Z1354,Z1354⟩,⟨(R u101 Z2322 101),Z6623,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z182,Z3618,Z182,Z182⟩,⟨Z809,(R Z4580 u124 124),Z809,Z809⟩,⟨Z1512,Z5372,Z1512,Z1512⟩,⟨(R u116 Z2686 116),Z6921,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z401,Z3828,Z401,Z401⟩,⟨Z992,(R Z4772 u8 8),Z992,Z992⟩,⟨(R u128 Z1641 128),Z5968,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u121 Z2934 121),(R (R Z7178 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4048 u8 8),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1194,Z4935,Z1194,Z1194⟩,⟨(R Z2032 u38 38),Z6210,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u128 Z3197 128),(R (R Z7502 u34 34) u98 98),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z720,(R (R Z4360 u22 22) u124 124),Z720,Z720⟩,⟨(R u91 Z1384 91),(R Z5180 u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,(R (R Z6738 u34 34) u98 98),Z2374,Z2374⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3670,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4676,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1537,(R Z5439 u22 22),Z1537,Z1537⟩,⟨(R u54 (R (R Z2779 u22 22) u38 38) 54),(R (R Z6972 u34 34) u98 98),(R u54 (R (R Z2779 u22 22) u38 38) 54),(R u54 (R (R Z2779 u22 22) u38 38) 54)⟩⟩,⟨⟨Z455,Z3864,Z455,Z455⟩,⟨Z1026,(R (R Z4802 u8 8) u22 22),Z1026,Z1026⟩,⟨(R u35 Z1775 35),Z6041,(R u35 Z1775 35),(R u35 Z1775 35)⟩,⟨(R u57 Z2953 57),Z7236,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4112 u124 124),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5009 u124 124),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u57 Z2080 57),(R (R Z6310 u34 34) u98 98),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u111 Z3257 111),(R (R Z7689 u34 34) u98 98),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3524,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u111 Z754 111),Z4432,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u27 Z1401 27),Z5264,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6791,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3742,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z914,(R Z4724 u124 124),Z914,Z914⟩,⟨(R u27 Z1558 27),(R Z5475 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2853,(R (R Z7043 u34 34) u98 98),Z2853,Z2853⟩⟩,⟨⟨Z499,(R Z3976 u8 8),Z499,Z499⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R Z4831 u8 8) u112 112),(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u101 Z1890 101),Z6102,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7310 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,Z4150,Z666,Z666⟩,⟨Z1247,Z5077,Z1247,Z1247⟩,⟨(R u108 Z2155 108),Z6394,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3326⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z780,Z4516,Z780,Z780⟩,⟨(R u21 Z1467 21),(R Z5333 u112 112),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u116 Z2582 116),Z6886,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z384,Z3784,Z384,Z384⟩,⟨(R u27 Z941 27),(R Z4752 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1596 91),(R Z5634 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z7108 u34 34) u98 98),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4012 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1154,(R (R Z4901 u8 8) u124 124),Z1154,Z1154⟩,⟨(R (R Z1957 u98 98) u118 118),Z6148,(R (R Z1957 u98 98) u118 118),(R (R Z1957 u98 98) u118 118)⟩,⟨(R u121 Z3138 121),(R (R Z7401 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z683,Z4188,Z683,Z683⟩,⟨Z1307,(R Z5100 u22 22),Z1307,Z1307⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R Z6537 u34 34) u98 98),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3443,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z708,Z4308,Z708,Z708⟩,⟨Z1358,Z5144,Z1358,Z1358⟩,⟨Z2333,Z6715,Z2333,Z2333⟩⟩,⟨⟨Z188,Z3644,Z188,Z188⟩,⟨Z817,Z4608,Z817,Z817⟩,⟨(R Z1521 u22 22),(R Z5416 u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6930,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z405,Z3835,Z405,Z405⟩,⟨Z1003,(R Z4782 u8 8),Z1003,Z1003⟩,⟨(R u128 Z1645 128),(R (R Z5990 u34 34) u98 98),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u121 Z2941 121),Z7191,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z592,Z4060,Z592,Z592⟩,⟨(R Z1198 u85 85),(R Z4955 u22 22),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2050,Z6248,Z2050,Z2050⟩,⟨Z3211,(R (R Z7529 u34 34) u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z724,Z4376,Z724,Z724⟩,⟨(R u91 Z1389 91),(R Z5190 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2379 u112 112),Z6752,(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨Z289,Z3692,Z289,Z289⟩,⟨Z883,(R Z4684 u124 124),Z883,Z883⟩,⟨Z1541,(R Z5445 u22 22),Z1541,Z1541⟩,⟨Z2815,(R (R Z6982 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z475,Z3874,Z475,Z475⟩,⟨(R u116 Z1030 116),(R (R Z4807 u8 8) u22 22),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6054,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u121 Z2977 121),(R (R Z7249 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,⟨Z1231,Z5057,Z1231,Z1231⟩,⟨Z2112,Z6318,Z2112,Z2112⟩,⟨(R u128 Z3305 128),(R (R Z7742 u34 34) u98 98),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3545,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u111 Z759 111),Z4452,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u91 Z1421 91),(R (R Z5295 u112 112) u124 124),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2497 57),Z6823,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z334,Z3749,Z334,Z334⟩,⟨Z922,(R Z4735 u8 8),Z922,Z922⟩,⟨(R u27 Z1565 27),(R (R Z5492 u22 22) u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2859,Z7056,Z2859,Z2859⟩⟩,⟨⟨Z507,(R Z3984 u8 8),Z507,Z507⟩,⟨Z1138,(R Z4840 u8 8),Z1138,Z1138⟩,⟨(R u101 Z1894 101),Z6114,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7335,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z671,Z4160,Z671,Z671⟩,⟨Z1251,(R Z5085 u124 124),Z1251,Z1251⟩,⟨(R Z2168 u98 98),(R (R Z6456 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3341⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3591,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z787,Z4532,Z787,Z787⟩,⟨(R Z1494 u85 85),(R Z5345 u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u35 Z2613 35),Z6895,(R u35 Z2613 35),(R u35 Z2613 35)⟩⟩,⟨⟨Z388,Z3792,Z388,Z388⟩,⟨(R u27 Z954 27),(R Z4756 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1608,(R (R Z5690 u112 112) u124 124),Z1608,Z1608⟩,⟨(R u57 Z2915 57),(R (R Z7118 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4022 u8 8) u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1162 21),Z4908,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1962 37),Z6171,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z3155,Z7426,Z3155,Z3155⟩⟩,⟨⟨Z687,Z4230,Z687,Z687⟩,⟨Z1326,Z5106,Z1326,Z1326⟩,⟨(R u37 Z2285 37),(R (R Z6545 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z712,(R Z4324 u22 22),Z712,Z712⟩,⟨(R u27 Z1372 27),Z5159,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2342,Z6720,Z2342,Z2342⟩⟩,⟨⟨Z192,Z3652,Z192,Z192⟩,⟨(R Z826 u112 112),(R Z4650 u112 112),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1527,(R Z5420 u22 22),Z1527,Z1527⟩,⟨(R (R u116 Z2699 116) u124 124),Z6938,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z3841,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1013 u52 52),(R Z4789 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1649,Z6000,Z1649,Z1649⟩,⟨(R u121 Z2945 121),Z7200,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4076,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1206,(R (R Z4963 u22 22) u124 124),Z1206,Z1206⟩,⟨(R Z2059 u112 112),Z6262,(R Z2059 u112 112),(R Z2059 u112 112)⟩,⟨(R (R Z3236 u47 47) u64 64),(R (R Z7633 u34 34) u98 98),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z729,(R Z4396 u112 112),Z729,Z729⟩,⟨(R u91 Z1393 91),Z5199,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u111 Z2429 111) u112 112),Z6767,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩⟩,⟨⟨Z295,Z3713,Z295,Z295⟩,⟨Z898,Z4692,Z898,Z898⟩,⟨Z1545,(R Z5453 u22 22),Z1545,Z1545⟩,⟨(R Z2829 u53 53),(R (R Z6995 u34 34) u98 98),(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨Z482,Z3879,Z482,Z482⟩,⟨(R u116 Z1034 116),(R (R Z4812 u8 8) u22 22),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R Z6062 u34 34) u98 98),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨(R u121 Z2981 121),Z7270,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z634,(R Z4130 u22 22),Z634,Z634⟩,⟨Z1236,Z5063,Z1236,Z1236⟩,⟨(R (R Z2138 u34 34) u44 44),Z6358,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3551,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z764,Z4468,Z764,Z764⟩,⟨(R u91 Z1426 91),(R Z5316 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2523 121),(R (R Z6840 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z348,Z3762,Z348,Z348⟩,⟨Z929,(R Z4739 u8 8),Z929,Z929⟩,⟨(R u27 Z1572 27),(R (R Z5506 u22 22) u124 124),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u54 Z2875 54),Z7066,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z511,(R Z3994 u8 8),Z511,Z511⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z4849 u8 8),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1899 101),Z6128,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z3106 57),Z7347,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z675,Z4168,Z675,Z675⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5089 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6486,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3355⟩⟩,⟨⟨⟨Z173,Z3599,Z173,Z173⟩,⟨Z796,Z4546,Z796,Z796⟩,⟨(R Z1499 u85 85),Z5352,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2646 u99 99),Z6905,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z393,Z3814,Z393,Z393⟩,⟨(R u91 Z971 91),(R (R Z4761 u8 8) u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1628 u64 64),(R (R Z5771 u112 112) u124 124),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u57 Z2924 57),(R (R Z7135 u34 34) u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z565,(R Z4032 u8 8),Z565,Z565⟩,⟨Z1168,Z4921,Z1168,Z1168⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6190,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,⟨(R u54 Z3175 54),Z7438,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z691,Z4260,Z691,Z691⟩,⟨Z1332,Z5114,Z1332,Z1332⟩,⟨(R u111 (R u101 Z2304 101) 111),(R (R Z6561 u34 34) u98 98),(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z701,Z4280,Z701,Z701⟩,⟨Z1351,(R Z5131 u112 112),Z1351,Z1351⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6608,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩⟩,⟨⟨Z179,Z3614,Z179,Z179⟩,⟨Z805,Z4568,Z805,Z805⟩,⟨Z1506,Z5362,Z1506,Z1506⟩,⟨(R u116 Z2680 116),Z6915,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z398,Z3823,Z398,Z398⟩,⟨(R u91 Z982 91),(R Z4768 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1634,Z5960,Z1634,Z1634⟩,⟨(R u121 Z2931 121),Z7174,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z577,(R Z4042 u8 8),Z577,Z577⟩,⟨Z1183,Z4931,Z1183,Z1183⟩,⟨(R u101 Z2000 101),(R (R Z6196 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u128 Z3188 128),Z7462,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z717,(R Z4348 u22 22),Z717,Z717⟩,⟨(R u91 Z1381 91),(R Z5174 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),Z6733,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z247,Z3665,Z247,Z247⟩,⟨(R u1 Z833 1),(R Z4668 u112 112),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1534,(R Z5432 u22 22),Z1534,Z1534⟩,⟨(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z6953,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1021,(R (R Z4799 u8 8) u22 22),Z1021,Z1021⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6032,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2950 57),(R (R Z7228 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4100,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1223 u22 22),(R Z4984 u112 112),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u57 Z2067 57),Z6288,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u128 Z3246 128),Z7661,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z751,Z4416,Z751,Z751⟩,⟨(R u27 Z1398 27),(R Z5240 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u111 Z2434 111),(R (R Z6783 u34 34) u98 98),(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3724,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z910,(R Z4712 u124 124),Z910,Z910⟩,⟨Z1552,(R Z5463 u22 22),Z1552,Z1552⟩,⟨Z2841,Z7037,Z2841,Z2841⟩⟩,⟨⟨Z496,Z3884,Z496,Z496⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R Z4826 u8 8),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u37 Z1879 37),Z6080,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7301,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4142,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1242,Z5074,Z1242,Z1242⟩,⟨(R u108 Z2144 108),Z6370,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z771,Z4500,Z771,Z771⟩,⟨(R u21 Z1455 21),Z5327,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u54 Z2559 54),Z6872,(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨Z381,Z3776,Z381,Z381⟩,⟨Z934,(R (R Z4748 u8 8) u124 124),Z934,Z934⟩,⟨(R u91 Z1590 91),(R Z5539 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u128 Z2893 128),Z7080,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4006 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1150 21),(R (R Z4885 u8 8) u112 112),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1933 101),Z6138,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z3124 57),Z7371,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z680,(R Z4180 u124 124),Z680,Z680⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5096 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6510,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z705,Z4296,Z705,Z705⟩,⟨Z1355,Z5136,Z1355,Z1355⟩,⟨Z2329,Z6624,Z2329,Z2329⟩⟩,⟨⟨Z184,Z3619,Z184,Z184⟩,⟨Z811,Z4584,Z811,Z811⟩,⟨Z1513,(R Z5399 u112 112),Z1513,Z1513⟩,⟨(R u116 Z2689 116),(R (R Z6922 u34 34) u98 98),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z402,Z3829,Z402,Z402⟩,⟨Z995,(R Z4773 u8 8),Z995,Z995⟩,⟨(R u128 Z1642 128),Z5982,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u121 Z2935 121),Z7180,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4050,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1195 u85 85),(R Z4937 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6226,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u128 Z3200 128),(R (R Z7512 u34 34) u98 98),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3475,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z721,(R Z4364 u22 22),Z721,Z721⟩,⟨(R u91 Z1385 91),(R Z5184 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2376 u112 112),Z6742,(R Z2376 u112 112),(R Z2376 u112 112)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3689,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u65 Z859 65),Z4678,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1538,(R Z5441 u22 22),Z1538,Z1538⟩,⟨Z2806,Z6974,Z2806,Z2806⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1027,(R (R Z4803 u8 8) u22 22),Z1027,Z1027⟩,⟨(R u35 (R Z1786 u33 33) 35),Z6044,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u57 Z2954 57),(R (R Z7238 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4114,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1228,(R Z5038 u112 112),Z1228,Z1228⟩,⟨(R u121 Z2093 121),(R (R Z6311 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u128 Z3292 128),(R (R Z7691 u34 34) u98 98),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z88,Z88⟩,⟨Z755,Z4436,Z755,Z755⟩,⟨(R u27 Z1402 27),(R Z5270 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z6796 u34 34) u98 98),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z326 u5 5),Z3743,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z918,(R Z4728 u124 124),Z918,Z918⟩,⟨(R u27 Z1559 27),(R Z5479 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2855,Z7045,Z2855,Z2855⟩⟩,⟨⟨Z501,(R Z3978 u8 8),Z501,Z501⟩,⟨Z1132,(R Z4836 u8 8),Z1132,Z1132⟩,⟨(R u101 Z1891 101),Z6104,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7312,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,Z4152,Z668,Z668⟩,⟨Z1248,Z5079,Z1248,Z1248⟩,⟨(R u108 Z2156 108),(R (R Z6453 u34 34) u98 98),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3327⟩⟩,⟨⟨⟨Z161,Z3577,Z161,Z161⟩,⟨Z781,Z4520,Z781,Z781⟩,⟨Z1470,Z5338,Z1470,Z1470⟩,⟨(R (R Z2592 u98 98) u118 118),Z6889,(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨Z385,Z3786,Z385,Z385⟩,⟨(R u27 Z945 27),(R (R Z4753 u8 8) u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1597 91),(R (R Z5635 u112 112) u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7110,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4014 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1157,Z4904,Z1157,Z1157⟩,⟨Z1958,Z6162,Z1958,Z1958⟩,⟨(R u121 Z3144 121),Z7403,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z684,Z4212,Z684,Z684⟩,⟨Z1319,(R Z5101 u22 22),Z1319,Z1319⟩,⟨Z2276,(R (R Z6538 u34 34) u98 98),Z2276,Z2276⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z709,Z4312,Z709,Z709⟩,⟨(R u27 Z1363 27),Z5148,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2335,Z6716,Z2335,Z2335⟩⟩,⟨⟨Z189,Z3645,Z189,Z189⟩,⟨Z820,(R Z4612 u124 124),Z820,Z820⟩,⟨(R Z1524 u22 22),Z5417,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u116 Z2696 116),Z6934,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z406,Z3837,Z406,Z406⟩,⟨Z1006,(R Z4785 u8 8),Z1006,Z1006⟩,⟨Z1646,(R (R Z5991 u34 34) u98 98),Z1646,Z1646⟩,⟨(R u121 Z2942 121),(R (R Z7192 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4064 u22 22),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1199,(R Z4957 u22 22),Z1199,Z1199⟩,⟨Z2053,Z6250,Z2053,Z2053⟩,⟨(R (R Z3232 u47 47) u64 64),Z7540,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z725,Z4380,Z725,Z725⟩,⟨(R u91 Z1390 91),(R Z5191 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2380,(R (R Z6754 u34 34) u98 98),Z2380,Z2380⟩⟩,⟨⟨Z291,Z3694,Z291,Z291⟩,⟨Z885,Z4686,Z885,Z885⟩,⟨Z1542,(R Z5448 u22 22),Z1542,Z1542⟩,⟨Z2824,Z6986,Z2824,Z2824⟩⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,⟨(R u116 Z1031 116),(R (R Z4809 u8 8) u22 22),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6058,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u121 Z2978 121),(R (R Z7251 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,⟨Z1232,(R Z5058 u22 22),Z1232,Z1232⟩,⟨Z2117,Z6319,Z2117,Z2117⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R (R Z7746 u34 34) u98 98),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u111 Z760 111),Z4456,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u91 Z1422 91),(R Z5313 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2503 57),Z6827,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,⟨Z924,(R (R Z4736 u8 8) u22 22),Z924,Z924⟩,⟨(R u27 Z1566 27),(R (R Z5496 u22 22) u124 124),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u54 Z2862 54),(R (R Z7058 u34 34) u98 98),(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨Z508,(R Z3988 u8 8),Z508,Z508⟩,⟨(R Z1142 u85 85),(R (R Z4842 u8 8) u112 112),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1895 101),Z6121,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7337,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z672,(R Z4162 u112 112),Z672,Z672⟩,⟨Z1252,Z5086,Z1252,Z1252⟩,⟨Z2170,Z6462,Z2170,Z2170⟩,Z3351⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3595,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z789,Z4536,Z789,Z789⟩,⟨(R Z1495 u85 85),(R Z5349 u124 124),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2616 u52 52),Z6899,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z389,Z3810,Z389,Z389⟩,⟨(R u91 Z964 91),(R Z4757 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1614,(R Z5734 u112 112),Z1614,Z1614⟩,⟨(R u57 Z2916 57),Z7126,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4024 u8 8) u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1163 21),Z4910,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z6177,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨Z3158,Z7428,Z3158,Z3158⟩⟩,⟨⟨Z688,Z4236,Z688,Z688⟩,⟨Z1329,Z5111,Z1329,Z1329⟩,⟨(R u37 Z2294 37),(R (R Z6546 u34 34) u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z713,(R Z4328 u22 22),Z713,Z713⟩,⟨(R u27 Z1377 27),Z5161,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2345,(R (R Z6721 u34 34) u98 98),Z2345,Z2345⟩⟩,⟨⟨Z193,Z3654,Z193,Z193⟩,⟨(R Z827 u112 112),(R Z4656 u112 112),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1528,(R (R Z5424 u22 22) u112 112),Z1528,Z1528⟩,⟨(R u101 Z2738 101),Z6940,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3854,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1014 u52 52),(R Z4790 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1650 128),Z6006,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2946,(R (R Z7205 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z602,Z4080,Z602,Z602⟩,⟨Z1208,(R Z4964 u22 22),Z1208,Z1208⟩,⟨Z2060,Z6263,Z2060,Z2060⟩,⟨(R Z3237 u47 47),Z7637,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z732,Z4398,Z732,Z732⟩,⟨Z1394,(R Z5201 u112 112),Z1394,Z1394⟩,⟨(R (R u111 Z2430 111) u112 112),(R (R Z6769 u34 34) u98 98),(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩⟩,⟨⟨Z296,Z3716,Z296,Z296⟩,⟨Z899,Z4696,Z899,Z899⟩,⟨Z1546,(R Z5455 u22 22),Z1546,Z1546⟩,⟨(R Z2830 u53 53),(R (R Z6999 u34 34) u98 98),(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,⟨(R u116 Z1035 116),(R Z4813 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6063 u34 34) u98 98),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2982 121),Z7295,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z637,(R Z4132 u22 22),Z637,Z637⟩,⟨Z1237,(R Z5066 u112 112),Z1237,Z1237⟩,⟨(R (R Z2139 u34 34) u44 44),(R (R Z6361 u34 34) u98 98),(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3563,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u111 Z765 111),Z4472,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u91 Z1428 91),(R Z5321 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),(R (R Z6842 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z349,Z3763,Z349,Z349⟩,⟨Z930,(R Z4740 u8 8),Z930,Z930⟩,⟨(R u91 Z1580 91),(R (R Z5507 u22 22) u124 124),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7070,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z512,(R Z3996 u8 8),Z512,Z512⟩,⟨(R (R Z1146 u85 85) u118 118),(R Z4857 u8 8),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u101 Z1901 101),(R (R Z6129 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z3111 57),Z7351,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z676,Z4170,Z676,Z676⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5090 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2251 108),(R (R Z6493 u34 34) u98 98),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3357⟩⟩,⟨⟨⟨Z174,Z3602,Z174,Z174⟩,⟨(R Z798 u8 8),Z4548,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1500,Z5354,Z1500,Z1500⟩,⟨(R u116 Z2674 116),Z6906,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z394,Z3816,Z394,Z394⟩,⟨(R u91 Z973 91),(R Z4764 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1629 u64 64),(R (R Z5844 u112 112) u124 124),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u57 Z2925 57),Z7146,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z566,(R Z4034 u8 8),Z566,Z566⟩,⟨Z1173,(R Z4922 u22 22),Z1173,Z1173⟩,⟨(R u101 Z1987 101),Z6192,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u54 Z3176 54),Z7442,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z694,Z4264,Z694,Z694⟩,⟨Z1344,Z5115,Z1344,Z1344⟩,⟨(R u101 Z2307 101),(R (R Z6562 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3432,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z702,(R Z4288 u112 112),Z702,Z702⟩,⟨Z1352,Z5132,Z1352,Z1352⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6621,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩⟩,⟨⟨Z180,Z3615,Z180,Z180⟩,⟨Z806,Z4572,Z806,Z806⟩,⟨Z1507,(R Z5370 u124 124),Z1507,Z1507⟩,⟨(R u116 Z2683 116),Z6917,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z399,Z3824,Z399,Z399⟩,⟨Z985,(R (R Z4769 u8 8) u22 22),Z985,Z985⟩,⟨(R u128 Z1636 128),Z5962,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u121 Z2932 121),Z7176,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z579,(R Z4044 u8 8),Z579,Z579⟩,⟨Z1184,Z4933,Z1184,Z1184⟩,⟨Z2011,Z6202,Z2011,Z2011⟩,⟨Z3194,Z7466,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z718,(R Z4352 u22 22),Z718,Z718⟩,⟨(R u91 Z1382 91),(R (R Z5175 u112 112) u124 124),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),Z6736,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3666,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4672 u112 112),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1535,(R Z5435 u22 22),Z1535,Z1535⟩,⟨(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z6957,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u116 Z1022 116),(R (R Z4800 u8 8) u22 22),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6034,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2951 57),Z7230,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4104,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4987,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u57 Z2070 57),Z6308,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7665,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z752,Z4424,Z752,Z752⟩,⟨(R u27 Z1399 27),(R Z5251 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2450,Z6785,Z2450,Z2450⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3735,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z911,Z4716,Z911,Z911⟩,⟨Z1553,(R (R Z5470 u22 22) u124 124),Z1553,Z1553⟩,⟨Z2845,Z7041,Z2845,Z2845⟩⟩,⟨⟨Z497,Z3885,Z497,Z497⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R Z4827 u8 8),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),Z6094,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7305,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,Z4144,Z647,Z647⟩,⟨Z1243,Z5075,Z1243,Z1243⟩,⟨(R u108 Z2147 108),Z6378,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z777,(R Z4504 u124 124),Z777,Z777⟩,⟨(R u21 Z1456 21),Z5328,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R Z2565 u34 34) u52 52),Z6884,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨Z382,Z3780,Z382,Z382⟩,⟨Z935,(R Z4749 u8 8),Z935,Z935⟩,⟨(R u91 Z1591 91),(R Z5568 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u128 Z2894 128),(R (R Z7085 u34 34) u98 98),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4008 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1151 21),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1935 101),Z6140,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z3132 121),Z7375,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z681,Z4182,Z681,Z681⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5098 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6512,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3439,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z706,Z4300,Z706,Z706⟩,⟨Z1356,Z5137,Z1356,Z1356⟩,⟨Z2330,Z6666,Z2330,Z2330⟩⟩,⟨⟨Z185,Z3620,Z185,Z185⟩,⟨Z814,Z4588,Z814,Z814⟩,⟨Z1516,(R (R Z5400 u112 112) u124 124),Z1516,Z1516⟩,⟨(R u116 Z2692 116),Z6924,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z403,Z3830,Z403,Z403⟩,⟨Z1000,(R Z4780 u8 8),Z1000,Z1000⟩,⟨Z1643,Z5986,Z1643,Z1643⟩,⟨(R u121 Z2936 121),Z7182,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4052,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1196 u85 85),(R Z4945 u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6238,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z3203,(R (R Z7523 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z722,(R Z4368 u22 22),Z722,Z722⟩,⟨(R u91 Z1387 91),(R Z5187 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2377 u112 112),Z6746,(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨Z287,Z3690,Z287,Z287⟩,⟨(R u65 Z866 65),Z4680,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1539,(R Z5443 u22 22),Z1539,Z1539⟩,⟨Z2811,Z6976,Z2811,Z2811⟩⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,⟨(R u116 Z1028 116),(R (R Z4804 u8 8) u22 22),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6046,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u57 Z2955 57),Z7242,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4116,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1229,(R (R Z5039 u112 112) u124 124),Z1229,Z1229⟩,⟨(R u121 Z2100 121),(R (R Z6312 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u128 Z3294 128),(R (R Z7695 u34 34) u98 98),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3539,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u111 Z757 111),Z4446,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u27 Z1403 27),(R Z5282 u124 124),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2488,(R (R Z6819 u34 34) u98 98),Z2488,Z2488⟩⟩,⟨⟨Z331,Z3746,Z331,Z331⟩,⟨Z920,(R Z4733 u8 8),Z920,Z920⟩,⟨(R u27 Z1560 27),(R (R Z5490 u22 22) u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2856,Z7047,Z2856,Z2856⟩⟩,⟨⟨Z504,(R Z3980 u8 8),Z504,Z504⟩,⟨Z1133,(R Z4838 u8 8),Z1133,Z1133⟩,⟨(R u101 Z1892 101),Z6106,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7332,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,Z4154,Z669,Z669⟩,⟨Z1249,(R Z5081 u112 112),Z1249,Z1249⟩,⟨(R u108 Z2159 108),(R (R Z6454 u34 34) u98 98),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3337⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3579,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z783,(R Z4528 u112 112),Z783,Z783⟩,⟨Z1476,Z5340,Z1476,Z1476⟩,⟨Z2594,(R (R Z6891 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨Z386,Z3787,Z386,Z386⟩,⟨(R u27 Z947 27),(R Z4754 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1598 91),(R Z5656 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2904 116),Z7112,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4016 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1158,Z4905,Z1158,Z1158⟩,⟨(R u37 (R u35 Z1959 35) 37),Z6169,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨(R u121 Z3149 121),Z7423,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z685,Z4216,Z685,Z685⟩,⟨Z1321,Z5102,Z1321,Z1321⟩,⟨(R u37 Z2281 37),(R (R Z6539 u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z710,(R Z4316 u22 22),Z710,Z710⟩,⟨(R u27 Z1365 27),(R Z5150 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2339,Z6717,Z2339,Z2339⟩⟩,⟨⟨Z190,Z3649,Z190,Z190⟩,⟨Z824,Z4616,Z824,Z824⟩,⟨(R Z1525 u22 22),(R Z5418 u22 22),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R u116 Z2697 116) u124 124),Z6935,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3839,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1011 u52 52),(R Z4787 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1647 128),(R (R Z5992 u34 34) u98 98),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u121 Z2943 121),Z7194,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z596,Z4068,Z596,Z596⟩,⟨(R Z1200 u85 85),(R (R Z4959 u22 22) u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2056,(R (R Z6254 u34 34) u98 98),Z2056,Z2056⟩,⟨(R Z3233 u64 64),Z7544,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z726,Z4384,Z726,Z726⟩,⟨(R u91 Z1391 91),Z5192,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2381 u112 112),Z6756,(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨Z293,Z3696,Z293,Z293⟩,⟨Z887,Z4688,Z887,Z887⟩,⟨Z1543,(R (R Z5451 u22 22) u124 124),Z1543,Z1543⟩,⟨(R Z2827 u53 53),Z6990,(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨Z480,Z3876,Z480,Z480⟩,⟨Z1032,(R (R (R Z4810 u8 8) u22 22) u124 124),Z1032,Z1032⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨(R u121 Z2979 121),(R (R Z7255 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z628,Z4126,Z628,Z628⟩,⟨Z1233,Z5061,Z1233,Z1233⟩,⟨Z2124,Z6328,Z2124,Z2124⟩,⟨(R u128 (R Z3312 u124 124) 128),(R (R Z7757 u34 34) u98 98),(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z761,(R Z4460 u124 124),Z761,Z761⟩,⟨(R u91 Z1423 91),(R Z5314 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2511 u33 33) u53 53),(R (R Z6829 u34 34) u98 98),(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩⟩,⟨⟨Z343,Z3758,Z343,Z343⟩,⟨Z925,(R Z4737 u8 8),Z925,Z925⟩,⟨(R u27 Z1570 27),(R Z5497 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u54 Z2863 54),Z7060,(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨Z509,(R (R Z3990 u8 8) u22 22),Z509,Z509⟩,⟨(R (R Z1143 u85 85) u118 118),(R (R Z4846 u8 8) u124 124),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u101 Z1897 101),Z6123,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7341,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z673,(R Z4164 u112 112),Z673,Z673⟩,⟨Z1253,Z5087,Z1253,Z1253⟩,⟨(R (R Z2193 u44 44) u47 47),Z6464,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3352⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3596,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z790,Z4540,Z790,Z790⟩,⟨Z1496,Z5350,Z1496,Z1496⟩,⟨(R u116 Z2621 116),Z6901,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z390,Z3811,Z390,Z390⟩,⟨(R u91 Z967 91),(R Z4758 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1617,(R (R Z5735 u112 112) u124 124),Z1617,Z1617⟩,⟨(R u57 Z2917 57),(R (R Z7129 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4026 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1164 21),(R Z4914 u112 112),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6178,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u54 Z3166 54),Z7432,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z689,Z4246,Z689,Z689⟩,⟨Z1330,(R Z5112 u124 124),Z1330,Z1330⟩,⟨(R u37 Z2296 37),(R (R Z6547 u34 34) u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z714,(R Z4332 u22 22),Z714,Z714⟩,⟨(R u91 Z1378 91),(R Z5162 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,Z6723,Z2348,Z2348⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3656,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z828 u112 112),(R Z4660 u112 112),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1529,(R Z5427 u22 22),Z1529,Z1529⟩,⟨(R u101 Z2740 101),Z6944,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z429,Z3858,Z429,Z429⟩,⟨Z1016,(R (R Z4792 u8 8) u112 112),Z1016,Z1016⟩,⟨(R u128 Z1651 128),Z6008,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u57 Z2947 57),Z7207,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z603,Z4084,Z603,Z603⟩,⟨Z1210,Z4966,Z1210,Z1210⟩,⟨(R Z2061 u112 112),Z6270,(R Z2061 u112 112),(R Z2061 u112 112)⟩,⟨(R u128 Z3239 128),(R (R Z7644 u34 34) u98 98),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3514,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z746 u47 47),Z4404,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u27 Z1395 27),(R Z5210 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R u111 Z2431 111) u112 112),Z6771,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩⟩,⟨⟨Z297,Z3718,Z297,Z297⟩,⟨(R Z904 u22 22),(R Z4700 u124 124),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1547,(R (R Z5457 u22 22) u112 112),Z1547,Z1547⟩,⟨Z2834,Z7010,Z2834,Z2834⟩⟩,⟨⟨Z485,Z3881,Z485,Z485⟩,⟨Z1036,(R Z4816 u8 8),Z1036,Z1036⟩,⟨(R u108 Z1862 108),(R (R Z6064 u34 34) u98 98),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2998 u124 124),Z7296,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z639 u5 5),Z4134,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1238,Z5069,Z1238,Z1238⟩,⟨(R Z2140 u44 44),(R (R Z6362 u34 34) u98 98),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u111 Z766 111),Z4476,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R Z1446 u124 124),(R Z5323 u22 22),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2537,(R (R Z6846 u34 34) u98 98),Z2537,Z2537⟩⟩,⟨⟨Z350,Z3764,Z350,Z350⟩,⟨Z931,(R Z4742 u8 8),Z931,Z931⟩,⟨(R u91 Z1584 91),(R Z5508 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R Z7072 u34 34) u98 98),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4000 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1147 u118 118),(R Z4864 u8 8),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1902 101),(R (R Z6130 u34 34) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z3112 57),(R (R Z7354 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z677,Z4172,Z677,Z677⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5091 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2253 108),(R (R Z6494 u34 34) u98 98),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3359⟩⟩,⟨⟨⟨Z175,Z3603,Z175,Z175⟩,⟨(R Z799 u8 8),Z4552,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1501,(R Z5356 u112 112),Z1501,Z1501⟩,⟨(R u116 Z2676 116),(R (R Z6907 u34 34) u98 98),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z395,Z3817,Z395,Z395⟩,⟨(R u91 Z977 91),(R (R Z4765 u8 8) u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1630 u64 64),(R (R Z5847 u112 112) u124 124),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u57 Z2926 57),Z7150,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z567,(R Z4036 u8 8),Z567,Z567⟩,⟨Z1180,Z4924,Z1180,Z1180⟩,⟨(R u101 Z1988 101),(R (R Z6193 u34 34) u98 98),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u54 Z3178 54),(R (R Z7445 u34 34) u98 98),(R u54 Z3178 54),(R u54 Z3178 54)⟩⟩,⟨⟨Z698,Z4268,Z698,Z698⟩,⟨Z1345,Z5123,Z1345,Z1345⟩,⟨(R u101 Z2310 101),(R (R Z6563 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z703,Z4290,Z703,Z703⟩,⟨Z1353,Z5134,Z1353,Z1353⟩,⟨(R u101 Z2320 101),Z6622,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z181,Z3616,Z181,Z181⟩,⟨Z808,Z4576,Z808,Z808⟩,⟨Z1510,Z5371,Z1510,Z1510⟩,⟨(R u116 Z2685 116),Z6920,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z400,Z3825,Z400,Z400⟩,⟨Z989,(R Z4771 u8 8),Z989,Z989⟩,⟨Z1640,Z5966,Z1640,Z1640⟩,⟨(R u121 Z2933 121),Z7177,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z582,(R Z4046 u8 8),Z582,Z582⟩,⟨Z1193,(R Z4934 u124 124),Z1193,Z1193⟩,⟨Z2028,Z6204,Z2028,Z2028⟩,⟨(R u128 Z3196 128),Z7477,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z719,(R Z4356 u22 22),Z719,Z719⟩,⟨(R u91 Z1383 91),(R Z5176 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2373,Z6737,Z2373,Z2373⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3668,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4674,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1536,(R (R Z5436 u22 22) u112 112),Z1536,Z1536⟩,⟨(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z6971,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54)⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u116 Z1025 116),(R (R Z4801 u8 8) u22 22),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u35 Z1773 35),Z6038,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u57 Z2952 57),Z7232,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z608,Z4108,Z608,Z608⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5005 u112 112),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u57 Z2076 57),(R (R Z6309 u34 34) u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u111 Z3251 111),Z7676,(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z753,Z4428,Z753,Z753⟩,⟨(R u27 Z1400 27),(R Z5261 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6787,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3739,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z913,Z4720,Z913,Z913⟩,⟨(R u27 Z1554 27),(R (R Z5474 u22 22) u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2850,Z7042,Z2850,Z2850⟩⟩,⟨⟨Z498,(R Z3974 u8 8),Z498,Z498⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R Z4828 u8 8),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u101 Z1889 101),Z6096,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7308,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z665,Z4148,Z665,Z665⟩,⟨Z1244,Z5076,Z1244,Z1244⟩,⟨Z2150,Z6380,Z2150,Z2150⟩,Z3325⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3574,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z778,Z4508,Z778,Z778⟩,⟨(R u21 Z1461 21),Z5329,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u116 Z2571 116),Z6885,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z383,Z3782,Z383,Z383⟩,⟨Z936,(R Z4751 u8 8),Z936,Z936⟩,⟨(R u91 Z1592 91),(R (R Z5569 u112 112) u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2895,Z7093,Z2895,Z2895⟩⟩,⟨⟨(R u91 Z544 91),(R Z4010 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 Z1152 21),(R (R Z4887 u8 8) u112 112),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1940 101),Z6146,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z3136 121),Z7386,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z682,Z4184,Z682,Z682⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5099 u22 22) u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6526,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z707,(R Z4304 u124 124),Z707,Z707⟩,⟨Z1357,(R Z5141 u112 112),Z1357,Z1357⟩,⟨Z2332,Z6713,Z2332,Z2332⟩⟩,⟨⟨Z186,Z3642,Z186,Z186⟩,⟨Z815,(R Z4596 u112 112),Z815,Z815⟩,⟨Z1519,(R Z5415 u124 124),Z1519,Z1519⟩,⟨(R (R u116 Z2694 116) u124 124),Z6926,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z404,Z3833,Z404,Z404⟩,⟨Z1001,(R (R Z4781 u8 8) u124 124),Z1001,Z1001⟩,⟨Z1644,(R (R Z5989 u34 34) u98 98),Z1644,Z1644⟩,⟨(R u121 Z2939 121),Z7186,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z591 u44 44),Z4056,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1197 u85 85),(R Z4952 u22 22),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6246,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z3209 u118 118),(R (R Z7525 u34 34) u98 98),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z723,Z4372,Z723,Z723⟩,⟨(R u91 Z1388 91),Z5189,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2378 u112 112),Z6749,(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨Z288,Z3691,Z288,Z288⟩,⟨(R u65 Z872 65),(R Z4682 u124 124),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1540,(R Z5444 u22 22),Z1540,Z1540⟩,⟨Z2813,Z6980,Z2813,Z2813⟩⟩,⟨⟨Z471,Z3873,Z471,Z471⟩,⟨Z1029,(R (R (R Z4806 u8 8) u22 22) u112 112),Z1029,Z1029⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6048,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u57 Z2956 57),Z7246,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z612,Z4120,Z612,Z612⟩,⟨Z1230,(R Z5051 u124 124),Z1230,Z1230⟩,⟨(R u121 Z2106 121),Z6317,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u128 Z3299 128),Z7721,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z758,Z4448,Z758,Z758⟩,⟨(R u27 Z1404 27),(R Z5294 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2490 57),Z6821,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z332,Z3747,Z332,Z332⟩,⟨Z921,(R Z4734 u8 8),Z921,Z921⟩,⟨(R u27 Z1564 27),(R (R (R Z5491 u22 22) u112 112) u124 124),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2857,Z7051,Z2857,Z2857⟩⟩,⟨⟨Z506,(R Z3982 u8 8),Z506,Z506⟩,⟨Z1135,(R Z4839 u8 8),Z1135,Z1135⟩,⟨(R u101 Z1893 101),Z6108,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R Z7333 u34 34) u98 98),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z670,Z4156,Z670,Z670⟩,⟨Z1250,Z5084,Z1250,Z1250⟩,⟨Z2162,(R (R Z6455 u34 34) u98 98),Z2162,Z2162⟩,Z3339⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3589,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z784,Z4530,Z784,Z784⟩,⟨Z1483,Z5341,Z1483,Z1483⟩,⟨(R u35 Z2606 35),Z6893,(R u35 Z2606 35),(R u35 Z2606 35)⟩⟩,⟨⟨Z387,Z3789,Z387,Z387⟩,⟨(R u27 Z951 27),(R Z4755 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1606,(R Z5677 u124 124),Z1606,Z1606⟩,⟨(R u128 Z2905 128),Z7116,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4020 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1160 21),(R Z4906 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1961 37),Z6170,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z3150 121),(R (R Z7424 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z686,(R Z4228 u112 112),Z686,Z686⟩,⟨Z1324,Z5104,Z1324,Z1324⟩,⟨(R u37 Z2284 37),(R (R Z6540 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z711,(R Z4320 u22 22),Z711,Z711⟩,⟨(R u27 Z1371 27),Z5155,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2341,Z6719,Z2341,Z2341⟩⟩,⟨⟨Z191,Z3651,Z191,Z191⟩,⟨(R Z825 u112 112),Z4636,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R Z1526 u22 22),(R Z5419 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R u116 Z2698 116) u124 124),(R (R Z6936 u34 34) u98 98),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u1 Z411 1),Z3840,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1012 u52 52),(R Z4788 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u128 Z1648 128),Z5998,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u121 Z2944 121),Z7196,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4072,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1201,(R Z4962 u22 22),Z1201,Z1201⟩,⟨(R Z2058 u112 112),(R (R Z6256 u34 34) u98 98),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7555,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z727,Z4388,Z727,Z727⟩,⟨(R u91 Z1392 91),Z5195,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 Z2427 111),Z6764,(R u111 Z2427 111),(R u111 Z2427 111)⟩⟩,⟨⟨Z294,Z3708,Z294,Z294⟩,⟨Z892,Z4690,Z892,Z892⟩,⟨Z1544,(R Z5452 u22 22),Z1544,Z1544⟩,⟨(R Z2828 u53 53),(R (R Z6993 u34 34) u98 98),(R Z2828 u53 53),(R Z2828 u53 53)⟩⟩,⟨⟨Z481,Z3878,Z481,Z481⟩,⟨(R u116 Z1033 116),(R (R Z4811 u8 8) u22 22),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u35 Z1825 35),(R (R Z6061 u34 34) u98 98),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u121 Z2980 121),Z7266,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z630,Z4128,Z630,Z630⟩,⟨Z1235,Z5062,Z1235,Z1235⟩,⟨Z2136,Z6342,Z2136,Z2136⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),Z7806,(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3550,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u111 Z763 111),Z4464,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u91 Z1425 91),(R Z5315 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2516 121),Z6837,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z347,Z3760,Z347,Z347⟩,⟨Z927,(R Z4738 u8 8),Z927,Z927⟩,⟨(R u27 Z1571 27),(R (R Z5503 u22 22) u124 124),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2869,Z7062,Z2869,Z2869⟩⟩,⟨⟨Z510,(R (R Z3992 u8 8) u22 22),Z510,Z510⟩,⟨(R (R Z1144 u85 85) u118 118),(R Z4847 u8 8),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u101 Z1898 101),Z6124,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z3105,(R (R Z7343 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z674,Z4166,Z674,Z674⟩,⟨Z1254,(R Z5088 u22 22),Z1254,Z1254⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6470,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3353⟩⟩,⟨⟨⟨Z172,Z3598,Z172,Z172⟩,⟨Z793,(R Z4544 u124 124),Z793,Z793⟩,⟨(R Z1498 u85 85),Z5351,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u116 Z2627 116),Z6902,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z391,Z3813,Z391,Z391⟩,⟨(R u91 Z970 91),(R Z4759 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,(R Z5737 u112 112),Z1620,Z1620⟩,⟨(R u57 Z2923 57),(R (R Z7131 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z560,(R Z4028 u8 8),Z560,Z560⟩,⟨Z1167,Z4917,Z1167,Z1167⟩,⟨(R u37 Z1974 37),Z6186,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u54 Z3167 54),(R (R Z7434 u34 34) u98 98),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z690,(R Z4256 u22 22),Z690,Z690⟩,⟨Z1331,Z5113,Z1331,Z1331⟩,⟨(R Z2299 u47 47),(R (R Z6548 u34 34) u98 98),(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z715,(R Z4336 u22 22),Z715,Z715⟩,⟨(R u91 Z1379 91),Z5164,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),Z6729,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3661,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z829 u112 112),(R (R Z4664 u112 112) u124 124),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1530,(R (R Z5428 u22 22) u124 124),Z1530,Z1530⟩,⟨(R u54 Z2764 54),(R (R Z6949 u34 34) u98 98),(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1018,(R Z4795 u8 8),Z1018,Z1018⟩,⟨(R u128 Z1652 128),Z6022,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u57 Z2948 57),Z7209,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4096 u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1219,Z4975,Z1219,Z1219⟩,⟨(R Z2062 u112 112),Z6272,(R Z2062 u112 112),(R Z2062 u112 112)⟩,⟨(R u128 (R u111 Z3240 111) 128),(R (R Z7646 u34 34) u98 98),(R u128 (R u111 Z3240 111) 128),(R u128 (R u111 Z3240 111) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3515,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z747 u47 47),Z4408,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u27 Z1396 27),(R (R Z5215 u22 22) u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R u111 Z2432 111) u112 112),Z6779,(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩⟩,⟨⟨Z298,Z3719,Z298,Z298⟩,⟨(R Z906 u22 22),Z4704,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1549,(R Z5460 u22 22),Z1549,Z1549⟩,⟨Z2836,Z7014,Z2836,Z2836⟩⟩,⟨⟨Z486,Z3882,Z486,Z486⟩,⟨(R u21 Z1053 21),(R (R Z4819 u8 8) u112 112),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u116 Z1863 116),Z6070,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2999,(R (R Z7297 u34 34) u98 98),Z2999,Z2999⟩⟩,⟨⟨(R Z640 u5 5),Z4136,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1239,(R Z5070 u124 124),Z1239,Z1239⟩,⟨(R (R Z2141 u34 34) u44 44),(R (R Z6363 u34 34) u98 98),(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u111 Z768 111),Z4490,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1447,(R (R Z5324 u22 22) u124 124),Z1447,Z1447⟩,⟨Z2541,Z6857,Z2541,Z2541⟩⟩,⟨⟨Z352,Z3773,Z352,Z352⟩,⟨Z932,(R (R Z4744 u8 8) u112 112),Z932,Z932⟩,⟨(R u91 Z1585 91),(R Z5514 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2891 116),Z7074,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4002 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1148,(R (R Z4869 u8 8) u112 112),Z1148,Z1148⟩,⟨(R u101 Z1903 101),(R (R Z6131 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z3117 57),(R (R Z7356 u34 34) u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z678,Z4176,Z678,Z678⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5093 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2258 108),(R (R Z6495 u34 34) u98 98),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3372⟩⟩,⟨⟨⟨Z176,Z3604,Z176,Z176⟩,⟨(R Z801 u8 8),Z4556,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1503,(R Z5360 u124 124),Z1503,Z1503⟩,⟨(R u116 Z2677 116),Z6909,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z396,Z3818,Z396,Z396⟩,⟨(R u91 Z979 91),(R Z4766 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1631 u64 64),Z5954,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u57 Z2929 57),Z7161,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z570,(R (R Z4038 u8 8) u124 124),Z570,Z570⟩,⟨Z1181,Z4926,Z1181,Z1181⟩,⟨(R u111 (R u101 Z1998 101) 111),(R (R Z6194 u34 34) u98 98),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R Z3181 u64 64),(R (R Z7447 u34 34) u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z699,Z4272,Z699,Z699⟩,⟨Z1347,Z5127,Z1347,Z1347⟩,⟨(R u101 Z2311 101),(R (R Z6564 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39843 ok39843)
