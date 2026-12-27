import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s33861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 57349) (lf 57349)) (node (lf 12483674284) (lf 9372080991117006307372) (lf 12483674284) (lf 12483674284)) (node (lf 126457663258758) (lf 1062937482117349408) (lf 126457663258758) (lf 126457663258758)) (node (lf 8855504637150434525356) (lf 1071960072789819452) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 792721505079361672) (lf 810734804009386014) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132503030800529) (lf 1135043461646352504) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832804037) (lf 8707583855704349605900) (lf 14832804037) (lf 14832804037)) (lf 1040503)) (node (node (lf 120407194837147) (lf 8264852997332330070040) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104751533025091634) (lf 16576544782) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555767837) (lf 1062952873400696846) (lf 53332555767837) (lf 53332555767837)) (lf 141304358887615)) (node (node (lf 35736342749213) (lf 8412679153700431380508) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 1112519962998456388) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 8191147090228696973344) (lf 15772459235) (lf 15772459235)) (lf 3490073))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 1941677) (lf 1117024661063794740) (lf 1941677) (lf 1941677)) (node (lf 1794253) (lf 1071960074534895676) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 1153029265336959044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670937) (lf 1008900884195442732) (lf 14295670937) (lf 14295670937)) (node (lf 11363716799950966136882) (lf 103366106611772) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1827031) (lf 9445579719443640451084) (lf 1827031) (lf 1827031)) (lf 8523833403)) (node (node (lf 51129237069837) (lf 8412426952121298173980) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504365) (lf 882803943993278496) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298154428528259072156) (lf 1071978764487606286) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023611969)) (node (node (lf 106113677910161) (lf 1144046257217454108) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268288241696) (lf 1153057309057876060) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911075) (lf 990879885126402080) (lf 16040911075) (lf 16040911075)) (lf 3391797))) (node (node (node (lf 900812294652559497) (lf 3219847) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34637904994319) (lf 9371846814931498893376) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465167) (lf 1153042460013756508) (lf 5436465167) (lf 5436465167)) (node (lf 111830139851395718072385586) (lf 1153043558988234832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 1008911879311720512) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 130853897306222) (lf 1515671) (lf 1515671)) (node (lf 16711852233) (lf 8781650055176219508748) (lf 16711852233) (lf 16711852233)) (lf 68727329366109)) (node (node (lf 10805813389) (lf 7084324429206577840156) (lf 10805813389) (lf 10805813389)) (node (lf 95507501207548606221221916) (lf 96762392371248) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194702) (lf 8117360110635189665818) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224686273)) (node (node (lf 8265006124671624741008) (lf 9297996775047603634216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197695665) (lf 990868892963012620) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361843262521384) (lf 8117414165925346115632) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3440961))) (node (node (node (lf 112161729937549) (lf 131956428505099) (lf 112161729937549) (lf 112161729937549)) (node (lf 1369129474381430828) (lf 1080989268317077576) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698602707) (lf 5903651734897633214476) (lf 14698602707) (lf 14698602707)) (lf 8121131093)) (node (node (lf 1319065) (lf 1144031962760986710) (lf 1319065) (lf 1319065)) (node (lf 4362543145) (lf 1112510063635562508) (lf 4362543145) (lf 4362543145)) (node (lf 6376087579) (lf 990879885126008846) (lf 6376087579) (lf 6376087579)) (lf 139104664395965)) (node (node (lf 52228882915343) (lf 8265006121918684200988) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697948) (lf 1112511166368432188) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010214945) (lf 8781532969282489057306) (lf 70925010214945) (lf 70925010214945)) (lf 3547567)) (node (node (lf 15503581351) (lf 7379562415175108132908) (lf 15503581351) (lf 15503581351)) (node (lf 11953940559313576148996) (lf 720660611901685786) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 8191345257408394657840) (lf 1941613) (lf 1941613)) (lf 3244369)))) (node (node (node (node (lf 90119) (lf 3342687) (lf 90119) (lf 90119)) (node (lf 15704998062) (lf 7084387492795500675124) (lf 15704998062) (lf 15704998062)) (node (lf 5436416069) (lf 882802293115224112) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 8781641074365243818044) (lf 1957999) (lf 1957999))) (node (node (lf 1237139) (lf 1008893187614048286) (lf 1237139) (lf 1237139)) (node (lf 8855234388183685070992) (lf 76974941167628) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1745093) (lf 792710505600253964) (lf 1745093) (lf 1745093)) (lf 2089207)) (node (node (lf 120409073901723) (lf 8264952076524132401176) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528627387) (lf 135804584968206) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839366271999406669852) (lf 990899676335603726) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140203773386943)) (node (node (lf 53330676293663) (lf 1080987066340999196) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325167) (lf 135804450734160) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 7231970441589584003104) (lf 7315693637) (lf 7315693637)) (lf 3277083))) (node (node (node (lf 84122371432583) (lf 3309935) (lf 84122371432583) (lf 84122371432583)) (node (lf 12685025453) (lf 8486367067296275890234) (lf 12685025453) (lf 12685025453)) (node (lf 1925339) (lf 999906878543347780) (lf 1925339) (lf 1925339)) (node (lf 9372026984762365821102) (lf 9445723865418042146884) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 116560313385106) (lf 963865987433283630) (lf 116560313385106) (lf 116560313385106)) (node (lf 1515701) (lf 107761267302468) (lf 1515701) (lf 1515701)) (node (lf 15101255893) (lf 8707745985290935238668) (lf 15101255893) (lf 15101255893)) (lf 16980599003)) (node (node (lf 51131384602653) (lf 9371657643955939688476) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860077) (lf 990890335050367008) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 6493974574551758274586) (lf 69825498701911) (lf 69825498701911)) (lf 70926620958785)) (node (node (lf 123705863938201) (lf 1080958479172468766) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691421857) (lf 1071986461069115443) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121016421) (lf 1153009474127659040) (lf 8121016421) (lf 8121016421)) (lf 3424567))) (node (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 9371909865326282195008) (lf 16040468655) (lf 16040468655)) (node (lf 1827023) (lf 1071986462813962348) (lf 1827023) (lf 1827023)) (node (lf 2007251) (lf 8781650099156684619868) (lf 2007251) (lf 2007251))) (node (node (lf 153933775577110) (lf 1144019868133081152) (lf 153933775577110) (lf 153933775577110)) (node (lf 1466519) (lf 98415686041612) (lf 1466519) (lf 1466519)) (node (lf 15101141145) (lf 720660604922314766) (lf 15101141145) (lf 15101141145)) (lf 141304224768221)) (node (node (lf 121506840682637) (lf 9150359765465805717532) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187765) (lf 1112518862144634928) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918370892693662) (lf 9445525683944693301274) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141303956119745)) (node (node (lf 15369412777) (lf 1080989266169593896) (lf 15369412777) (lf 15369412777)) (node (lf 9445602264933595545776) (lf 1152998479548645388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255283307) (lf 9445579739234849751088) (lf 8255283307) (lf 8255283307)) (lf 3195205))) (node (node (node (lf 9961593097067773902854) (lf 756690508969213980) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318524493969) (lf 1144046260170244168) (lf 97318524493969) (lf 97318524493969)) (node (lf 51132995625029) (lf 693631313797922828) (lf 51132995625029) (lf 51132995625029)) (lf 7852564565)) (node (node (lf 101715631349897) (lf 1144037460319125600) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526453) (lf 1062947927746248716) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 846773490995822606) (lf 14832853147) (lf 14832853147)) (lf 9445872513900345000124)) (node (node (lf 122606352326807) (lf 9150449837458353291292) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564735) (lf 1153024870713393212) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 1062934181703188506) (lf 15101321437) (lf 15101321437)) (lf 3244301)) (node (node (lf 3825606697) (lf 9371810775139363586092) (lf 3825606697) (lf 3825606697)) (node (lf 1026937276964864197) (lf 84671522799642) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1639370194860933164) (lf 8707863098672456384560) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 7379562419573154644020) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 1062946278210371632) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538449985582) (lf 9445732868219250393148) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161207443) (lf 1144001176435408926) (lf 14161207443) (lf 14161207443)) (node (lf 434227) (lf 12013600782) (lf 434227) (lf 434227)) (node (lf 16443482325) (lf 8781442889593360089100) (lf 16443482325) (lf 16443482325)) (lf 13872528070710259515448)) (node (node (lf 981886983952629915) (lf 8412724187497681911832) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325083) (lf 135805658841102) (lf 12819325083) (lf 12819325083)) (node (lf 139103053766869) (lf 120952453726222) (lf 139103053766869) (lf 139103053766869)) (lf 9445881518900173848766)) (node (node (lf 10625612834976808796184) (lf 1080989265364287516) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738356162593) (lf 135805524607056) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789637) (lf 8707709967489032486944) (lf 15369789637) (lf 15369789637)) (lf 3277089))) (node (node (node (lf 92919001391241) (lf 3539315) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812916909) (lf 9371810782835944980538) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758931085) (lf 120955406614608) (lf 13758931085) (lf 13758931085)) (node (lf 132507192107185) (lf 8781713136357328388164) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838675991) (lf 1135006071808557108) (lf 5838675991) (lf 5838675991)) (node (lf 16443220149) (lf 120958292656220) (lf 16443220149) (lf 16443220149)) (node (lf 15101255881) (lf 1062926485121794060) (lf 15101255881) (lf 15101255881)) (lf 17114816699)) (node (node (lf 103914654638235) (lf 7822176177757792567324) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311925) (lf 1062947929088426016) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 8117288053041151606810) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002305)) (node (node (lf 106113677861009) (lf 8265006123018195828766) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744801) (lf 1153057310265835630) (lf 141300197744801) (lf 141300197744801)) (node (lf 6912811049) (lf 9445723845626832846880) (lf 6912811049) (lf 6912811049)) (lf 3440955))) (node (node (node (lf 1206988891270258698) (lf 85771571191836) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16040583343) (lf 9150593972437638709312) (lf 16040583343) (lf 16040583343)) (node (lf 1513262256791076936) (lf 792710503452491788) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056419) (lf 8781713150650979549278) (lf 2056419) (lf 2056419))) (node (node (lf 153935386247193) (lf 1117002668415320136) (lf 153935386247193) (lf 153935386247193)) (node (lf 1368215) (lf 1112477078286237708) (lf 1368215) (lf 1368215)) (node (lf 1008923978503880856) (lf 84667764260878) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139105067049149)) (node (node (lf 14832607389) (lf 8264952078723155656732) (lf 14832607389) (lf 14832607389)) (node (lf 103916399665309) (lf 1153057306105086000) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329693) (lf 8191201130125690634266) (lf 70925010329693) (lf 70925010329693)) (lf 9482770506747171569856)) (node (node (lf 15302295720) (lf 7084360466799689891884) (lf 15302295720) (lf 15302295720)) (node (lf 9445602263833815416992) (lf 103363220307982) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906726115) (lf 8707746005082144538672) (lf 15906726115) (lf 15906726115)) (lf 3342661))) (node (node (node (lf 88520417976457) (lf 864776900026302492) (lf 88520417976457) (lf 88520417976457)) (node (lf 132503030849681) (lf 1117024664016584800) (lf 132503030849681) (lf 132503030849681)) (node (lf 1531287650685304900) (lf 8781343810401557757964) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16712114357)) (node (node (lf 1269787) (lf 136355549151352) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 1153019920293822476) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 999895880608120846) (lf 14698569883) (lf 14698569883)) (lf 2089087)) (node (node (lf 855771900802187414) (lf 8486403079600620503068) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523358271) (lf 990899682174271556) (lf 8523358271) (lf 8523358271)) (node (lf 15101321377) (lf 8781641055673546145818) (lf 15101321377) (lf 15101321377)) (lf 3162383)) (node (node (lf 97318121824393) (lf 9371909854331165917228) (lf 97318121824393) (lf 97318121824393)) (node (lf 125358554316997) (lf 1071941382837223450) (lf 125358554316997) (lf 125358554316997)) (node (lf 139104396091627) (lf 8117450201319434911804) (lf 139104396091627) (lf 139104396091627)) (lf 3408215)))) (node (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 9371810779537410097204) (lf 11879686285) (lf 11879686285)) (node (lf 876635) (lf 103363220471868) (lf 876635) (lf 876635)) (node (lf 132507192058031) (lf 990899676335702084) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147990675) (lf 783720902826508332) (lf 12147990675) (lf 12147990675)) (node (lf 1482931) (lf 98417029218336) (lf 1482931) (lf 1482931)) (node (lf 1540295949585891350) (lf 8117414146134136815628) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 2056315)) (node (node (lf 18143888236557) (lf 6198817663272125448220) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026805) (lf 135800021450778) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344076) (lf 999920069864292366) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023841377)) (node (node (lf 10625756967207516209176) (lf 9150620974244193681436) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221944865) (lf 140749501890640) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547845) (lf 8117450185926272122912) (lf 16443547845) (lf 16443547845)) (lf 3211569))) (node (node (node (lf 756688309946753158) (lf 3449251) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15906218125) (lf 7896107289032050409536) (lf 15906218125) (lf 15906218125)) (node (lf 1062970472097415308) (lf 140746616209488) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507124990128) (lf 1071977664975962192) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10268893319) (lf 1026922979286351930) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 129754385678444) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430052505) (lf 8707854071681992327180) (lf 14430052505) (lf 14430052505)) (lf 68727732019293)) (node (node (lf 14832345243) (lf 8486258964412544385052) (lf 14832345243) (lf 14832345243)) (node (lf 33538661785629) (lf 1153019921635999776) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862875) (lf 9445453626350655242266) (lf 140202833862875) (lf 140202833862875)) (lf 141304358904001)) (node (node (lf 7084274890716363292816) (lf 1080973872335487006) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557105825) (lf 792710509358350348) (lf 106115557105825) (lf 106115557105825)) (node (lf 8120770601) (lf 8781713116566119088160) (lf 8120770601) (lf 8120770601)) (lf 3309885))) (node (node (node (lf 112711552868493) (lf 131952938606636) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622125) (lf 1135039060378615872) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 990868890009583628) (lf 5839167571) (lf 5839167571)) (lf 9224480056518695862450)) (node (node (lf 88520954929289) (lf 131955623592020) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515577) (lf 1112496869495832588) (lf 1515577) (lf 1515577)) (node (lf 1117015867118911640) (lf 792721498568917006) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224653501)) (node (node (lf 18144022454287) (lf 8486340029205837201436) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472885) (lf 135802303152188) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329633) (lf 882790194729222170) (lf 70925010329633) (lf 70925010329633)) (lf 3162371)) (node (node (lf 6912548903) (lf 7084387488397454164012) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 122054918258702) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 999895880608383024) (lf 16846282987) (lf 16846282987)) (lf 3293515))) (node (node (node (lf 87970662154376) (lf 131951865495580) (lf 87970662154376) (lf 87970662154376)) (node (lf 132504104607917) (lf 1117024664285020260) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 7231844329804901122060) (lf 1745107) (lf 1745107)) (lf 16443547861)) (node (node (lf 85232590957989897477251082) (lf 1144050654458658936) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622825) (lf 103366105989134) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057755) (lf 882808885621522446) (lf 68725987057755) (lf 68725987057755)) (lf 115457138711704186634616894)) (node (node (lf 999903581619609750) (lf 8265096193911231774748) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953575611) (lf 1062957276212330564) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474209) (lf 6936768493214165762080) (lf 141302345474209) (lf 141302345474209)) (lf 3326223)) (node (node (lf 101716705222793) (lf 1135039059036438572) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503794311) (lf 882793497022201888) (lf 15503794311) (lf 15503794311)) (node (lf 132507057823917) (lf 9445615774628938547260) (lf 132507057823917) (lf 132507057823917)) (lf 3195229))))) (node (node (node (node (node (lf 90117) (lf 3211615) (lf 90117) (lf 90117)) (node (lf 15704899756) (lf 8265042160611307880494) (lf 15704899756) (lf 15704899756)) (node (lf 126458200129670) (lf 1071944681372106784) (lf 126458200129670) (lf 126458200129670)) (node (lf 9298240007368015970476) (lf 1153024867290447932) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 837756401773658142) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 1144050660901109880) (lf 132504104607889) (lf 132504104607889)) (node (lf 16443482325) (lf 8781370831999322030092) (lf 16443482325) (lf 16443482325)) (lf 974951)) (node (node (lf 102814874558611) (lf 8264898033328603856920) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178124558541550665754) (lf 120958292295694) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 1071960072789655566) (lf 68725987057693) (lf 68725987057693)) (lf 141304358756543)) (node (node (lf 53328528793629) (lf 9150548916650155622428) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 1153029268759904324) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 8707655924293503942688) (lf 15772475619) (lf 15772475619)) (lf 3522841))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (node (lf 12684992653) (lf 1144046258828066868) (lf 12684992653) (lf 12684992653)) (node (lf 1925325) (lf 1153024867827712060) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 8191345268403510935620) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14295670941) (lf 131952939237420) (lf 14295670941) (lf 14295670941)) (node (lf 1387172460663054386) (lf 135802303610940) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14967038103) (lf 882782498147827724) (lf 14967038103) (lf 14967038103)) (lf 8255266875)) (node (node (lf 51131384569883) (lf 1080950782456741916) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064504349) (lf 1112496870838009888) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976408625308) (lf 1153043558988234766) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889590881)) (node (node (lf 123705863954577) (lf 9298275991627431346204) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228421268288176160) (lf 1112518865231642718) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15504007335) (lf 999887084515360800) (lf 15504007335) (lf 15504007335)) (lf 3506485))) (node (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 61026184060943) (lf 8265096213702441074752) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449862223) (lf 1062971566977810526) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1071986461069115472) (lf 2023669) (lf 2023669))) (node (node (lf 14429642887) (lf 131954281414720) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 135805659054190) (lf 2023609) (lf 2023609)) (node (lf 14295834777) (lf 9445732841830971326476) (lf 14295834777) (lf 14295834777)) (lf 68726792364093)) (node (node (lf 12684894365) (lf 7379472334386467536924) (lf 12684894365) (lf 12684894365)) (node (lf 95509714830349899919622172) (lf 96765009854512) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8265145767599913156766) (lf 8191147086930162090010) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224555201)) (node (node (lf 8265006124671490523280) (lf 8265006128515753967656) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197695649) (lf 999876092217769996) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925227) (lf 8191201142220318539824) (lf 1925227) (lf 1925227)) (lf 3522881))) (node (node (node (lf 918828892453732493) (lf 131956428505155) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1369129474381430824) (lf 1080990367828721736) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698569875) (lf 6493947545257412608012) (lf 14698569875) (lf 14698569875)) (lf 8389566565)) (node (node (lf 12416393353) (lf 1026943870007279712) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 999876089398845452) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 999887084514967566) (lf 14967087323) (lf 14967087323)) (lf 139104127525053)) (node (node (lf 88521357615255) (lf 8412580074508629049372) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401632412) (lf 1062952878165819452) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 12987084341976450695200) (lf 9445615755937240875034) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3383707)) (node (node (lf 15503515783) (lf 1080969475228434476) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 792718205939744794) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792478821) (lf 8707854091473201627184) (lf 68726792478821) (lf 68726792478821)) (lf 3260753)))) (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 8264979113515059462196) (lf 1417261) (lf 1417261)) (node (lf 1646789) (lf 96766150705200) (lf 1646789) (lf 1646789)) (node (lf 69826438324271) (lf 9445723861019995635772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269907) (lf 1026907586123563038) (lf 1269907) (lf 1269907)) (node (lf 8855301943827497320592) (lf 98415687041036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2007253) (lf 8117360102938608271372) (lf 2007253) (lf 2007253)) (lf 2023655)) (node (node (lf 120409073868947) (lf 8265006119719660945432) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107355) (lf 129754385448974) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441861148) (lf 999906875724562446) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881521099734106334)) (node (node (lf 35736342732825) (lf 9150593952646429409308) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 122057803939920) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 846764696245076000) (lf 7852564549) (lf 7852564549)) (lf 3326235))) (node (node (node (lf 92918464454791) (lf 3342703) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686285) (lf 1080969476167958586) (lf 11879686285) (lf 11879686285)) (node (lf 128657491869900) (lf 1062957273326649412) (lf 128657491869900) (lf 128657491869900)) (node (lf 9372026984762097385646) (lf 8707863109667572662340) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 116560313417874) (lf 131953073455150) (lf 116560313417874) (lf 116560313417874)) (node (lf 16443187381) (lf 135802840481860) (lf 16443187381) (lf 16443187381)) (node (lf 14430150857) (lf 8781532961585907662860) (lf 14430150857) (lf 14430150857)) (lf 16980598971)) (node (node (lf 51131384569869) (lf 6346436651858344083484) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 1112510064977739808) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 6936696432321592819738) (lf 53332690001951) (lf 53332690001951)) (lf 14167680482238421270592)) (node (node (lf 106113677893777) (lf 9297933719155262193694) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744829) (lf 1071986465699643500) (lf 141300197744829) (lf 141300197744829)) (node (lf 6913040425) (lf 8191345248612301635616) (lf 6913040425) (lf 6913040425)) (lf 3473719))) (node (node (node (lf 24740957888517) (lf 3441023) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403519221927) (lf 8412724209487914467392) (lf 131403519221927) (lf 131403519221927)) (node (lf 1958095) (lf 1153051256106778732) (lf 1958095) (lf 1958095)) (node (lf 2007219) (lf 9445732885811436437596) (lf 2007219) (lf 2007219))) (node (node (lf 1261038684137005078) (lf 1008916277358231624) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1564839) (lf 135799081385996) (lf 1564839) (lf 1564839)) (node (lf 16711950489) (lf 792718200033984526) (lf 16711950489) (lf 16711950489)) (lf 141304224768189)) (node (node (lf 121508719763613) (lf 9297933718055750565916) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187757) (lf 1071953475719815216) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371950412022486253726) (lf 7231970438291049119770) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141303419248833)) (node (node (lf 15369412781) (lf 1080990365681238056) (lf 15369412781) (lf 15369412781)) (node (lf 9445602264933595545760) (lf 84671522357262) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449960547) (lf 882802289357127728) (lf 7449960547) (lf 7449960547)) (lf 3227973))) (node (node (node (lf 9961593105863866925062) (lf 774704907478728732) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030849705) (lf 1080987070099095636) (lf 132503030849705) (lf 132503030849705)) (node (lf 64327672045637) (lf 8117261023746805940236) (lf 64327672045637) (lf 64327672045637)) (lf 7852433461)) (node (node (lf 10805780617) (lf 131956697333860) (lf 10805780617) (lf 10805780617)) (node (lf 12416622761) (lf 1112518859728715788) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 882802288551657486) (lf 14967070931) (lf 14967070931)) (lf 9445872513899808129212)) (node (node (lf 122608365609119) (lf 9371810766343270563868) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592315) (lf 1153057306910392380) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 1071941381092147226) (lf 141302345490653) (lf 141302345490653)) (lf 3260685)) (node (node (lf 1333096279248805926) (lf 8265042159511796252716) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 116561924391109) (lf 990876589544407066) (lf 116561924391109) (lf 116561924391109)) (node (lf 1639378441399517228) (lf 8781650074967428808752) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 59927477723149) (lf 8265006135112823734324) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 1071953477465129008) (lf 745551) (lf 745551)) (node (lf 13503584176538181550126) (lf 8781713131959281877052) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161240211) (lf 900812294115098664) (lf 14161240211) (lf 14161240211)) (node (lf 483379) (lf 16577003534) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 9445525676248111906828) (lf 16443416773) (lf 16443416773)) (lf 17249018101)) (node (node (lf 981886983818403986) (lf 1080987066072563736) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856923) (lf 140754065293326) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218709) (lf 122052099571726) (lf 139103322218709) (lf 139103322218709)) (lf 9408965512754617893054)) (node (node (lf 10625756950164884652056) (lf 9150611967044938924060) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862583841) (lf 130849266335795) (lf 70922862583841) (lf 70922862583841)) (node (lf 134706081079493) (lf 8781496943784004911136) (lf 134706081079493) (lf 134706081079493)) (lf 3326241))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577741) (lf 1080987068354265146) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906611405) (lf 122054918258768) (lf 15906611405) (lf 15906611405)) (node (lf 141303419363505) (lf 9445795923012080205892) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5838725143) (lf 864793392700719162) (lf 5838725143) (lf 5838725143)) (node (lf 2007221) (lf 135804451094620) (lf 2007221) (lf 2007221)) (node (lf 16711950551) (lf 1071933684510752780) (lf 16711950551) (lf 16711950551)) (lf 16846119099)) (node (node (lf 121506840682651) (lf 7895963154052764991516) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221912093) (lf 1112518861070893088) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664186958) (lf 8191075029336124031002) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358969585)) (node (node (lf 123705863905425) (lf 1080969474288910366) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557171377) (lf 76974940864524) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121000009) (lf 8707863089876363362336) (lf 8121000009) (lf 8121000009)) (lf 3522875))) (node (node (node (lf 9887652997285959254020) (lf 16107307019) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176731410598) (lf 9371954901322555981888) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184723389923400) (lf 846753699786244108) (lf 184723389923400) (lf 184723389923400)) (node (lf 2056371) (lf 9445795937305731367006) (lf 2056371) (lf 2056371))) (node (node (lf 10805780631) (lf 1135017066924834888) (lf 10805780631) (lf 10805780631)) (node (lf 2023591) (lf 1112485874379390988) (lf 2023591) (lf 2023591)) (node (lf 1117015867253227672) (lf 990876586591076366) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224719069)) (node (node (lf 121508719730829) (lf 1080962877084827676) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021045) (lf 103359462211635) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051105) (lf 8707709964190497603610) (lf 53332690051105) (lf 53332690051105)) (lf 9482770506746634698944)) (node (node (lf 15302295724) (lf 8264952087519248678956) (lf 15302295724) (lf 15302295724)) (node (lf 565315) (lf 107761266884622) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 8781532981377116962864) (lf 16846266603) (lf 16846266603)) (lf 3162443))) (node (node (node (lf 97316510998665) (lf 1008892088102420508) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766697) (lf 1135039062526099552) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531287651155091524) (lf 9445426597056309575692) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 16980549861)) (node (node (lf 32437673631771) (lf 138554572406908) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 1153057303689166860) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 1062946276330831886) (lf 16846119067) (lf 16846119067)) (lf 70927023726687)) (node (node (lf 999887088878043286) (lf 1080973872201269276) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8523341883) (lf 999906881429028932) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490593) (lf 9445723842328297963546) (lf 141302345490593) (lf 141302345490593)) (lf 3211535)) (node (node (lf 12416589993) (lf 1080987067414741036) (lf 12416589993) (lf 12416589993)) (node (lf 13893181575) (lf 1153006176130039834) (lf 13893181575) (lf 13893181575)) (node (lf 139104127639781) (lf 8191237177614407335996) (lf 139104127639781) (lf 139104127639781)) (lf 3424599)))) (node (node (node (node (lf 1543626759) (lf 3244397) (lf 1543626759) (lf 1543626759)) (node (lf 15906250925) (lf 1080973873811882036) (lf 15906250925) (lf 15906250925)) (node (lf 745483) (lf 990895281242079292) (lf 745483) (lf 745483)) (node (lf 140203907735727) (lf 999906875724660804) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295474323) (lf 810742500590780460) (lf 14295474323) (lf 14295474323)) (node (lf 1532083) (lf 135800424562720) (lf 1532083) (lf 1532083)) (node (lf 1540295950055694358) (lf 8191201122429109239820) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 8523849851)) (node (node (lf 33537319477275) (lf 6346391615862070296604) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026797) (lf 1071941381091909658) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265136760400524181660) (lf 1062970465587003406) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023841345)) (node (node (lf 88521357631641) (lf 9298194926834138529820) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567473) (lf 140754065293392) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260036) (lf 8191237162221244547104) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309873))) (node (node (node (lf 900803498022609030) (lf 3506553) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304812884109) (lf 8265042170506912530496) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 999920072682881116) (lf 1695823) (lf 1695823)) (node (lf 140753663541424) (lf 1153042459476590672) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10671546515) (lf 131953878761530) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 129751499858028) (lf 1515699) (lf 1515699)) (node (lf 16711868569) (lf 8781641047976964751372) (lf 16711868569) (lf 16711868569)) (lf 70926889492573)) (node (node (lf 103914386186381) (lf 1080956280014962716) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810925) (lf 1153057305031344160) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862863) (lf 6936768489915630878746) (lf 140202833862863) (lf 140202833862863)) (lf 141304224751857)) (node (node (lf 8264866511433774596240) (lf 1080987066475216926) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197728433) (lf 846753704886894604) (lf 141300197728433) (lf 141300197728433)) (node (lf 1621361843396968488) (lf 9445795903220870905888) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3326269))) (node (node (node (lf 112711552966797) (lf 131954280783936) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622121) (lf 1144046259633373248) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150867) (lf 999876089398542348) (lf 14430150867) (lf 14430150867)) (lf 2007157)) (node (node (lf 10268893321) (lf 1135023663994601556) (lf 10268893321) (lf 10268893321)) (node (lf 4362543157) (lf 98415686582284) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 846764694902669326) (lf 1794139) (lf 1794139)) (lf 141304224522429)) (node (node (lf 52229017165851) (lf 1080966175619760156) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472861) (lf 990895284127760444) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313297) (lf 8117450182627737239578) (lf 70925010313297) (lf 70925010313297)) (lf 3252619)) (node (node (lf 11745435815) (lf 8264979109117012951084) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 129751499767822) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958123) (lf 1062946276331094064) (lf 1958123) (lf 1958123)) (lf 3342667))) (node (node (node (lf 96766755176584) (lf 1116978479159509020) (lf 96766755176584) (lf 96766755176584)) (node (lf 132503030833297) (lf 1135039062794535012) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330785989) (lf 720652911562194956) (lf 121510330785989) (lf 121510330785989)) (lf 16443547829)) (node (node (lf 85232590957988797898440714) (lf 1144052853481914492) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 135802302988302) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605909) (lf 103359462211598) (lf 68725718605909) (lf 68725718605909)) (lf 141304358985967)) (node (node (lf 999903581552459926) (lf 8412670146501176623132) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 1062957272185798724) (lf 12953575599) (lf 12953575599)) (node (lf 17248821409) (lf 7231916398394055458848) (lf 17248821409) (lf 17248821409)) (lf 3375385)) (node (node (lf 828759099802173576) (lf 1144046258291195948) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15503908999) (lf 87970057682976) (lf 15503908999) (lf 15503908999)) (node (lf 139104127590605) (lf 990895278289190972) (lf 139104127590605) (lf 139104127590605)) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 128655344124076) (lf 1080973873409228846) (lf 128655344124076) (lf 128655344124076)) (node (lf 126458200178822) (lf 1153009474664923168) (lf 126458200178822) (lf 126458200178822)) (node (lf 9298226494919463764140) (lf 8191345264005464424508) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1812127763) (lf 900806796556959774) (lf 1812127763) (lf 1812127763)) (node (lf 7084346957107568115856) (lf 1144052859924365436) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1810645) (lf 6936768482219049484300) (lf 1810645) (lf 1810645)) (lf 974935)) (node (node (lf 120409073885339) (lf 1080956279746527256) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819341499) (lf 135804450734094) (lf 12819341499) (lf 12819341499)) (node (lf 68725718556701) (lf 1153024867290284046) (lf 68725718556701) (lf 68725718556701)) (lf 140204578824415)) (node (node (lf 35736342749209) (lf 9371909845535072895004) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 1153057307447263300) (lf 17114325179) (lf 17114325179)) (node (lf 128658297356515) (lf 8781442900588476366880) (lf 128658297356515) (lf 128658297356515)) (lf 3162395))) (node (node (node (lf 1237127) (lf 3211631) (lf 1237127) (lf 1237127)) (node (lf 15906349229) (lf 8265006138411358617658) (lf 15906349229) (lf 15906349229)) (node (lf 1794255) (lf 107761266982980) (lf 1794255) (lf 1794255)) (node (lf 9372026984762366017710) (lf 8707854102468317904964) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 98966516727954) (lf 1135001673762045996) (lf 98966516727954) (lf 98966516727954)) (node (lf 12685090997) (lf 107761266884659) (lf 12685090997) (lf 12685090997)) (node (lf 1761431) (lf 8117450174931155845132) (lf 1761431) (lf 1761431)) (lf 17114833147)) (node (node (lf 33537319477261) (lf 9150296715071022415900) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 98417028759584) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 1071986461069115406) (lf 1826911) (lf 1826911)) (lf 70926889590849)) (node (node (lf 123708011454623) (lf 7895981169550786134046) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268019740704) (lf 1071978764487606323) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911015) (lf 1062937480238071840) (lf 16040911015) (lf 16040911015)) (lf 3522869))) (node (node (node (lf 122891) (lf 3539325) (lf 122891) (lf 122891)) (node (lf 11879702695) (lf 9371900858127027437632) (lf 11879702695) (lf 11879702695)) (node (lf 6375989263) (lf 1071978766232567902) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 1153051255569743952) (lf 2056437) (lf 2056437))) (node (node (lf 7895918115861830975622) (lf 1116998270368809024) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 140749501956224) (lf 1564851) (lf 1564851)) (node (lf 16711852185) (lf 8781713105571002810380) (lf 16711852185) (lf 16711852185)) (lf 114852675792889672658419772)) (node (node (lf 14832378013) (lf 8486276978811053899804) (lf 14832378013) (lf 14832378013)) (node (lf 95509714816837451367415836) (lf 135801497845808) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161194654) (lf 8707655920994969059354) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141303956250849)) (node (node (lf 12148121769) (lf 8265042157312772997160) (lf 12148121769) (lf 12148121769)) (node (lf 141300197630113) (lf 1062926487001071628) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449976939) (lf 8707709976285125509168) (lf 7449976939) (lf 7449976939)) (lf 3547567))) (node (node (node (lf 112161730035853) (lf 131951597060120) (lf 112161730035853) (lf 112161730035853)) (node (lf 1369129474381414440) (lf 1117024662405972040) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 981902380739747986) (lf 6936669403027247153164) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389566549)) (node (node (lf 1253513) (lf 131956428898400) (lf 1253513) (lf 1253513)) (node (lf 8120705081) (lf 999897532962947084) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 1062937480237678606) (lf 14832853203) (lf 14832853203)) (lf 9445872513900345131228)) (node (node (lf 105014166282395) (lf 8486367050803601473564) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298010295745849426076) (lf 1112518862949941308) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12987084341976450596896) (lf 990876586591518746) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3178765)) (node (node (lf 1035923583082487942) (lf 9150449846254446313516) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125907840344261) (lf 846761401468289050) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792478765) (lf 8781641067768174051376) (lf 68726792478765) (lf 68726792478765)) (lf 3293521)))) (node (node (node (node (lf 548871) (lf 3440993) (lf 548871) (lf 548871)) (node (lf 33538393350157) (lf 9150422829054728552500) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490495625) (lf 990888684172312624) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538450182222) (lf 8707863105269526151228) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1728659) (lf 131951999713310) (lf 1728659) (lf 1728659)) (node (lf 8855301943827363070096) (lf 76974941724684) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134705007206597) (lf 8191147079233580695564) (lf 134705007206597) (lf 134705007206597)) (lf 2023639)) (node (node (lf 837756402579759250) (lf 1080973871932833816) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845873339) (lf 135805524606990) (lf 16845873339) (lf 16845873339)) (node (lf 12839492372788973043740) (lf 1062957271447273486) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881521099734106302)) (node (node (lf 53330676293661) (lf 9371954881531346681884) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371810785588751483038) (lf 135804584968272) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497681093) (lf 8117414157129253093408) (lf 130307497681093) (lf 130307497681093)) (lf 3178785))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906250925) (lf 9150449853951027707962) (lf 15906250925) (lf 15906250925)) (node (lf 14832738501) (lf 1071964472581406788) (lf 14832738501) (lf 14832738501)) (node (lf 9372022478413690945710) (lf 8781650085962545086532) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 116560313417880) (lf 1008905282241953844) (lf 116560313417880) (lf 116560313417880)) (node (lf 1548469) (lf 12013600848) (lf 1548469) (lf 1548469)) (node (lf 16711868629) (lf 990868890010124300) (lf 16711868629) (lf 16711868629)) (lf 17114816747)) (node (node (lf 10805813403) (lf 6862945485923151052828) (lf 10805813403) (lf 10805813403)) (node (lf 35738221977645) (lf 999897534305124384) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 7231844337501482516506) (lf 69825498701855) (lf 69825498701855)) (lf 141304359002361)) (node (node (lf 123705863938193) (lf 9371720695450234617886) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691323553) (lf 1071986461673111660) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121016393) (lf 8707854082677108604960) (lf 8121016393) (lf 8121016393)) (lf 3522871))) (node (node (node (lf 1206980094170578948) (lf 3539327) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131404458762415) (lf 8486511185782886891584) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 1153052355618406510) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 8781713149551467921500) (lf 2056439) (lf 2056439))) (node (node (lf 153935386189846) (lf 1035937875122503752) (lf 153935386189846) (lf 153935386189846)) (node (lf 1564823) (lf 806229005090111500) (lf 1564823) (lf 1564823)) (node (lf 16711753881) (lf 846761396367736846) (lf 16711753881) (lf 16711753881)) (lf 139105067180253)) (node (node (lf 12684861581) (lf 7379481341585722294300) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187741) (lf 1112519961656279088) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 846761397710192666) (lf 1843297) (lf 1843297)) (lf 9482770506747171700960)) (node (node (lf 12081004712) (lf 1117024660258488360) (lf 12081004712) (lf 12081004712)) (node (lf 9445602264933595480224) (lf 87970057289742) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255299691) (lf 8117450194722365145136) (lf 8255299691) (lf 8255299691)) (lf 3260741))) (node (node (node (lf 9961593105864873598986) (lf 810733704497758236) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751783057) (lf 1080987070233313366) (lf 106114751783057) (lf 106114751783057)) (node (lf 1531274456545771588) (lf 8191048000041778364428) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 16980582645)) (node (node (lf 12416458905) (lf 1135032460087623780) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 1071933684510515212) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 96762392346638) (lf 16846151899) (lf 16846151899)) (lf 9335178535360133824700)) (node (node (lf 122606218076311) (lf 8265042150715703230492) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 107764152664132) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212065) (lf 8191345245313766752282) (lf 123710025212065) (lf 123710025212065)) (lf 3293453)) (node (node (lf 11879653543) (lf 1080973873275011116) (lf 11879653543) (lf 11879653543)) (node (lf 125358017413317) (lf 999883788799164442) (lf 125358017413317) (lf 125358017413317)) (node (lf 13429788191944845590572) (lf 9445732861622180626480) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539285)))) (node (node (node (node (lf 1196166) (lf 3309929) (lf 1196166) (lf 1196166)) (node (lf 1450157) (lf 9150449850652492824628) (lf 1450157) (lf 1450157)) (node (lf 876623) (lf 1153018270757945392) (lf 876623) (lf 876623)) (node (lf 140203907735783) (lf 9445795918614033694780) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537345171) (lf 1008898685172187176) (lf 10537345171) (lf 10537345171)) (node (lf 417827) (lf 98416626565146) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 7231970430594467725324) (lf 1761367) (lf 1761367)) (lf 17249018041)) (node (node (lf 981886983952621714) (lf 9150593950447406153752) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224227824150620029082) (lf 806232304564568090) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218701) (lf 129749620490254) (lf 139103322218701) (lf 139103322218701)) (lf 2105473)) (node (node (lf 10625756967207516225564) (lf 9298185919634883772444) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222010417) (lf 130853897093200) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 9445579730438756728864) (lf 16443613413) (lf 16443613413)) (lf 3457321))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992653) (lf 1144046259230720058) (lf 12684992653) (lf 12684992653)) (node (lf 14832738445) (lf 129751499767888) (lf 14832738445) (lf 14832738445)) (node (lf 141303419347121) (lf 999920069864292432) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893331) (lf 900822189719748666) (lf 10268893331) (lf 10268893331)) (node (lf 466967) (lf 122057804283998) (lf 466967) (lf 466967)) (node (lf 15101255833) (lf 1152998479011381260) (lf 15101255833) (lf 15101255833)) (lf 9372081034554964132026)) (node (node (lf 10537361549) (lf 8264898035527627112476) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311917) (lf 1071944679626792992) (lf 68723839311917) (lf 68723839311917)) (node (lf 105784551419033653416149022) (lf 8707583863400931000346) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358969537)) (node (node (lf 123708011454617) (lf 9150449838557864919070) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171361) (lf 693631317556019212) (lf 106115557171361) (lf 106115557171361)) (node (lf 8120999977) (lf 8781650066171335786528) (lf 8120999977) (lf 8120999977)) (lf 3195197))) (node (node (node (lf 95118293082253) (lf 16107307075) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 9371972915721065496640) (lf 1450033) (lf 1450033)) (node (lf 184724396580942) (lf 882782497342078988) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859795) (lf 9445804952201567518828) (lf 1859795) (lf 1859795))) (node (node (lf 10268893321) (lf 1144024266179592264) (lf 10268893321) (lf 10268893321)) (node (lf 2023575) (lf 846775145632071692) (lf 2023575) (lf 2023575)) (node (lf 1117010369560772760) (lf 1062934181702746126) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224719037)) (node (node (lf 8117414157133615939724) (lf 9150395794262824747036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 103366106153020) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329681) (lf 8781496940485470027802) (lf 70925010329681) (lf 70925010329681)) (lf 9482770504547611443392)) (node (node (lf 125356406571176) (lf 9150395803058917769260) (lf 125356406571176) (lf 125356406571176)) (node (lf 680003) (lf 9127460878) (lf 680003) (lf 680003)) (node (lf 1941739) (lf 9445615768031868780592) (lf 1941739) (lf 1941739)) (lf 3195211))) (node (node (node (lf 97317584773261) (lf 1026906486611935260) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318390276241) (lf 1144046261780856928) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832804051) (lf 6493974566855176880140) (lf 14832804051) (lf 14832804051)) (lf 16980549845)) (node (node (lf 85231410240267290920763402) (lf 139654084034686) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 98417028366350) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 1071953475719790606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023726655)) (node (node (lf 8191210140627843104918) (lf 9150485866255372320796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 1112511166905303108) (lf 8523341871) (lf 8523341871)) (node (lf 17248821469) (lf 8707863086577828479002) (lf 17248821469) (lf 17248821469)) (lf 3260687)) (node (node (lf 11879653513) (lf 9371954890327439704108) (lf 11879653513) (lf 11879653513)) (node (lf 15503909065) (lf 792721504474628128) (lf 15503909065) (lf 15503909065)) (node (lf 139104396091621) (lf 8707746011679214305340) (lf 139104396091621) (lf 139104396091621)) (lf 3539287)))) (node (node (node (node (lf 2617368583) (lf 3260781) (lf 2617368583) (lf 2617368583)) (node (lf 1548461) (lf 1080987067951611956) (lf 1548461) (lf 1548461)) (node (lf 12175328519692063621130) (lf 999902480496836668) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507191861423) (lf 1062957271447371844) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14295670931) (lf 837764098355052588) (lf 14295670931) (lf 14295670931)) (node (lf 1466515) (lf 98418102960176) (lf 1466515) (lf 1466515)) (node (lf 14967038163) (lf 8707709956493916209164) (lf 14967038163) (lf 14967038163)) (lf 8389615675)) (node (node (lf 51129505521691) (lf 7895918118056491204636) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026781) (lf 846775146974248992) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 1071977664975962126) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023808609)) (node (node (lf 88521357631633) (lf 1117024659453181980) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862567457) (lf 1112511168515915868) (lf 70922862567457) (lf 70922862567457)) (node (lf 1892455) (lf 8707745996286051516448) (lf 1892455) (lf 1892455)) (lf 3326257))) (node (node (node (lf 900812294115631238) (lf 3539321) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1433647) (lf 1080973874617188416) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1062970467466182748) (lf 6376005711) (lf 6376005711)) (node (lf 140753663525040) (lf 1062971565098647632) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14429642899) (lf 1135009370343440442) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 135805524836460) (lf 1564857) (lf 1564857)) (node (lf 15101239497) (lf 9445723834631716569100) (lf 15101239497) (lf 15101239497)) (lf 70926889492541)) (node (node (lf 121506572230797) (lf 9150341751067296202780) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810909) (lf 882802288551682096) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862815) (lf 7231916395095520575514) (lf 140202833862815) (lf 140202833862815)) (lf 141304224751809)) (node (node (lf 8265006124671624773784) (lf 1135039058096914462) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197728417) (lf 882782501905924108) (lf 141300197728417) (lf 141300197728417)) (node (lf 1621351947657871400) (lf 7231970450385677025328) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3350935))) (node (node (node (lf 94568470151309) (lf 131954817695755) (lf 94568470151309) (lf 94568470151309)) (node (lf 35737416605737) (lf 9372062987713613070400) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 1062926485121253388) (lf 14698586323) (lf 14698586323)) (lf 8389599349)) (node (node (lf 10805780617) (lf 1008923973939626070) (lf 10805780617) (lf 10805780617)) (node (lf 3825639449) (lf 135799081926668) (lf 3825639449) (lf 3825639449)) (node (lf 6376104027) (lf 882793492458504206) (lf 6376104027) (lf 6376104027)) (lf 139104664527069)) (node (node (lf 18144022421519) (lf 9150422815860589019164) (lf 18144022421519) (lf 18144022421519)) (node (lf 7084401006900703232156) (lf 1112510066856788028) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332555735073) (lf 8191237158922709663770) (lf 53332555735073) (lf 53332555735073)) (lf 3318163)) (node (node (lf 15503532199) (lf 9150422824656682041388) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910847266882) (lf 130851011411982) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925347) (lf 1071953475720052784) (lf 1925347) (lf 1925347)) (lf 3178833))) (node (node (node (lf 96767761850508) (lf 1134992877669023772) (lf 96767761850508) (lf 96767761850508)) (node (lf 106114751733905) (lf 1117024664419237990) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832804051) (lf 8117288045344570212364) (lf 14832804051) (lf 14832804051)) (lf 16443416757)) (node (node (lf 85232590957989897410068490) (lf 7084252369413516525592) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9150449853405299277976) (lf 107764152565774) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718605853) (lf 990895278289027086) (lf 68725718605853) (lf 68725718605853)) (lf 141304358985951)) (node (node (lf 1318945) (lf 9150539909450900865052) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 1112518863486812228) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564941984) (lf 792721500716531744) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408153)) (node (node (lf 12550791341) (lf 9298276000423524368428) (lf 12550791341) (lf 12550791341)) (node (lf 126458200178888) (lf 990879888079290400) (lf 126458200178888) (lf 126458200178888)) (node (lf 9298240007368016167116) (lf 999902477678149692) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3293533))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 15704998060) (lf 1080987067548958766) (lf 15704998060) (lf 15704998060)) (node (lf 1646665) (lf 846773496096194608) (lf 1646665) (lf 1646665)) (node (lf 9298240007367613317292) (lf 8707854098070271393852) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5570256915) (lf 963857191340261406) (lf 5570256915) (lf 5570256915)) (node (lf 8855301943827497320616) (lf 135805658841139) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443416773) (lf 7231916387398939181068) (lf 16443416773) (lf 16443416773)) (lf 2040055)) (node (node (lf 102815008776339) (lf 8264916047727113371672) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559963) (lf 122057803939854) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441861204) (lf 107757508788238) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140204578824383)) (node (node (lf 53328528793625) (lf 8412724189696705167388) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 120958292295760) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 9445525687243228184608) (lf 1876069) (lf 1876069)) (lf 3195163))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 15906218125) (lf 8412580091001303466042) (lf 15906218125) (lf 15906218125)) (node (lf 1925327) (lf 990899679288590404) (lf 1925327) (lf 1925327)) (node (lf 8855513644349823500462) (lf 8781641078763290329156) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116558702772370) (lf 900815592649981998) (lf 116558702772370) (lf 116558702772370)) (node (lf 12685090997) (lf 107764153122884) (lf 12685090997) (lf 12685090997)) (node (lf 14967038103) (lf 8191237151226128269324) (lf 14967038103) (lf 14967038103)) (lf 16980599019)) (node (node (lf 51129505521677) (lf 9297870667660967264284) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064438813) (lf 135800424103968) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034719) (lf 1153051255569743886) (lf 53332690034719) (lf 53332690034719)) (lf 70926889394241)) (node (node (lf 88521223381137) (lf 8264916051025648255006) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691421873) (lf 1153057309192093790) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365720846502) (lf 1071944679627030560) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359031))) (node (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 8265105220901695832128) (lf 12819243183) (lf 12819243183)) (node (lf 7449731087) (lf 1153043559525384286) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 8707863122861712195676) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 1135012668878323776) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 140754065358976) (lf 1466535) (lf 1466535)) (node (lf 16711950537) (lf 9445795892225754628108) (lf 16711950537) (lf 16711950537)) (lf 141304224768237)) (node (node (lf 103914654638221) (lf 1080958479038251036) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714830349899516968988) (lf 1062947930162167856) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161129118) (lf 8781442897289941483546) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141303956250817)) (node (node (lf 15369347241) (lf 1080973873006575656) (lf 15369347241) (lf 15369347241)) (node (lf 7121298999747529801888) (lf 1071933686255829004) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7315742819) (lf 8781496952580097933360) (lf 7315742819) (lf 7315742819)) (lf 3178821))) (node (node (node (lf 9961448981879698046982) (lf 711654512695427100) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751783081) (lf 1135039060915486792) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 7231817308207136849932) (lf 1744981) (lf 1744981)) (lf 8389566517)) (node (node (lf 1515673) (lf 1135030261064368224) (lf 1515673) (lf 1515673)) (node (lf 8120639513) (lf 1112511163147206668) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 1071944679626637326) (lf 16846135515) (lf 16846135515)) (lf 9445872513900345131196)) (node (node (lf 122606352326811) (lf 1080969474154692636) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808193998979228) (lf 1071960072789655603) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12987084341976316379168) (lf 999883785980477466) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3195149)) (node (node (lf 1384489) (lf 9298023798844391161900) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 882790198487318554) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639378441399517284) (lf 9445723854422925869104) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 59927477755949) (lf 9297996781644673400884) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646729) (lf 999895883427070000) (lf 1646729) (lf 1646729)) (node (lf 13503516619794991923246) (lf 8781650081564498575420) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403111059) (lf 1134993977180651550) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 135799082385420) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 8707655913298387664908) (lf 14832804037) (lf 14832804037)) (lf 2039929)) (node (node (lf 981871590655615122) (lf 1080981568514342936) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001394393243) (lf 130853897093134) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441811996) (lf 1071964470836232206) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881521099733975230)) (node (node (lf 53330676293657) (lf 8486529180390187106332) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 129754385449040) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 8191201133424225517600) (lf 15906676963) (lf 15906676963)) (lf 3211553))) (node (node (node (lf 92919001325703) (lf 3391859) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915728511117) (lf 9298023806540972556346) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480325) (lf 1153029265874223172) (lf 15906480325) (lf 15906480325)) (node (lf 141303419363565) (lf 9445732872617296904260) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080579607) (lf 131953476108340) (lf 2080579607) (lf 2080579607)) (node (lf 16443220149) (lf 16577003600) (lf 16443220149) (lf 16443220149)) (node (lf 14430150809) (lf 999876089399083020) (lf 14430150809) (lf 14430150809)) (lf 17114816731)) (node (node (lf 88521223397517) (lf 7379454319987958022172) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221977629) (lf 1112511164489383968) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364451359) (lf 720660608143589402) (lf 69825364451359) (lf 69825364451359)) (lf 141304359002337)) (node (node (lf 123708011454621) (lf 7084360459103108497438) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744817) (lf 1153052355081388083) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121016361) (lf 8781641058972081029152) (lf 8121016361) (lf 8121016361)) (lf 3359035))) (node (node (node (lf 1206988890263601156) (lf 3309953) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16040452263) (lf 1080987068756918336) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076936) (lf 720652908340822028) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023651) (lf 9445795936206219739228) (lf 2023651) (lf 2023651))) (node (node (lf 1261038684137005078) (lf 131954818285640) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 2023615) (lf 806232303625043980) (lf 2023615) (lf 2023615)) (node (lf 1117015867253227720) (lf 882790193923571726) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139105067180221)) (node (node (lf 14832345229) (lf 7084360458003596869660) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472891) (lf 1153019922709741616) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051153) (lf 8117414153830718210074) (lf 53332690051153) (lf 53332690051153)) (lf 9482770506747171700928)) (node (node (lf 15302230184) (lf 6862999537914772619308) (lf 15302230184) (lf 15302230184)) (node (lf 9445602264933327044768) (lf 96766150443022) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040960235) (lf 8191237171017337569328) (lf 16040960235) (lf 16040960235)) (lf 3293509))) (node (node (node (lf 81605370723245044522893318) (lf 837755302262030364) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 132504104607919) (lf 1080989269927690336) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531287651155091538) (lf 8707556834106585333772) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16712114405)) (node (node (lf 12416393353) (lf 131956831551590) (lf 12416393353) (lf 12416393353)) (node (lf 16711622837) (lf 1112519959240359948) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 990888681219162126) (lf 14967070875) (lf 14967070875)) (lf 9445872510601273245884)) (node (node (lf 122608365592731) (lf 8412616103305648078876) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592287) (lf 135802840023108) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 8707854079378573721626) (lf 17248821471) (lf 17248821471)) (lf 3326221)) (node (node (lf 11342766217) (lf 8265105209906579554348) (lf 11342766217) (lf 11342766217)) (node (lf 125358554284229) (lf 1062934183582466074) (lf 125358554284229) (lf 125358554284229)) (node (lf 1639378441399468076) (lf 882808886426894396) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3359063)))) (node (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 12685025453) (lf 9298023803242437673012) (lf 12685025453) (lf 12685025453)) (node (lf 647179) (lf 882808890184990780) (lf 647179) (lf 647179)) (node (lf 132507192058063) (lf 9445804925813288452156) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147957907) (lf 131952670801960) (lf 12147957907) (lf 12147957907)) (node (lf 417811) (lf 135800021909530) (lf 417811) (lf 417811)) (node (lf 12618104422856248672278) (lf 846753701128798220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153058410315284664)) (node (node (lf 1286173) (lf 1135039057694261272) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1112477079225761818) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 130849266335758) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841401)) (node (node (lf 10625756967207516225560) (lf 1080990364875931676) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222010401) (lf 135805658841168) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906676933) (lf 882793493264105504) (lf 15906676933) (lf 15906676933)) (lf 3178801))) (node (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349229) (lf 7822320312737077985344) (lf 15906349229) (lf 15906349229)) (node (lf 15906480269) (lf 130851011412048) (lf 15906480269) (lf 15906480269)) (node (lf 140753663541484) (lf 1062970465587003472) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10671562903) (lf 1008908580776837178) (lf 10671562903) (lf 10671562903)) (node (lf 516119) (lf 129751499767859) (lf 516119) (lf 516119)) (node (lf 16711868617) (lf 8191345237617185357836) (lf 16711868617) (lf 16711868617)) (lf 2072701)) (node (node (lf 12684861595) (lf 8412471988117571960860) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311901) (lf 1112519960582537248) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664121374) (lf 8781370839695903424538) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358904033)) (node (node (lf 123708011454609) (lf 9371810767442782191646) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197728441) (lf 720652915320291340) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778593321) (lf 9445732852826087604256) (lf 6778593321) (lf 6778593321)) (lf 3277117))) (node (node (node (lf 112710479126669) (lf 131951999082526) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189365801) (lf 1117024661869101120) (lf 26941189365801) (lf 26941189365801)) (node (lf 184724396580936) (lf 76971182768140) (lf 184724396580936) (lf 184724396580936)) (lf 1859763)) (node (node (lf 1253527) (lf 1008922874427998292) (lf 1253527) (lf 1253527)) (node (lf 9076653869361316282518) (lf 1112492471449255948) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253129368) (lf 1071941381091704846) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224653533)) (node (node (lf 1302559) (lf 7379535384781250838556) (lf 1302559) (lf 1302559)) (node (lf 106115557138589) (lf 103362079621180) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332689952801) (lf 9445579727140221845530) (lf 53332689952801) (lf 53332689952801)) (lf 9482761497348356702400)) (node (node (lf 3154452519) (lf 9297969755648862617644) (lf 3154452519) (lf 3154452519)) (node (lf 811075) (lf 120955406614542) (lf 811075) (lf 811075)) (node (lf 16040943843) (lf 990888681219424304) (lf 16040943843) (lf 16040943843)) (lf 3260747))) (node (node (node (lf 97317584773257) (lf 1035913685866692636) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751766673) (lf 1080990369707769956) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916741) (lf 6936696424625011425292) (lf 14295916741) (lf 14295916741)) (lf 16980549813)) (node (node (lf 85232590831888008332066826) (lf 1135043455203901560) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416524441) (lf 135800423710734) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 1153018270220419086) (lf 1810525) (lf 1810525)) (lf 115457138711704186634747966)) (node (node (lf 999903581619609754) (lf 9298059818845317169180) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8523341855) (lf 1062957271447273523) (lf 8523341855) (lf 8523341855)) (node (lf 15101304993) (lf 8781650062872800903194) (lf 15101304993) (lf 15101304993)) (lf 3293455)) (node (node (lf 12416524425) (lf 1080989266438029356) (lf 12416524425) (lf 12416524425)) (node (lf 14430052487) (lf 846764700003172384) (lf 14430052487) (lf 14430052487)) (node (lf 132507057823949) (lf 8781532987974186729532) (lf 132507057823949) (lf 132507057823949)) (lf 3178845)))) (node (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 1417357) (lf 1080989266974900276) (lf 1417357) (lf 1417357)) (node (lf 1695949) (lf 1062952875280138300) (lf 1695949) (lf 1695949)) (node (lf 140203773485287) (lf 1071964470836330564) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12147990681) (lf 864785696119324716) (lf 12147990681) (lf 12147990681)) (node (lf 1482805) (lf 135801498304560) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 8781496932788888633356) (lf 1761491) (lf 1761491)) (lf 8523833435)) (node (node (lf 33537051025421) (lf 8264852999531353325596) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 1112492472791433248) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811278492) (lf 1062971565098647566) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023808577)) (node (node (lf 106113677910169) (lf 1135039057962696732) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862469153) (lf 1071977664975962163) (lf 70922862469153) (lf 70922862469153)) (node (lf 13208400242012121219110) (lf 8781532972581023940640) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375413))) (node (node (node (lf 900812294652502150) (lf 3187075) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941189316623) (lf 9298059838636526469184) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747535) (lf 1071977666720940124) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 1071978764487606352) (lf 958547) (lf 958547))) (node (node (lf 10671546503) (lf 900825488254632000) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 130851011412019) (lf 1515687) (lf 1515687)) (node (lf 15101239449) (lf 8707863078881247084556) (lf 15101239449) (lf 15101239449)) (lf 70926889361469)) (node (node (lf 121508719730843) (lf 9297915703657241051164) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 882802291974373424) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579551) (lf 792718202181648410) (lf 140202699579551) (lf 140202699579551)) (lf 141304224686305)) (node (node (lf 8265006124671624773776) (lf 1144046257351671838) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288670369) (lf 76974941405196) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843396739112) (lf 846773492338098224) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3375425))) (node (node (node (lf 112160656195725) (lf 131954817695811) (lf 112160656195725) (lf 112160656195725)) (node (lf 1369121227842879528) (lf 1080987069293789256) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14295916691) (lf 1071933684510212108) (lf 14295916691) (lf 14295916691)) (lf 8121131109)) (node (node (lf 12416458905) (lf 131955757809750) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 990890333708189708) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 87966299193358) (lf 6241869851) (lf 6241869851)) (lf 139104664527037)) (node (node (lf 52229017165839) (lf 7379562406379015110684) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697964) (lf 999902483382517820) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010313249) (lf 8707745992987516633114) (lf 70925010313249) (lf 70925010313249)) (lf 3514795)) (node (node (lf 11745419399) (lf 9297996777246626889772) (lf 11745419399) (lf 11745419399)) (node (lf 11953868501719538221060) (lf 140746616209422) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056427) (lf 1153018270220681264) (lf 2056427) (lf 2056427)) (lf 3211601))) (node (node (node (lf 96767761850504) (lf 774706006990356510) (lf 96767761850504) (lf 96767761850504)) (node (lf 132504104607913) (lf 1135039062928752742) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916741) (lf 8191075021639542636556) (lf 14295916741) (lf 14295916741)) (lf 991351)) (node (node (lf 102815008792731) (lf 8264843990133075312664) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 12013142030) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 999902477677985806) (lf 68725987057749) (lf 68725987057749)) (lf 141304358887647)) (node (node (lf 18144022470681) (lf 8265105201110486532124) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 1071964470836232243) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 8117360113933724549152) (lf 15504023779) (lf 15504023779)) (lf 3424537)) (node (node (lf 15772115117) (lf 9372062976718496792620) (lf 15772115117) (lf 15772115117)) (node (lf 117661570236550) (lf 999887087334047776) (lf 117661570236550) (lf 117661570236550)) (node (lf 9298240007368016167084) (lf 1062952873400860732) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p33861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x176c7904fcb88263f26361850a9f8f0f1c17482f301493f1627286589f871e340ca4f7982aa21aa7accf79024a3d627bccc7b023e34ba3d6c2b90f8a1eb275fc7531ef21d523c3c8410f0d353e6a78123025234ba6a7cda10236359263bc5dd04111fe675f87f898cb353c63b8c65023a32626a7cfc30232049c6a74fc39b1a0484695476790821d9a72ecdf10d7637e23fdc29b1cb91f363fd88270f993f067e08cb7024631b27e0c11f025635b2357c6af0e1d3efe3d386289cf739ec1304fb786fa3edc0bc431585360e0c18a4fbd9f7a049408d812918d53ef67de812b024631827decc7d023e34c27a8c41508261b0c7a84fbb8abe142a7dcc29b06293ede16083c69f6b0e641304fb38bbe196279ec1211e7a35327d8c2ff0bb63ea27d7c23d1e7d3eb610f8e849f5708f47ba4fa9843e081a409c83910253e9e2ed82048f3b1ef43ce41bf837e06ec17983c89f4b0aa40e64fa382663d0a22dc45b0cb13d4e2b48f529ea33d442f54fa180aa22327cfc135011602aa7acc11b18d1206640c88411eb13e7624783f09f37005c2c4875a9f3314247cbcf570fbd3e5640c88410fbd3da63a98f690c5111ee216847a9dcb39e42c48ee488f71464246847b1f151fce41c87f29f271774215481f8bbe177432c4417882e01443b68807103e105473c4f91886a3e3e0a78f5c9def138c77b4f8d8fce1e4e3de87929f1710ac2ecc5d90bae19627c4c39903291fa600b87e9009d3e1e07081ba9f0b12b43a84f83890a14623f4c76d100e207c73c477d8efa1fa27c0c1450a353a4e21a8e929eff13bc08846d58ae61b527bec7090a8d3dee32386510dd93de633686ec9d3710b474d4f7789c63d3a7bac5db1ee7087c10147b590821ed27b8c2f3078d3dbe2a8850a9edb0bc41e44f6b855202a27b4c23d1ecf0e3c1304f65853e3d2a7b1c4ef02293d8610f82008f6f209c3db476f8f7a1dba7afc1171ebb087c0324f5b890a02b23c8c8270f213d663cc82609eaf21043fc4f558bb618a27a9c4850a353d4640e8e750a153d3e2ed842a9e9b0b5c1548f4b843e07327a4c4e30dfe15ac2a34f478bb6080a373c6750dcd3d16094850a9e87022c3774f4185fe3cfe2ed82089e7b022c277810e9e771e6c3f24f398d1a1a242a54f378842107c79ac68d0d121502799c41f081e2052798c0ef03ee00fa797c14b03853cb604684649e570c2c0884789904e1e22794c4a10a811b5637f85468d971b2c36a86589e4f008c20684009e4b1a5426b4f23843a073a790c24904053c7e786804e9e3b12240534f1b8b0e119c1f74f138d863c4a78cc0e109123c5e04580a69e2b03842448143014d3c4e109812b0bd6397c0284f119dfe1ff2787c3b107860b5a786ce5f0bd53c2e14e80149e1309443144f078eae186c3a8479b900e1e6a782c43d0882342a76fc0171dbd3c0e21b80649dc710b47714e73886639ca780c55d08ad3bfe403881e8a9310c403245458a9210942a247a78d120e143d3470f8d121c3a77ec41107dd3bee17c81fa9df303840e14ef78ada147a3edc7db08393bd63e487de9de7005c02784511de31dbc3de87e69ddf210440c473986fe1ce41e7430385260c0a424c2c1057a05c2423c849108d1a5e34382f90d2d3bb6270816101ed3bae16683ce9dd306ac1e64ee79dba013a3e4c8410f913b9641983e09dc712041f54ee18f0a1d9276fc04d07be3b763b787bd0fa13b6e400883f0fb93b66072803a8f5f21243d74ed7850201f276ac12117c13b4e07080a69da302cc22c84989d9f1a1c34b4eb38d0e3aca766c4a10a853b2e07581bc9d9311d432c4ec78d0e0be475947a58712189a3b0c7610f490a8614882a090871a24352870a905b210c3f4475f8ebe03323cac82d0f291f063e08837907220da762c6730dd120ee067875f8ebe20ea761c38b02e105de24280aa82e705cc16681769d831d9c75fc8410f1d3af633b86a50dd11f0e3b087c29d7715fc2cd4eb98efe033a75bc6870ce20bbc34b477d90861df275ac7ef0ef51e863be88430f411e9e358870e8ec71d8c3d382b89ccb0ae4732877a8eff1dfc41c87c09d6719b434b4eb18ca60b5a757c6a50cb13ab634483890e1e1c44329824b05ad1e06075803e8ebf1d7c3c04eab85361a2435886589d53039401f4ea78d3a0c0614983008fdf21243f74ea58d4a1c32751c5d504053a862bb80e1028a070a377c4e9021d1bae37786450dd53a7e33a86ec87a30ae473287be879b0f4415e83cc9d3b295c540871b15053a6e0a28e99891e146a74bc1671d2b022c0874e938292017a748c6790b353a3e17b81fa87830f041d782d6902b12841ff475d8eba2052746c239086e0182419c81b0f9720cc3e54e8b85e207ec744c2cb0791126e342849a9d0f10d40a7805e9d0b10c40304e8384560182740c1e10afe169a73fc04f1cfb097c73dc76710821e623adc04f0ed21d6c3e583e09cf316242f44e778ed639d641387fa9ce717542154e71844e1802737c0dd014939b62758658860f0c1c0b2810c9cd70acc3744e69848601aa733c4ef0855013e021804e80d70114035482f892e19043f88843105d399642487a69cc71d943b8c83f0ee1036606c82d68f0b20fc3c24e618f0e21043b94e5f903e201c3b641dd8d16077416b4e5d870a1ac418a4e5b88620fb272cca7d0b56273272bc1dd0b4d) (ReplayFast.packedGroup 6 0xe8c6df82110ed639d43b68eff03f237ec043854d03e2198e2f583d18832142a0f8c0871bfe07e47f18dfa810f0e8c6df8dff04221dac73a876d1dfe07e46fd80870bd610640f8850c848304b478b41f19bfe1db477f83a31b7e08442f784670b0e306477e8f7c810f0e8c6df8dff04221d943c287710eda1d743cd876f03b207e46fd817d16aa2d4c5ab8b590d6e1aec35c86c11c060f440f8823d047e09042ed8f3f0cc6171c2f18087025a022c1888857983203740de83c303d33f6c00a408785fe2d4c5ab8d4d0ff603ec07c8087010a058432087ad1bfa112436a862d09da16747dc837903d21d443e1c68f0b75198e0fc8dfb0092010c5a98b570fb63a6c6a6812d0116214441f807a87af16442cc865887ab13bc36a43d180da01ac12f8261003a006c1b782e107a20e821d1c1d903f237ec6ff804310560e8c2e1824920150e8e12a876d1dfe1dbc0be8b5316ae17a42f586630d761ae470183c50c6607c43ed83d707aa215c42d864106de1f0c1d141f189b6137436a8dfc83b307e46fd8dff008638042e28ed102ae07640f88dbf0422090c027805100da001c3b990039dde1f4c27e85ea83e307c40908d4d02ca058c045811716aa2d648014eed804e00520f8c5c5008630640f888171dda17a480cc587202f07d47fe41f182ae3fcc0f88d4c83b3055c2e2804316a62d5c3b281d91b7e30640f88d4d02423fca0f8c07716aa2d640b3816502c637f40f884dd0f520f4c6f790118046103401e4ff38f0a137c80880f69ddb01dc2e28b5516b2082c0fa81cf0b0e179c35d8e03078a3f8477682849da337fc70085c503f237ec0218b5316ae3fcc6df82110486076402780510002001c08b806b1e7a1dcc6fe84dd0fa5076612182110b8a1db43b28ed11dfe1e6c41487710bd6097c13086110c1e01ac03686bb0d7207641b782e10df2006c80ac7591095404e1fc8014a023003c3d44ff9804600e27f1c6bb0af6380a7f0c0231fdd3e6e2ce86f10c193a6e3c284df0f520f5c00783d501f619043d9830090630eb47f041f999f620c40fc8415028a37fc2228dfd0ada138c74d8def002e013c3b68eff0bd61adc77b842d1f353bb605b80e9070e091416b482b84163c8206fc0d301be0b5a23dc44b07fd07e667d8831028a2d545ac882b03f2013c60c80171bde0374247842d091a02b405383f1002607242c880391f8a068c74d41f99056055c7fc88311bfe1db43b28eff0ee21e14034806d001608f41218c191c023cfc7768d4d08f607e47f14eed9dda3cfa23dc2ff0896055c5aa8b591a9a0c5407e86b30d56106423d8f9b8bd23df62c48dee905715dc4188b5516b220ac3b98767009e005c6f78edf891e10b474d8ecd891a0fc427284e70b221962415cdff10623fe44158dfd1f36380476684e91a9a0584034806d000208f402787651e7e1e140fc4ecd90623df460c88311ff205143b6879b1d9a1d943c28dff10623fe44158dfd1f3638040a2823d1e7e3b7c0fcc2ff03f21384034800b01f93e6e02185c504863b440278001000e005c0358def0ee63a6c26d87d29efb013c00b8e9b1bdd3b36130838f1d9520ae2b684e31bfe20c47fc882b1c021134766482b89c615b412184490a8e1bc4308882510561d9c3bc8f49809e3cce000806a9ddb041c41f4edf9e863532768c7650ee21db441480430b8a090c308806b00da14bc00687a8909f05844008841801601a2308c5c5048618420fcc15701e205843fd8dfd0ada138c226854683e307c40fc82d69073112441c483f8046005241cc4e31d9920c66ff82111ff1208e0218ede8eb7005c3ad481587a63e6a36ac44d0da9203e2268f7c900f1a147684801808e3bb2348c4491029167e341859e87bf0f4c1ef43e387a60f8a1eec3d307b90f861e983e0892f1a1424b467f8cfe1a4224cc68509311be634086f88def1a0437b40fd808e03f207ac04701e903ee02380fa81f3011c07c40f7808e03da036c04500d90a8e14882a280cf0114033406f808a01ba034c04500d10136021804c80a3010c02840538086014a3e2c0231e651ef62268f488f671f143d947838f8a1e0a3acc8390eb11eee3de87ba8f171ef43c547798f7a1de23e9c8410fa51fae40787ea8fb3201c42747b9900e1ee23d4c83f0f51004641f80108faf20fc41147d5907e2002320c8310c8110763eb841c8fa71f5420e47ab8fb210723d4c7d308390ae63d582b88eb31ea415c40118eb20042752c6891d493a063458e808e171a2438547138d121c4a386c6890e191c4634487109caf1a2c72b45a78d16169a807c2211d45209e233851a900b209c402500d8b4a0792805c2150405402601180dd200f103c01d500581161bbc0b2816320070054013900185ae037c7ffc2a901493ff610a81ce891b10b42468ffb8b320fc274cc5771d313fe67f98dbe9fef112c2154fc589ce3f127fac40b1dc53fce60c8ff180ee008c06e8fef83ea00e274cc42d1d313fb62248ecc9fd7107c212851a9053201c4144f9d885a3e727f4c6f30c213f9e21684811fcb10441f54fe38ada37f27eac0dd1fa93f861df8fda9fbf1aac1034fdb803e3f6a7eec1f5039d3f4e03b8fd29d2701c47494fdb80420b5a7eacfd5014d3f6603a8e929faf161c2f74fd5802600e2419c8330bd13f4e0758fd183ea01027e7c1330ddd3f3611e82029e43)) (q (ReplayFast.packedGroup 6 0x14dc0368193032a142400e801b06ea0b8c22c87ad0fea1262868c47f07ad433e26f81590f6603da866c5d91ccd42fe7ed803ea12f119c411507b81ce035c16b4e01805a42fc2198e01022e325c6c581191a9a13a404586ef02260e0c242851b0ad205e406b80a69c03325c8668def217e425c00b802d1b1601343b287850ee210cc83d801900161a446fe844502be20040368d4d047a13a483e8e01048641c46df50cda12e3b8a863d0bd032643063c88774a17f325c60c802d1b16431c64b90971bfe42fc86080190d2237f40058017009a1d943c288011a9a1da43e58c190b120f8c23380e5219704e478b50c9807600fc0fa807ca18f045c08c90bb1a99431606a82d6a183005c0168d8b16aa2d648608485009a045c08c8d4d09d2022c74a81130156029c00a83830552035c861c02705ad43060168d8b0eca1dc485e8dfd0d22008c60c50bd888a42f285fd0971dc637ba85ec15f00d142ee04590b9890a42de07280a6a16b127423250b380d2398c026449188661b742488520a163173c733507fa08201b283dc43320fe41ea857c019002942b6203840b1bde42ae00b85891dbb3b7402650a98bb6399a853c203040e428e0ed87898702094a0ecc5510a0d00b6016878903b210dc8518064a14b01c402f50a3805a089c0ec50a1886e089c032509f889611247008dfd20d7090c7e841d9983203ac0ec4e7f848a080a0eccc9719f607646f78017212e306401690411cfe37ec01180871a9a048402687650ee23f443488dfc9fa311140b0806c9cff325c7e881d91bde425c60c802d2082008c01f81e703ee36fc00b8789005a2d545ac85771d92427c2418475212a39fc219820b20d6112c844509f8866148c26c86d71d653f4684b8c1900ee3f4284ec0a50cfa029a84dc5790a3d4266045883ea12f103c60c4edd9dba0f8284ac5d32127174432c508988664222848c76f0fb5423e7e286590ba610aa846c5b31279422e217842aa113180430286d70c75421e24f8464a10b13cc1898112a107086c300505b885e416a840c4c5038541fe27184e91bfa3534833c44520cd3cb624f8f2ca0f741ec700907d8b9e3fda83dc44720f3410403550778442073a83ac4e709d23ee2839c23d20e3175410d820281db03b40e14ec9886616542c78ec887cf10bc2c6859307ce3f1429085f3085541be820825ea0db13c432c506b841618142888e72a0d31b747e2842a9d933f1428f851b0d9a3b227fcc5cf045a3fe2833c16100d1419621785972095418e2cb8f9c8f1300b460c878920b310dc038822700c140de1f683eb20b210aa3c4cc190f12045c0168c9703b237bc00b80530eca1e142ea81170442403c41f82070106040c17f83811a9a3ee407d86b309c2137c6fe90371bf541863b38052a0bf20046a6505d8dae17f282dc59707d94166276858d2091415e03a82331d0941562cb83f0a0a70e143588712a0a315fc2d3504f883e109c300504d840608f412f504b89120fc27fcc6310c011e260a08ff8883b1e2420e4ff99ff233ea824c477090e19627fccc9703b237bc7fc802d0b9e005c1058117183201343b28785040e0bfc41f81450106040c6fd8d4d09be03ea7fccc9703b23fe2823c4dd0a11036607480d8894f129c06250458ede0132821c4a501893fe670084471bde005c1058117005a3fe40d3804d0eca1da42ea900f0ee21f2c11e8207183201ac1c080770032094c0ed81cf007e161c20383e09ff3082c01685d5201e081c60c83811ff207d40f782529ff3073404f8ff883b300b4217859703b1410611e900ea07f0e047dc503d820a081a81dc42f207312247f25037889239ca81ac40d004600ea819c6ff0a810c563598314a0630b5c817c0bb017f02fc00a502d8ee201a23d9c7890eea01a2016c02d192e087c3d9802d192e01740388c18a0571aec2f75029802600ea813c2191e41399e2268e66a04b101c811c48907d5408635d85eaa03f12841fe501d8292406e21a8f5c9fc703ac0204f7d80ea215a79ecfdb00713b4e10f805c9da3086402e4e9b8862017a42bc2191d0921360a0805c8f6700b40a08c96882f048402843d580ee0f140dc41f9878a01dc0e041bf825a3a52016c02d19f5019e26e87da805b07e46fd8dff005a104c22384451c0237f40df83d502ae059c6a6812100a21d943b8878501f203dc17f800b1f5e019a1eac4471c0211146fe81bf07aa014408b8f3c87ab10542238e01088a37f40df876d1dfe17ac2f486bb0b0e380c36a83d50842353409084171bde07661f6840d183100b60fc8dfb1bfe2d545ac81d9037e00b43d98c1900a2045c0908d4d02ca058c0459001004200523d9c15703f237ec3b287710f0a01b4034823d00323cfc17f80871a9a04841d1c4df01f1021e0458014805b37fc0ec81bf03f237ec5aa8b59010e306406e804f00a2005c08b81211bde35340458e95021a029c05284210d6613c424982a90cb2164400a83ed1fb600b41bc81b883e31ecc42641bf842220ac6df408783f237ec3b58e750746021c08b81211e7a35346fe808b09ba043418881f1037e153428386c188ce3b4a0dfc04916aa2d6442b84dd1c0606fc2a8807b0a0e037423380a683e337fc0fc8dfb0d76380c2bd81f08d7316842c241f183f237ec6ff86bb1c06021c08b81211a9a022c086831116aa2d6442b40879bfe) (ReplayFast.packedGroup 6 0x1e143b88445109d47463b387df08a5473e2c4840907c14736317914c8a23051428850619fa21cc43b9800520c1472e346868709a53b7600b8edca3931a2c344862ca38b0e1c1c18f3e8907120c7e2451189c613a428884850a3a1b6c18a91c5238f40bc0bd480b908e202a8e2c3871e7d470e220806ca383342c8dfc44108a546be77a8452818746bc06148458ec221128dec5af132d46ee2078400a3731a2c3448622a36f047c02851b5811202923adc3d30eb5144628891b3890a1472398cfd11cc22002288c1bd08521094288873d0e621d0431191ad09a546c605680a705323f0a8d7d1af139a16dc53c51af8b7216cc4e440c3938e29842da8a64817b030c05e8014a35b0fd426c51ab8b8a10fc3d4502da05a1d928d4c4570bd2101c2c383eea34f08442f551a582ae150a8d1c84101ed4686038803aa33f39dc284519d884246662b79198a337137421e87d2a33312848194523895a0ffa28ec51d0842148a8cbc119042201428cac12703261e3c3c6917d8ece1dc48be804ca327005c8945191807600f40ed90d6a31f1bcc29b4f0d9e1a014a8c6c5d5040d1f363e6850ca31715ec1de81c2a313142c3c587fea30f10dc02f51859de211528c1c2a7014946063b6877722ff013c8bec00100d145ee21191798616081a8bbcef507bd45d60909173802e01328b8c01309d204f4215811303fe01928b7c08b22db0c2c08950f3886e43ca8b5c40f007e12ec1ff46079d6e07322ffc5ff0846181a8b4c619102307842d34565819e15943c188108d531a9c354842aa2cf17dc1f2859aa2cb0dd437b5163885a10aa8b0c4350292146a8afc5db201545761bc8fb8a2b71a6c37b515986620a828abc02307fe12d401d51558d563ee41c0900e87430dbc1d05153815e032a8a8c43d089e3b6c29947c18e4a0b9433f87c10741453e2208453224201aa8a6c5cf0c051c3e352870e9edf13747b7514b89c611342155149800201328a3c0e11e2d451621f8452a287153c2275141842a10a427484e70406081c1238fb8a27f049c889911a8e270e2c389513d8ab6113a88bc575222d44ee2e186b70c0513e627c85e6a2731ea440b85eaa1eb43d474a51378852180289ac13309d2146a899c4290a3515ae2b59032a263053c032512f88ea120c84a512d89de44ae09a8e94a253049c0265033889a40ca74bc12d1d2d424e30386010d4e424a893c3c50385449677f85e8a24740b43ee51218ef21f9a88fc7a90fb944760ac8068a237157422851198dfe151288bc6d70a31445622991139de20132888ceff0fca114a72fce5f009d443e778804e9dcb137c3e94dfb84be01b46c5c7710f2d3536222815f00d930661e98ee48f5b004c01f46a389de05e202dc431207100b63d68c1900b6045c0168d8b1eba087c7698423086a080c1038dfb070204746a6808b002a00a4351510d80e63b42874c1cb0159417e3e483dea04b173c3144fc381120b5a6fec0e7014d36fe218902499f71adc3024b598d563ee25aac1f700711f1600a809903a502fe27690e8810b13b4275858c80b71eb40168d8b19f6021421a8dfb183202fc3b987871eae016c3e28dfd1c02119c07280a70106022c82f46a396aa2d6405282a903d1016e05f87730f0e33ec35187ad010a10d46fd813500b6353426f80f905fe108c10340bf8f5a0214210802d1b7e353409a808b1d2a044c1c187c5017e05e26dfcc1919f61a8c3d68085086a37ec0168d8b01e2443c3e28dfd02e6154c85e8fd1221a002c0398059100236fc48d878504b23f0a887ccfb0f5a021460c80570f8a44360168d8b1bfa43ae85e8019213f039480347c5810a1f1460c4f8f894a0ffa6f7c07f1da51a8e0168d8b02b235343d68135005a362c0ab815f1d2a13bc6fe408598321eb467d90e51bde02146a6836b826a3d72042c3d3008a00b46c58159220637f422284e11f1e37ec2a9909f0ee61dd43c387d30f22200407c8193032a0214351836b05c603343bd87af0601427e0168d8b02b2440c6fe8f8f1bf6154c2708445217a00640058c970f0e200c20790eb0a6a36fc24a909f07fd3e3e7c787aca2173adc2694f5389c6053c7a9510983961522871c13521c5439624490e4a20f14d424a83fe9f17112c7c55105848601b2881c023081e1a42734c4471cd1440621a813d00bd43fe3e68e00a1fb175c2b490f6a1f7160c20250f98942169c20250f78a3e146c33a86a70cb11ac627184a10ad2101430f8540870b1ac41c2870ca1eb0e0c08950f380e643c61198060a1d71eb403990eb00c143be2ef90488b27169c1fe458d8b1a164c32c50ed9c0242f43bc87fea1d708643d650e98bbe10aa873c8290eed439620583eaa1c710c4870c21900c93a0e0398e82a1bf15a428c50dd8866180286dc08b027242e286cc5c50bd1435e07790c4a1ab18d430150d389c639ca856c4430f51411e23e90949ed70fbc01f81c9015938062a990469bff04e404581128f5b1eb467d4c9782b6138407b4b5781ce3daa5a9c4a505ad20b621084f309e21fc61eb83f0892f116424b846f105a1fc23d6cc971bfe30643d68017207637ba3d6cc971c0237ec0168d8b024e01343b58e750f221d943ea877118322d4c5ab840f0f5937fe64b802d1b1638046fd81271bfe42b460c80230feb039486447ad80461a446fe844502be154c26e90bd0a6a))) (q (q (ReplayFast.packedGroup 6 0xf217dc2fb1d65292e0118400949320243bc8068948f07d46154a4592d20c2c0458429022529062ab8a39a20638aa51bc4df02b203e251ac2431cfa0142518c3b91e5d28b60a3822f00b928ae00580f69453023c0b1810e944f088c512c14700b9288e0948f8894330ab40e64a15843a080a508c143077a0d9a506c1ef0399282e09080f693bb39dc02849db83ea01dc14649d9846e17548bc49d58b2a163c32c49d3846e18141a981d4938716743788612936f153c4dac43d08a926be21f843d1c5925e6210913692db1b0c2e28f0c92d710fc22a4969861608124b3c221040d212e42586f892cb10248d791ce92c710dc11d806292ab0e64132495389be047407b495188623f924a7c1290aa613747e44915802e0f7a488c4dd0faa1dc42a990bd02be006488345f1886610a42f8852092131adc2f349078422013a413c117104d240e09387eb8a1641143ff47a388161a4231fcee1009911ce36c85fe88db467c02842b58866445a068c4730c7e11b2065c2dd0195032606882b501911d868e281788cb70094861449788620faa237c2d103f50fa642787648647138c224854084eb09f47b64197823e213a079c0f3028a19dc33a80e1015903ce8f886dd01e6065c13a814f1902158424b42df81ca136213ac04924020fa433b86750ce619b426c804903a6074413a80350101065e079811723e219dc36e86730dc2065c7ce814f1bea32748b9876d0f36074c0e8820b03ce09d46e28a3704c9065e33686e10da619cc33a86dd0cee47c41f480f3032e196c27b82df06461d841e68a1314a2290c52582dd0546196c3d187eb08e611bc1ed8a470b5228ec1fa8a4c8ec319b437086730dba19dc8f883e90da60c8c3b091f504ea294452585b513851d86339867703a50c8e3b081d304ea074216fc911122a242416f890b0ec20cb4489827b120d0b7e774827d0b6a240a0cbc139029e0c8c16f80c7032e045c4a7839d1b6634d4640917312a21d924a7c117129e45cc3b2876b0f2206646d98d3512a3213c672494f822e320465f8c6f03321e344278c5c86473e740e8803118550b7e0638197022e0c8c16f81990f1e1e443b387e322e6125c22b8407029e2f1428ac0230d21125e0a78cb085bf045c16f4323822e0e7416fc14f190245cc3b387df1b4a33942208454832f045c6c88f9d029e04e46fa8c9d1aa645cc3b587910326056468040f387d247c433b86dd0cea19cc36986e109ee02b406392030a36138c2748f9d142203cc6c88e0d1aa615640ad82df0232327403291f50646065c5218a4b0f220f6c3f1851500590c8e51b8073183d03ce33b86750ce619144a780f30646125c50991f522ba274c1938a0a892f0e741cd83331b06287413d89d28647191432d832f06460ce44a88a43149628941ed83150f4e28ec4d88a530972125c5234951a3ea45744ed40f38cee19b432280f312a2254c50a818d07360ccc5108d8304f627524a9d1f522ba27541938a0c92a30cbc191833912a247d48ae89dc92a328b418a87a7136a29740c1852d1b6503ce33b86750ce61914394871d01e60c8c19c8951079a254c5228a5514620f6c18a8a41136e12e40c18a490a5636ca4a9c7a7108628ac51386150b5228a24a8c95112a61e9c515827b13b1254e52d827b13d12546179915d05060dfc51a40f381e60f34179828306fe288a079ca190e1e1e9c1c58a09135e03cc0c18d34929f19dc33682df12c62554394894f12a2254a4b1c66d12c61ca41ce839b065a26746c1827b1291258e336867312c619144b2896923ea45744a4832112b9259638e85b50b5225b44b5896712ca1854421496d879a0a0c13e893a92c7264c39489631322254614183cc8ec30e7451c446f88b211ba16fc6770cea19cc336865b1316261c4bc895105be0f6c4b684b912fe116423787ed0ec20a8a508cdf51b3a38ac6af8a11073a15640ad8961123e0df417952038cea19dc05684352403039403c51ff8f223e7e3f1845087d319dc33a851707d202b251cc39b1b0528de6c8839f1b8912d622087670fbe12d228ac43d08a112d6204845087d3145436e86750ce603941f484b518552846092811b19523e7c6af44b5899212d24f0c11922e512d633686e10da619cc36e867723e21adc33a80e5036647fc2a684f7096a27841ce8c1e93c330d460f80c70cb6480420484570fca1f9c3ec87930e56065c0cc89e1079a28e451b84978a6202ce059849693c30a0c13d8a1106722782900c409147a0f3413e80c285e70bcc1e543e989920fa28ffc1b3180121ee43d88750b6a21a28fec44123ed47ee274857722c147d613b83cca3e347c433b867303a147c636986dd18961b4c33a86dd0cee47c433991f50152004c80351f5989600d41f78e3323ea47ec08b80aca3f7331c7228d270882005c02691f98ece1f7c8fbc40908a547d60a780aca3e7110422851f18dba1b4c0728c4aa3df054405651ed8a2619d437251eb8a7a47a61c58710a3cf10d40a98064a3cb08b48a6417785320a740bb49df983e047c5f749cf82960d8a05cc0b913ce275c18c89de817302e44ec832513a102e618f8331139d02d605c80b50029478e00b804ea3c3110403551df88122a9a288c0e10a214776127825105ad476e0a591d98db614728ebc2210b3547561288202a383470421e8452a3a734347158d5f109f) (ReplayFast.packedGroup 6 0x145668290ad1b2a484c70892110a2a308a909c55d0882057c5bb921109ba110402287df0fba1dc43ea806900da14d429b8019001a12548cd860b07fe112c70b5211881e308a907c7df0f9216241f0520d812e00528a1c43d228543762ea90dca417121478b46f7887a1bda904c4dd0a1548161088814a40708e430251e59eae3bbc28484190bd1474e3ef90efa37e34127c9c42b1f2643ba8e0c4a907f93a5e2778e96a18f13742864f9f8a1210f473a8f9ea0ab11144884315885e4152084c109062942b6769807118451bde2ab845083af057c222855309ba075a350c4a109a118ae220911a86e71374856430182be431a0f8c3730d420c040f886f68c4b18ac2138624a323022c086517f80ea3a328afc24922bd3ef669581611b1d31967de8c649d7303040bd4ea7815e0b8c75c83a08f5f1ebc753515b8cce0a82423c84722b545b61c48710a1fb34140b08e108eff1dfc0644f6da2423f423e0c65d0f813b862b681bc9417137c5058ee100a1399e2c3846707c52dee36d851e949318c48f24a478b0e3b723acc01b003a1d62520c37d079527163db876a8f7b18d436c86028f2b1b8c301473b870e4642381c1e104a51876381816b0a8d0ae6337869683af292429a40f381e6440c61540f38f7a367470e81d71952271415c861d185638ac07987650fba014422a91c1022e15342aa840701ba38cc24284d90e761472079ce2b0f7a367470e81d7195234344e282b90c3a291c6158b7916fa1dc43ca87670fbe11548e0854d0aaa101c71980eb0046112c20083ff0c3218542d085a5094a127c7878a41037a070c79f838302f60b5c18986950cb203cc3a84a41822e04cc8e94795809e01447a48001047a01a40ab85db040608743ca47bd9c3a075c6548d0d0c3a27143de8e2b0aae057c73347bd948e2dec70e81d7195234344e282b90c3a30ac3de81571482399e22a87df0fba1d9c3b8917e83af343470e89c50572291c6158b7916fa3a4c21a8d9d1eda13a409e81d702ae057c3778e2b012643f473341d79c3a271415c8c2b1d263674686861d148e075c6e8916d1bea0e646c5516d9c3a271415c84351eda04f452a4f6d9c3a271415c8f6d1d6637d27b6cc2b1c3a271415c8e931b3a34346af8159086a291c0eb8dd10236176c8a58e2b23a6155c3c68f889b173eac51cc06d1b16098215cce1d1c4a18746158f6d1b3a45b46548a39185611543ef876701ba014408b812102560ae28b6ce2503ae18f47b68d9d185601c430e8e1d03ae37445bc8b7d22da1f943cd857b01d6480c0a081c2a40701c41c783c3076209940f38f3c9edb387430e8a4703ae37445bb855d0fbe1f743f387671eae1e1c3b887932406357c9038ca9240a288c6fa8d0d00da08f42ed8f6ca40f049c028520582ae187470e855d16ee1f7c3b38f570f0e1f9c3c992031abe34340af912d1c55480e0eb8dd109be0474284805108ce32a490181591a19480e08e8a2312a6064c6fa8083018e053405351f582b2046403687730ece1e1c026800501e946ee15281f703991876615820b148e176c101861d0c32467e01191ba944b01c451242e184be0b84130516f9bea08346544a398a9e28e28b6cc2b136e28e289bc13d00c9447e106812b00a1441e274916ca1871b4c36450bf8dc21962795c4e9027e3caa822c13722dd1e563ca8df4a03f12942d282d69fc704d402f4f6d844625a27a9c4411f5601aa797cd8b04bd3ace0a9843514a92dee0eb863c96ef157422a4a5d846a018252ac23500c9294e0ed81fa8d931b2432c4a51892a14d2526c4351ea5291e0eb8638947711543ef87670f0e01340028c9683af075c61546178892407a13dc4a10645075e70e8d0d0882075c2038a4716f22df451d8ca9149a1f7c3ee87670ee209ec71286171b3a049c028804d041600040028069217a433c0ab8e2b1abe13bc0458e95022a073404f82a9062242fa13dce1d1a1a110451d8a4d0fba1dc43ef876703ae101c523827b14a2294a526c1d7080e38745238455149a3674528c0771fc529365208e1c84f71f743b887df0ece387451d8ca90882075c2038a47041609ec0278041000203745268d9c9477075c2038a5094070c4410049c5888234320ebcc2b081e075a468c43f0ab61afc89e88cd9f2e142a3cac117023e04ac6af8f431c49185e03b80dd007200640358069047a055c41882850372082c289c11700a10ae66fa8d5f055a022c05241eba23e113a0ebc8d10c2e2344141827b04e223342898a471c3a367412a8b7b16ee30ac686844108a61f7c3ee87670ee205745298e250aba27145018a3b03ae0b841b682b90f2a07aa529cd9d1c3a32a4686844116f22df4526801900024324798804d01aa045c09281191bea357c156808b09d2044c74a8a0d07060b5a526d0bd00d238ac0ab815909c6357c09c8e9482bb006c0ae806891a3291c5268c2a919b291c4668fe31855233603b8c2a8c2f01cc61545139a1a38745298ca90a9a115c3ee87710fbe1d9c61584410c2e01dc13d82831b3a144c026800100d20564449d0991abd144e08b8125024e04646fa8e251abe0ab404583670a2602aa30bcc2b148e185c00c803c8c2f291c70e84410a9a115c3ee877100d608f430b86370e9608541424617948e224c6158041099623442d788cd0c2e455a529cc2b14a3291c0398a4d8046)) (q (ReplayFast.packedGroup 6 0x15dc8fb8edf16fd0a5609c808b21722afa149c56d0a3503d63c28011173e03ec5a58ca115da0a5c1498abf01ea045c14a8b1b0232047c59a8b6700ee03741dc8a31037215b40ab8ba509c203f214ac117217503d655f8011173e03d486d8b1a81eb1e140088b9f01f62d2c14b8293109e03d45d2815702b22cd403b814501ba15b40dd401199422bb448a8b7f002e0f4c07d8b4b008a0a5c14a8baf00221d948b98117068a2afa5d7c019157e07d45d4c40f1d51274e2ad8454922b0a4407d8b4b19422bb4256873b8e762afa3dac2ad1dda037c052473b83ea1cec50c8b668e77084c5d48597039d0d16090812b024e2c6c5b38b3501160ab4737429181f62d2c6508aed095a0a441a287671dde013c0288017157e045c5bf873b173e481c0958b3516ce01dc156889a8e772a1c147842d1f3a123c24685870b2e16445d48fc50a421adc2f743458e7634143ef844108aa2afc8818fe7174a153c5cf40fb888203ec8c283451752328457684ad1b920954543828f041a2d9c4ec85d5201e259c58d8381061a094c0ed87b5173e10cc37189d30c0627542728475222e18ea3dad1751b2903ee1a28ba919422bb422084ad0a9a1ed407d8ba5122a2e7c2ad855d175e2cd46ab8dc9041a2d9c1de82ad0db237e60a183669b933284576804f002e365655f903b16fd355e3b3873a922b10cc27184530fbe1d9c3e4882720c62dfa413c915104e45ca411c3d3104503ee3da854d068a2ea46508aed0a9e15545cf8baf0e761e1c3e480fb08ce120448a8b7e81f71b5c21982970526445c28e84db09d2045c07d8b1a8f6b15341a28ba90f6a355c5d2854f0aaa155c5cf8baf166a1b5c0a2851c8f6b1ed45d28d57a2062afa3dac54f173e120468243458f6a1d9c3ef91bf068a34162048b7e868b1ed43b387df237e101c1a290228f6b32845768345120e2afc00b903916fd0d166508aed084634148df84070882108420f8255068a1dcc2568203047a081c035838100321c0c200434584221d9c3da890700a2005c5bf8ee3173e0d140908b67208a2c6a682cca115da084422084ad0fbe1f743b387711f9a3d22650c4ad1a0a019402e8435173e2afc0388b35194204740948b1b22f62d9a650c4ad1a0a01945c9844119422d2c21a8b9f08420a4c2ae8b770fbe1f9c3c38793146e2c6c74a917b02ae288c5b34d0599422d2c14981170282053409a814f166a2d9c58d8b9f073228dc0ac87850f1a06542ae8b9299432e4c2568abf21e601cc5d4806100ba10d45cf8117052605040a68135166a2d9c58d855d0d86137c8c48a36944304e47a144ad895a08545a54a1f881a0fb2256c21f157e2bb4256821d16cd12b65c98441041612b43b6918100a2055c092812b023e2cd45cf8fa316350d16149829102561b0c1a244ad84161ee46508b3501ba008c6828b7f081a00fc206802304aa0a4411081c7038a18e41f683ef1436287c20f85b307fe12b45104d059726082c00b804f0ed21f2c11091cf175132861498291024a328267dc4af007d32861cc83409847138c86f4b6b89d204fc290430782620c1a5b4c34f06aa06e246ac217060a091c10045158baa0c1410245138476018201bce030a261d9c3ef8037184610246fc8fe72206382c4db8e108a27235428a8ca1006e101c61184091bf2008c075903500ee372482d84891c2a08442898f6a91ab00dc46a84091bf1294686b803e91ab365428a8ca11a0a110401b840718463f9c705855d0046440c708815f232a031c86448b58422217e5bb8ef1240d00de68280370e771f7c8df40378e76382c3e48767006e365442f8dc911aa22d46fc48d5984614546508b6b16d2005c8b983e1120e013c08b85871c2a082c219900f0baa081c0e7860522aa0e040fb81ef09d228a416b485f8f921d9c28a8ca110be37e400b83e1009e082c2c38fdd1845217e611873b1fce382a39dd0ef184600dc6ca876701ba1cec6fc87dd0ee223546e4885f1c2e341421f85151942308c1218f492076084470a485f8ece14546508c23006e365406e873b1bf223546e487e50eba13dc02180230896103481d863d007e100470a86eb10be34140f3859d0422299c22085bd00a2178c80148d5984600dc6ca80dd00ee40d239dc7670a2a32843e4917322ea245408b8d5708ce3c5a01bc5151942010c61180371c16049c2ae88d50fbe1f743b3873b240e013470a8211000e37248af8e172356137c84c8d5691ab00dc7808e0a8e771454650812716d62da43b38f57240e464c1058df9085e0c542cb8467092611fc287909519f500de6828c23242600dc70a85151942005c90791be806f474c28a8ca1116a37e400b8c2316d62da43b387c9009a013c48a83e1022e046410584670b0e355c80784e90116073c74a80a7005e00dc018873a916b3f9c6114515a422294490a85151aae308c5b58b691a0a485c0ab815921fa36542b880eb0382010401d82f110623f6c6e4837b06fe0de445388d5116a090c0f852179846294490a88850a2a008c881803b01d605ca528cc2300e236540168a510aae15747088a4d1c152946611802d1a0a110428a8d5700e236540ac80731b92485422b87dd0ee21f54034806d0032090c70b9103089638441ff84e114a148560168c230812016c6fc4515826a1452909cfe71bf142b6224842a8a2b00b428a901b1c15) (q (ReplayFast.packedGroup 6 0x36479e428d84520a324b6c12b12d94c7610a89daa63749b4016505f88ce417a98cd26d1a05209e3b387c9104d4c5e09386829f7704640ad92568d071aec7dd46818d021a0c306531589d204fc28f5243855a490a7d9c20918ee3eca989c43f221d4c461c78117037148262a99208a61f047c08c8d90a3b305448ec530d8af61d4a920c13324814c2e2e28e78a36715dc8d952db81c2121496d463f823218fc37c5309873e066288cc56f2231202e27481148df3046464b45638df2202c2b14e7d9cfa241a976c43f25d94c1e07292b4a60b039424284d8852f038414b53038c420c8a980c14b0a394bfe2ef8202a3e30ba416b46c9a3e21b2297ec43d1ca14bee00b8964a5f3158422b52f785363cfa97ac56d09c6203a979c14101494bc6730830b026210a408852ef89160acc05452ed8b8a183a788cf110bdd4bae15480aca5d30aa417e52e7887e3112426c21f10994b9634686890a894b8e10786c30bdd4b860e280aca5bf1f7c8a152dd8ab6115a96dc145014d4b6607092d782860a5a96ac6c30246142a969c36703fa0d82968c143076a0a9c0e184bd01594b3e7ca85eea59b0dec1e452cb8d0e135a964d17b1a7d4b1e0448014a58b171460c52c3873636a2960c15714413d9631c89a8868f3d941a3482f88d611a441752bf8e960f3295ec20f0d8644e295dc8c311ea4ae61bf8710a56f11e470a52b5890a498a959d17b1a8d4ac63ef8f00a55f056c2708536a55b16942024e15811a3852955c1570a6d4aa62118f7292ab083c4aa449d893a40ca948c04725214a9e2a78bfea54b128420252a3841e1b0c950c5c50bd54a7e2c39264a53b161c94dc21f039d4a662e18f72a52f083c36186638252198a358c6b122954a5611a913ca5270a940e94fff9cc210a48224f4181063d02071c0e31ffd4a4626f91aaa51f494c227528d9dfe17ba945c08f00294a2614c81d0a50f071c5305285846a49ea941c29d053202a2940c55d1bc149fe0028952a4fb16242f7527b829a0172477c5af11dd49e614c864b0cae166c0e8527781aa02240535275855a46d2939c1f703de0b5a938c13702253ed61078fb4a4df035404480c482eb02ec0ba526d843a2862935c15b24c149a62e28832a4cf119c1ee4c6fa13231ba7d2c1f71f49499610e913ca4c70ab48f7526182363e227a0cf4101f9496e26f925aa273171489c47bb8f762082924d2490bdd497e21a925d827a3d7292dc11d0a11496605b808f0ddd44de21a9136a4af0e7c2ac8194a4ab011c26f8b7724a746ac3ee5251846a2862927c2a503994936185924b843a0802924d24704c945ee111813b22f60192923ceef0f3149160458135014d490e0458137014949062748110a427011c90950fd89de43f291fd0f7085548f61be83c682eb0e0c0838174a47704d48c852398252154c4a787f91f11328621a8ca08dc3120c28d86e11f89120e28f84830a3948de09281949bff13a46ff52358abe48ce1ce8194a46307cc15481d4a45f43f40aa522d802e04849168e779cee014a916c4df0242142a915c2ad028648a61dc8366a44f108421486029ae3489c08f812b1ae1489e6aa81211c1117c621985ff0be21812912cd93025636ba911c4df09ba2fb2910c54f0ab6311a90fc2310dc617fa887d10f08a54876602855b17f9420e2ea90828a7b14f429f84d29b6f153c2ad8db6a4371a2c202521984621e52847c433211d485e0938e009b93107c6e45215887e113a5d7cbaf0ded484e27087a8a22f07cc88b521189be13746b3520f89c2056c07c43db8a16143c20983db08a1476e14c829b06c9474e14e829b022546de05d80b7014946be2ab85611c9546562bd81bc938b13a4822434180a627141a05189811604dc15680aaa0db13cc83650b788ce42da81fc207207e080a8c1c1d306a618124dac557136945c621f8b76a2d70f7c8abcef508ad45562038690a2a71f7c4db513d855a074a898d1850099445e15281d4a1fb022c08a50f988ea1482877c68d01820b5a86fc4330dc6052c77b4fe988863fa2869c5871fb92a1e20a8a8692db084c4b650cf823a433a81ec42920793fce0238ff29e9311047a44ea7830a3a9a505c121141542ee21a9170a16b008c8b5502385ba454a801c40f22ad3e8e21f913c9e87112487c46b188921ac2789c0431e2528de08e8a368c3b15cc30e4f17842646da288c5790a21129e01284a68a2b089428a4513886e144a516c0751459398610e91789c2f15e48ed435386a6455270ac4eb216920ce41983e09c2310d489849678baa259a705c43107e1380e2ee85849b93109c3014d958b0e2d2a47dc659055e074a47ccfd11cc203f2464c8f911921c9447d4d57975e114a3cac4330f2934162039144994313a47fb48319062070a5d7cef507c12e9605b8178973f11248694b9386f6094a5bfc6e316d52d9e2208964969710241f08ef522892cd62ea8602963710248a2453589ba14d2576c60b0a6d2afe3ea8536950f13742a7860b136e3b6c29b4a31a3261d9c48ac7df16ed1e96822830b042e10a4103473b8aa2463a256c0e723050d168d783de852f0ab4056429581ba0902148c7a50c4500460088b92851f15fc72b40fb847a25a207ac0eb146100460088b9f052203ec5a58ca115da110425680f50eca1f7414a8b1b051e2cd408c91730e762dfa147ca87051e) (ReplayFast.packedGroup 6 0x1f4441989de9fbb3f74092812b1b593f766c881271c0d277e6008125183d1f463e89339106630040938c3c8fa320cc00b933d0fa21dbc0268c01023227145f7483184160f644ef81f51fba4cc49a2858705663b742cd81170c9e20c24efcd252216082c84b8833002e445408b89df23b204840958d5301c2022c74b80a71c1a119c8bb9142a3b320cc61e51158882005c88a49df8416425c41980e1090a432c4ef510b906630d284bc14326f20ab441983d3221630f40709243015a425c5f7510b81c24ad282fc48523b134964198d251a36082c5ed8fdd2662161c1568edd02563402692c8331a4a33949a78d01024a47bc68a4d259066005c68a915f1a4a2c6c3ef905f22154de60fa8a18a69f20cc9a79339a6723b729a7d34f19c947be419801723dd442e4198017221647be026876722be1f7c58d8d24a21720cc8858d01023e3fbc66a510b9066005c70b933907c21f2c3f0845308ae10f42a68d1f01c2128488591eea6ef0f841ef85f18b0e119c2f853758126044a9b9c01503be0b5a9b8c1571e554dbe090884ea6db008c207803f0d2e13627efcfdf207d4dae3968540a443488461d855518814da610d86028527138c0a28292a6cf09141444e77802e04ac73b8f6f8d7e3dba9b2d14317b11a862b886a0a6c7056c6684473846211ca9b0c4290a414d7e21f8d20a1a701dc869534f824a4d3c680535d823235ba9adc08b025a02929accdad024234d29abc15912a520c606e8077007220c406e8fd5097a01029aac2470a294d4e277904481ab035479e5157a2ae0f829a8c56118814d3e08c812719aa271468d50978242425a9a6c6e30866181276aced517f94d1e95b8658a31f111c2708161231d4cce37185f09deb08540fa9345202e07347d2867b0b36193c3288581207e080c045824703d120ce40a9347042600b49a39333002e07d49a68ef510654d36109914522be46fc681534b86fe18a29a1c38302f1092e1259342a69304dc74a5347a6824cca9a2c29903994d0e12682d6a68307d4936533f8c563bc48c9533d87c24ce62c39338a20f04fc883533b824a049c60d51f1853247c299bc2491e7d4cce06c933717f6005c2c483e10fa21dbc8559193024a04649995339845244f299bd15f0b12005c5a591cf0f961f848df8bdca66b15bc8194f558dfe09247aa5333805a2fa44e28c3092d341142148968a63708a450c527d89de15bc7f652698256047c6b2520b825a49a288bc229222d451e09691469e431f948a24e5f8aaa113a4b6ce5f0bdd1f3e72f927c8c6f11143d440d9a2be03621eac217050d0a3610b8f2081b31f3c203933501b23f4c61b40d9a66a1f3c20380d91fa630e43e7933501b2178431b85c52636101c00b83d50b124c2c1dc8229266627dc40b828d05161f5c147823d1fd2185c61943d58b8a00b461c896d0d7a0f547868be9022e0384905533588121f3a946d28d0ed94cce03b804f186e44963b685c522494c6e8af82130f9e102401683b9041603642f0863713b623545568aaf005a4c6c0a187b51f8707cc0f68fc2a65b037c0e14b118046100a3e7c81504262c443e780170b120f843e587e1237e00b23e7cb1122be1f3a914c0ad23da06f23e7c58904160ab40a192290d6e005c1f087cf1dfe4c641dc835d264e4cb2998c1f503994cb614d82ad02862e5c996926c9623084c06c80170b120f843e78eff162200dc8af8d0326321adc35d8cfd265f05148d94b11802e084c2c483e10f9e3bfc10583b902860ab4914835d0d6e4c648af8b10a63317142f34b1185360ab40a1931916224cb60f981ed060a037c8da82d68c4b1a24312532989ba141a929d25322894c8e2bb9300a63f0a6414d835ca63b11048df912100d94b1635e88f2a4d3022c800496d986225b461b5215842a081a869c1451fa93fbe04592da9fc30aa432d4c198b0e3c8a419c3e10fd3161c7fe43d58d7a047c786428d87720a320fcc1430385036606c84071fa61fa207ac6870d121d5206cd2150c661fa403b83c50bc20f640fa80f507aa082c1098285106600b40fc8247048a3c8c0e682990cf60364587c64f0b3507e603b81f5078a0a147f781cf039a46ec14c867b0af6166c0fc864f070e3f6a419c20b002e46fc3ef87c921a60f821eac077002e13e42c483e110661f1c3e884150b8617143b8876f00a608541018247022e08f49918fef07aa00640ab806e89f3110488740f58fd207d490a8077078a30641058213050a03d457f8b0124d200b207ac7e900ee07d41e282850b1218cc00b804307a6473c3e787c70f963bfc3f08fe101ea4b1427c8b0f162249a207ac0770af203d27f0c07715f62be4123824501b23f82962c1f500ee2c0c5828cfd24d3091c12291bb263d306690a8633002e30649628d16983318cc3f48077078a005c8e7858918321f443e59269082a170c3b787e1161e2c44029844f042a080c12381170a9a091406c81c2a42b1fa41e2931c8fd348541e28aad155e15ec99687e904264ca40164e5f802e397a80fc44b0eae1d4c34a87010cb60ffc80f8400a65b17148af8c36a657196c348522b845248aa90ac01716ce4852994c8d524da03840a187b503e607b40de80bb05ad4c9e00b8b66a64b0cc444d5215802e457c8e787cb0fc22c6c5ee44f98b8a485427c91aaa6472e545cb824501b14c868368114a63f))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca45534aa1831a0a6c5948ff515622cb45508f130b864852596c0f705360ee411491b29653101c7e980f696172c2c9d58a9096172c2c11e8b2185362c7610a8200961746fc3ee877108820a74857806a960705140708f5a95f3051c8504af58dc64c02574c299053a4bca08ac2370229258e0a3896295cb04cc9cb4acf8b9e10cc8a5418d9ec603dc14c829d1572063457481411cdd06365678b7902022b3c5bc8b0b08822d1c0c68ad5153247da56ac20b030d063611e824303192b3e07b80e1274d258616382bb05322582564c23d25ed045614d82990dc6052c1b240f781ee0a7441f8a9081ef045411e80f70536090c79f82c9853a20fc560418d85363cfc5d541159ec62d6c07b8255030e082c08a8ae916620634585411581ee09540c3820b16b601f47b182c7058a04545648af50882194c54c84550592094c31c88aa95331f7c3ee87670ee23d22329d14f000213e2164cac905922ca42a78b2d22062a62164c4070a9a0a6c79f8ac905922ce42aa8b2d09424c0c30b42c98a9a176c5648af5022a03dc12a818704160b141648acf165a05e43298b1520c2047c82f8b1c959f112c271916308122c82564c0f704aa061c1058115031a2b243cc8767240e465c9ce8b02959309540c38fb5043a2be20c6c441031a3d24036876d0ece1e6c3ef8261031211520c6c7730eee1dc43b3879b0fba0144130818d08a9045607b8255030e082c5ad82c505922b3c5648441022a28e403683990ee22b543ee8b7708aa2b7c8be8ae4822b2b240ac8114a2fb4e7c0b84fad9f1a06527b1c29b12cd3d861128f43853646325c1c43d23ed25860fd81cc91fb01842118fa8830f0b1c162829b0402081c2ed825282ff23f40c3817f12c123f6485818311f92d6e07b8255158b0b14163829b158a176c1298f60958b0a6c7d4480b80fe3eb2115c4190a1905de32b864b053208ac42b859b03a503de54e93af276a4eac07b410188121f4207bca91088205dc0808119158a2d6c203880b01ee45cc0268aa70002001477190cf15612d6e0bb810102b20b1416480f102e201243e8939b00f22a9c2058884959b1f7c8be87dc958b05dc080811900a211040ac87650ee201a400c8f0a81ef04040ac817702321d943c284410ee201a400580f709b600643b387df109e0b1416480f102e2012403c8ab522aa110422887d1110a102c5c14101a7362a549cd81770882195c16382c505921a8c56687650ece1dc43ef8b5b00323d8c0bc810127862ac425086911e8615a4819840725f22b127b1c65316ee2ac25adc29b053a3d8a566c11700a22ae409b82131541202e10593a88ca70a6c14e880a82ef4ee40bb822b275105de0bb93b90ca604d40bb8a949107122424b488188624392329c6a3152905de22081770ca62b7c5668441277d194e16282c901e205c40ac84410ca6192c14d8299053a4a0c03988831102005400c80690ee21f749e1927b0dda4ef45ad53c388822dda941c15908822ac42ae811d09be2b343c687f703261424063846725054f063b893bf8fba2dda9dec325111d05de0bb93b8a777086470853b9a7362a2a9dbc7dd12d54cde14d933695cb15342ab883915c94ed69d68a9ca74b05449d24acd8ee21e14418411582ae0a6c14e8ac9159a057c08a84ef15c91a8e16282c905360a7408686a323a54ece11693a8a73b0a6c6ff939d15294ec62cb81d29ec742f40348f6315694ebe54e93ab15314eb614d821b23194eae10a93a983ea4d129d3c48925054e9637191da9707195c163854d0ac22e0c25090331e854e8e219907ca7431bfc2b78752953b4e6c54e539d890a4e727b1c1571ec505de0a78176a73f04fc9cb539d81ca4a0a9cdc0231e153b660118ed8a73308ec781539789d2474a9cac1530dc608ec8ed50938866424c36e85fea72712248c45391881230a2004c009001a46aa938c78d03250c3e045830f24e1405609490148b07160c2d3538f9c76154c720538d881220ca43bc49f10ed4e2e94887dca713161c93353878f923492907c08d01550f9e21781510dc63b8c2478f9d07ce1094290441d89c210749075385a3364b7a790d0d91dfe3c8243bc09310ed4e0e82483eaa70318d49c049098b0e24229c0c6d70bfd43c621b90f08d07137c08e8682a6ff23d48f5888ca6fb1aec98c50158d86143a1cbc39720294dee08c804d26f31d9c3ef89b4a6bb158422a534f8fbe451286bc41121ae00ea93dc22f24f513ee27d83dca67b106429b53398aba153c63f5331887e10f46605315824e4d7285fcb3116660b5a5b5c6e308662daa2f8c0170ece1f2402683e107be045c2f84b6b96d612f485f42b5890a0ad285fc6e326291b4636890bea35f15748d7530f8abe38d2758c64d1d6147be8c2804ea367050c156835ca21711f404680a69dab3b54093811917d5271e5328a630b5e271a7c0c4331f0140660a186e323651f4688587d1002e40625d4c023175145de8bb811f025635ba8bbcd530242381a88ad30f1aa6049469a510b8fa2005c02787670fbe20cc8af8c351636312280cc04f0ed21f2c80c83e0a00b05148025097809e1da43e58d2587c2280e2c3913c93bf1a8c089487788ea11920f6c1f303da0b5a3e8c9df0fa121a643485ab10ed277e10583d926f23bd23e8cd2510661f4488a8c349083091c501483182b221044a947d19062) (ReplayFast.packedGroup 6 0x46ac9db4ff3909e1d944f04f6b9d6e136274ec37d079136de8bd80369413175481f49f5965a04841f449d787c2161c3e249d1826a3b4a19bc13521410cbe1978337067e0ce450b4337865e279c19e89d0865f0ccc19b832f13ad27c60e4836693df0a6417582d68e670df40d2817887131ccc1c449ad86760ca450449a5934a27bc4d3853113e926964f889a50a5226b24f8c52b0a5a27c2507c31b066a0cb45074a859b6e3a745428a5a9e93008c2069035007a12bc1478b109c271bdc89090bc9c0f42f489089b49c0b10b49414df5881a008c01f40ed8af603b26dbc6f1278536462ae8db68c23111c3084d538ada3812680c58f27d119ae04590f482ef3a340bb42a38cd60a8a43bc4f110ed11ce31a8472993b05ac97a4c1f803e49ba592c0f716492e3e0c68b8e8f6b050c3da4b65885243da0cdc19b0059281e503916d14e92d8e3b2917296bf1acc7d443838d66081a0f4cec122e5066e5af8df51fea381c0cd8d9116be37d460f840d00462d945b191030f8610f41c18c9d03d2354c1ff84951a02244648881d70eca45226a9c41f1fca340423390ec87072d7c4408df48337307c0cd90991aa5066e5af8df51e92384c70387c30a9e066c64e8d01070610f45bcc16103532b344db419b881a008c3e18431214a2de403891a11aa6066c0d48d0102c222227a4cb5f1bea3b8620580e109121a82709cb5f1fea37d2707c43101c20504244904b21d215226f9c0a700263daa1c1cfe71c1a45da0f4c1171be644547ee86ef1bfe038c1c181e89c1b0384244824096bf2d7c60f4e0589c645826e2c075025e3b425afcb5f22061f0a6e1c08b026a13bc0ab810e96bf370c3ef87671b8a32748b9883f16be37ce04591149b8b34046f98dc51b861f743b8844116be36440af910500da3eac7094df39b861f743b884091a021f4464e807316be43ac6c84b5f96be213464e4b5f96be37cc7034b5f9d26327420487d11b8a051406e80171a0211045b28b6323ee13e43ef87e50fba082c3e4879b0ee240145af83e11aa6384c2c381cf048644140f38fd102ae098c3e1838f1dc137ce84c8d5322ea1d9c3ef8dc3a3fa34026c7c07527c9354622280450ee21ea400690bc99ff010481481c5014903b61e180ec9937048422381591fe61d948948001000a433a60ec16f062243f2236c46d0eda1d9c2338eff0fbe46a25b0c20b16bf176c8af8203030e3e9481f8251049e19347588fdb258d2d6e1e2930c8f871f0c7068b5b1be640ec60e47c396b637cc60e841127de326c60e93ed1c0a00b467f84411aa21d9c3ef8b771b1e03ac5ad8df3206a01dc6e182111e92383c225802308aa156c01b854d0eda1d743cd8b6116be10041ff803f0b3a16942d0849f094a079c787825f047a3cfc3e184872092148c75586ab0ea11f0e1f784d90b0e1f0a6a8d3ed1c0a2d6c6f993ef1936307424493dd240e01446c78121052a35429eecf491c1e4fbc64d821127b94fb660e8b5b1fce37ca5adccff005a10249f78c9b183a46fc3ef876716b64fb47024b5b983a00b49f78c9b081246fc3ef87c9002e0f842c38f491c1e11044b28e0d0b9e13e41058b6116be17c4366900f207e074c1288b5aa7db45d49f64f49983a3d246e193f183ea2ea27a4cc1d27e237cc81d93ef19363834108802d27e6161c86c8817104233fc3b8876f04863d229f9cc1d27e237cc206848907dd4fc69f78c9b005a10fc00b93f112ca38329f8d3ef1936005c0168255087e182460e8b6116be10248fb8b4b221e1f7c2c3820b0ece175480789672112074c1c08e0516b645d46a853ef983a4fbc6c7884d80e221329f7c21f27de384470253ef805a33fc22093eea5e71f7c97987dca7df00b42ae8c1d08aa1f7c3ee8cff0f0e1dc441893eda13235429f5c159123d4fa62d0853aa5631d9c958509b8c6a1b5c913909aa7cf02341eb53e582823b429f1c23d1ee54f8659693df8ece1f7c58d53dda2be370a9edc62305221aba287c1170a1d4f661cf8036a34f17148d353d7884e17f29eac2ff12cd4f4e2239104a7a316242f340c1804a023c1ff80c10ddd4f3e208803a89f716242e283d31dde1f243e984fb26314f3622089650002453a9e5c6bb0d8600da9e4c21d040d186e69e8dcf02c233aa1c4c61b07121c329e3c381040d4f0e74e8a8527854f161c38252950b1c7c54253c38e2e2962542c72515094ef613382f125993cbe797806a84eb0de413a53b58ab21bcc44491e911d14ebe2c3934ca42f13a409c851aa1db485c09390ed0ffe00043b79128a753088c2a4430f89e60c3a84dc6d72135429609790a4a74f161c705539f8af63c3c80f539da44e147a9cbc44d0c5a189c37f863ca61315fc824530384860982917d22f1efd42b627790aca60308ec8f352f782824282979c7870ee220c28bec01707a6010c26f917ca507123c149517d8f521d945964f55889a3d528b1c46701c21a82830c55d16ee1f7c7ab8eef252d408636c91cc9fa70844903876d0ed63bfc73a902108324c5a2f6c13b14a90f46028876d0ed63bfc73a83d10bd92eae0a08b7980e23a6a151c2dd0545231e38b88c68a7717442c245238982148a29cc53b0a7210aa5adc1cf05d649cc7ed928a968f10cc36b91cc9673050403f4b2d82420132594c55f26112c2e211842106fe0de435a4aa1961603dc0c680d91542)) (q (ReplayFast.packedGroup 6 0x22922d8c33f06562272265cf5900590f0647488dd0a6222221d7c6870d121d32144c2891cba066a144c6bf0d7a3892133c3fb0511078e08480a10532099c3438eb7099a132c04f83af078a0f043a3873d0a3a025c0f689271da2078c3278c6483c725cc49d81e30b62265a493c2ed04ce1a1c14c8eb707820ebc0f1826d03da196c0f2427792ee255c194894284cf0424133826d04ee08023f4c7e9138e16b42dc89ca84ff16942e7844b04fa18a213cc99d237a24ea133c10904fe099c13c820091df151446d87c288cb11942d685b91271119649785af12e10a2623286b50cb109f6344837f23e1099e13f827d0512099c0e588ea84ff09fc13e826f124e23bc44b492786f61a2c0f091f084ff09fc13788f08fd3271c53e85b1139909fe084827f040114164ba893d0b6226621f2c5f707ca10e213fc27d039609e4061850507f2483213ec1c904fa09fc475826782121fa413382730401247e22586290852421c2ec491d923a24b449f8329125524762a28fc1134a0cfc19389c091cf24bc2da897491af26642d5893c8c9f277c08645059392396453c450385da0c0607083c683c7078c90642f38a0a140c46b419f8b5616dc531410985da0de407083c7042a0424758824525fd04261bc80e1013e0c040bc837901c20bcc0cf856f0211067e176837901c20f1c159809f06020a648f88245033e402c2ee9346821302841bc80e105da0f1c04f83010d121a1c14c82b311ce457417981090c6a17543a681790bf642b2084c0a106f20384176809f0602042448e82990566239c32782f2923b3fac79a81788c9f02843468687099e1a2432782b30dda1d348b390e50b35239e1e3821505e6073c13f826703da403c80586870d12239c3a68c930dd9239e179856f02f10c0618082ed06f203841e38215048a4bfc473915c86030bb41bc80e1078e0bcc05080c723e23ac48ae809f14423a5410a8421085213bc101920d21c209bc13380191ffa161c48f891d0a9a1d0c913897f06022b445708ad715962bac0af86c3124d0c064c28b2b06022c124c2c98d06022ccc4c28b1e931b2c3457d898584261b0c4a5497f923e1f0c5738b9d1746084c36183d0923b438448f86890d0e190c346874d11b61bb418a891c923f247c5688ae102522b5a48fc91f16ba0494595491f824e04ac58f491d965e2b9c5ce8b09171a2dd4204933e91cf0b4c15982991d2a1acc27888e7241a19640e581e31c05239e214920d03be080a46dc8db11ce25fc298898c91cf14b4295898491b7247c48e85291251140643e88db0a02239a6e0c62d0c7136f62e28f129af345bc1078211192934ee69d820d042637a269dcc8d041e32fa0cfc379033e05e2674c1db2789301e075841100810a56603840f052a3b62642c159109e49c225ac0e520690a566038023096a32140168ce900e235e481b8dc1052a36f4204887321152456220891496c3000470944b5805a301c14a8dbd206e370467491030f86153c25a82951b7a40dc6e08c0722ea426469d4295805a301c20882951106321214ad0371b82301c20890b70fbe1d9c3ee804900fa416c244819b052a34ec0908b2d00a2001c5b092911b8d42de81b8dc1005a42dc4db87c2a16f440c603508b810e34ea81bd0371fea36f281bd08b190a29348458c85180e01c46bc8ce90f8600b485b9037033643ae87a8e06a117422c024807aa11700b484590b7888233a2845c04900fa3fd46de8ce925f6066c219903705261f0a81bc441081240dc6bc815f0dee1f743b8907ea06f15dc207932f17524c1436b8ec69f7b01143b887a900d2136c8d24ec3a562464a3e3c5d50442259c30086030b2a163c7ef86ab0cb213c421547ab82be4f4a0f5c7ab03d61ea477f87c70bce13fc1ee424984923e9a6f6c1e3002923f610f88fc8d5b1ab43854de788921e8c20590371bbf009c2c1861685bf122416f4dd583b6094a6dbd00b042a4bfc21185dd0cfb0f5c3f886590cfa074a6c3c6d70a390c8e2b484e309421a447f683231a9300947614cf7a24a0142649c423226530562ea820496a31acc81f4a779aea057c66a49c994ee27242d489ca94ef16d42d78a76969f3ef466d49a7829a4e6245bc2271c2122b6233831490e71104979862a863305349d44293890a0a4a183c5cf089a422a01dcc150076440c6f6403b982a0c1c01d884d1b0d0c1e6498b4f0076361c6ea8de7063204846a4808b16a204ac01b83070f690c6667b90eb0fba213c6a49099182900ee67b8dd51bce377c2a7843d0a4a05f40af857d134e35246db8c9300fa049c566888910e6305488d813701fe008c2038037079a22dc01d88c10632027c4564db79baa379c6ef854f19ee14940be857d134e352485b81291b6d42de6ea8de71bbe153c67b852502fa15f44d38d49026a022c439807f21ee42dc70050f79bbe37546f38e750fc626da4d3c15f02fa1494078811d109e05cc3c687f71112247c0ca920900fa01540a689a7066a00da875cdd51bce26dc6ef4911892a111409389109bab37546c38c1521d303742428ba9081e4cbc2bb8ec709b137566ea8dde818328846ff813901824d0a7f9c1191fe5375687484071dc610246ea50e9a1d243ac6a486f70fbe1d9c4f08c93086a053c37b87df0ece27847ae8c92a1eb00044b250eba1b63052874cff51ba9429600b937aa097) (q (ReplayFast.packedGroup 6 0x8f43a3cf751a6d1d06121881710423bfc19587d70f3a1f9430882610e4225aa357c9b71a611a7e9f88be08d0301cc942885721e63bd21ddc5cf0c62486202fcc6118ca005c3408d29081220cc02f8231212e34c42048c610d0234a434f87cb0fc2450c699883300be319458d8d370c624b7469c83bb0db24e8234fc20b18c2005c6928c648d0331843408ed48d37082c69246818d361f7c340469b98c217a402f8c650f920ab411b869b276234b234dc017081234922f4cc6118ca084476a8681253e1f7c3f28eef0f3617a42e1926d043a079c82646819a6226dc330d1031a6518de2cb926485cb011431b402f8e3200ba150c2e50cc2061481187a105410bd617a8ece8cf70dfc3574671870e40c2151c66722b1032e15187a10195197e2768540819f02c406740ff81fe05ca066c0b10199195e1aa8b588ca71ab442186028c9710fc4e945b788ce4e9a2dac23b02a61b8c9ce45af814e02a415681548b53110421f8c5e84ff0fdc0bb827f154d14162c381b482ef05dc2828a9c8b0341543b2457f82f606ea2b1c5c5088e1f6a0bbc27f155a2a7407b80d904fe2a2c07b8177153909fe1fb8a9d276609fa282d3ad171d140e2338efc8a03057c43344ff835629621fbc3f7153912e62b78f2888cb04640ac886687ef0a6c90a842321c90f9626084bd0ead0f8e16382bb03f649e2176c3e315aa0bb21f1c2ed04160a6c1f242ed87c60bb21f2d34504d60802176caad07c60bb455080f702ee2a2a1f1d3ab05d905de03a817686ef154c29a43718486111c797432b887e171440b87d70d0220843ce877104861844734806d04c20b841b880090a5e1d6434f884a86030a6414e8e6e85db0bb47b1863885db4cdc562939b15162ab414d8a911592194c54c840723be3cfc30c8ee30c2e2ac44db8ab484ff195c325859b03ea4a2213ec4111cb509e60c68aac84ef051c74d42679f2a1152102c55b0abe365a0f1cd81117235fa0dac0171dce0f8a0d8c8bd0f29067e1bd826f079d04264238834816704749f540a18e9618f202fd31526b100a61568028806736ac65b81191ad900be34d852d06ee158a014c2ed03c600a416583008053078c08480a105da0a6413e892b0a060b3c1be805f012e027c01486711d6e12ec46e87490e7a133407288ef005e072c25c8946805f07ec2828991033e24ea014c097002a0284084827d0a060b3c02f8097013e09e40f1802f0066108421180b3005206d41fc850080530284084827d0a060b3c02f80970052027c13c81e3005e00cc2108423016624ac33d81cb0362132428e83e504fd06c64978277129a250c12b829481670a6420385b708ca19ec00a857f04cd00be747802f002900ce014809f00be078c05985b70a0221ec01981b0836b06d446b8992836b06d449b85a9127106d62d785b5131d02ce1028029013e09e405081e309fe06d428e809700be140c1be827d0212072c1959013002a0fdc47780b3123a16bc4ac899b065225120d8c1b101010cae33d81cb03c609e404f805f01420fac2328ebb20a2473419544ff813e017c49580a109fe19ec13f44ff818609e413e81e309921d34195427983c609e4747802f241909e6050892b0a060b3c02f8097013e19dc27f827d02120a6413c850598ee141213fc27d039209e42bf85a704fe3aec2258629241a108c1fc83ea89ff078c3a0832a87e310bc1f844b9933e0ca44ad40b392ba268c1948948805302cc0f18e8703624834014807e816702cc33b809f21421bac3a0873d1ef6017c0f184b909fe025c02f8503059e24ac13e80a1053209e4282c91f0b4d13fe176803103f512e604f88788167078c059832b81c20f32059c0a10a06027c49e805f06fa24ac13e81e301ca3a3c0598671099a12ec3a390a1253a26440e58ebb00ca107c1fe40b3814213fc2c385b70a02132425c832b11b614144be89251346260c33480b28a0b197c2da8931123224fc059893289ff028449e82b3214213fc2328ebb0b6e1402232c4650a0913fe050893d099212e43a688db09fe072c2cd8ebb00ca160420f8dc089ff264c490897b132a0cac4c0865d016713fc05945b791c616dc84648e3932616e449b4205813e081245cc5530a9e35f2448c44120c106d60da92be911736642ab8e188a03239c4b7432b9316261c2da8934840b0424281837d2321017e281837d0212045c8c8805f03c606d41e68743022e24ac08480a106560814211850100c90816084892b040a14060e581e300be06d41e6874b0e92071426480c28657045c63288bd0411017e08b850306fa24ac08480a101c2464402f8c651926082202fc1090a060df40f180e104fa2244072805e85e7222c0cd8129024634d202fc1172322028428e893d0a0201fc179805f230e017429481cb1116162419588e29117066c6d6811b1add0cae45c888b11da0cac0c18b4e927b44247054501927a14046cc811b1ab524f66f88d4b023a3622448cf91022e428433b81090dda1a9c7d445018252048c69642f3822e0bcc280488797d62f0408f8c1a8a570a54095812318c514a620f84210a8d0f061e0852b112214a4443492d9f821f0a470c0370f861554016452b8a5614b4470450383c6140a495c1e305da0dec1804927804e112c95648e9823a333246ec7471d6d22f621193608c9f21ac437832910f916c62d888bd064e) (ReplayFast.packedGroup 6 0x2a5c54a8f9d091e10b423e83d70b221b4427385208097012c5f5812b17ca0e9c11283a700962fac0958be5152e2a5431b8be712f648ac20487a092f718dc5f380171256161c36c8bf30ab610248ab44738b0e11ca3d4c44123dd0e9e08b804b17d604ac5f28bef12f61ea44bf8bf30ab60e9c31e821d055a27e44f988a3036606dc05691b30d5647b21d3cbef152e2a541dc80d9045248ac5f391b3074e1aac24986e492ff087415683bd152e2a548d98a110d5625fc5f1874917ce49941eb847f241d25fe1568a11077a46cc3558a97152a03645f383a708fe0f5c89e497b952e2a54105821117c60364932830d17ce0f5c23f83a68f53012c5f5812b17ca1aec5f986b70a370ab410e8a108097045c4bd8be312fe2fbc06c8be71f3a3b8c7028587080e2fb421e851b17e6397c3ef8eef009617bc35b86bd24562f92025cbef022e012c10987a917c9146e4bd8be301b22f9c7ce842d091e2a5c54a85790a36139427383d692ff10cc54b8a9501c215dc581932f090a0a4c7c086770dae2fb426d8fc517e63adc2aa84d909a6101c24a91510de634045f8497b81c215dc99784851fd625fc5f786d717e625ec00b906317cd25fe54b8a950e922f9c7ce842d22161aa41eb497d861a27524bdc43320320a4c5f28bed041a10f42aa91ee92eb29c45398725149d1ea65f487a917dd25c62bc8b7a8f532a5c54a87a917c603645f3842d1d32120476647a98e922f9c74c848109c6385c5f687a917e525be20785a1149525760d9803e92b70c141ae49598c2a1d423d4c43d0aaa1b868c289068a0b119c28244838ee217143d4800d1cd111d624186e108ea1b424abc23d129b08747a349498baa25161128794927f3f1491f493d8d1a1a2c1fe493b8fbe082c2f8493985820af40bc493785ee0be426b49358be617ec21549339266279c38b89e492671c7c38d89fc926328044f4872513fd0c1e37181b0810b0214183492f86f20dec79f492b846e44f2490c14d14a9247e20c85e683b3137435d81d891c710dc09a8fe311c601fa48ec13b045e1522373c6a90dcd246616582bd03f523ee101826924d91d1e01587468c2715648c745338de63fa430984190b3a14cc24a8b1091df3404796865891db110403491210c55239e7ab87d32276142a471c2331e05237626e82e491b7000489141eb87a607aa46bc54f09ba3e7a45ec21121b2205c41087710ede39a4000890691730004596487b827213a4510866b02f1215e29b823d0de218a2425cfdf0c05211e2ea843708550e9e15680ab227a2864046808907ae07b41d3883586120d723edc1db0d5e07ea3a6c3d711f510ee175820b190210ec6d287db1b3a339422091f71b4a33943a687dd0ee2211c00088351801211e8f08e69047a3dd46dc48358fba1f7c3e48e1107be119c072924500be0bcc42791031b651f6e10582eb19021524742843104aa01fc41f809b1fc91d363a688811b391d362048da488770bac640820b04aa1d3421d91bb0eb301fc942474d84aa49b494281ef00fd10ee21d8305217e02d40a692748877081c211814d00c90bae1758211041a066c21d92648d3f02f460f443b84220bac34f821105d636942c3820d03360c345988b3307ae367400b8c010876176c5a58db888774f241828b31166610ec3a3c0150bbf49b404492728877004c21d430d8bbe0c349e4469f811a10ee41f8c0085d7083410582eb0b2e1a7c21d85d512ce3d0c593802d1cc20c3402f89d519be1d1c8b98765109e2fec8818da28e8f04846d0847d811a11f221dc0171e86161c024825508120f8476e87cb0fc247dc8df843b15ee1d1c046883f0f42336a3a3c58f0b2a259c4ea908f061a0c4c632469f9e8636245918967061a2754046883f17f111f60a882ad08fa02aa32bc84f0fed1246182825285d7082c10692651e86175412a8b1f0406259c1c081cf03a60bac0ed82d70ce202f460f8a52870710a4248904680bf0e0c34f8d2917c2017c69a8211041e3184695874d1a5e195c3ac8d2d19924f3411e82430e8d1d6658b8b15086220fc50f8fe508be0f5a32bc3830d3e34a402f8d3504223184697820f1a561d3458b8b15080e10243ac8d2c80bf0e0c105874b1a5a017c2048d2e80bf3324697869f1a520e0c32b8c61041a34ac105874b1a5a005c2ea91bf0fbe1d9c3e4917307c24ebc02f465792ce403c1c0823d0706082c3a58d2d0baa10dc8508cc90cae34bc2208605081247dc2c387df0fba1f243b88f3307c11e864b3830d201e499450c82ad0b0e27540ed8edd011a3a3c08b80a48eb3396c86884968e9b177c1868fa88e97175421789670b2e460a1c1c3831a5d1abe15e82528cc3009c2d284008bd33e6422743838d3e34a41c18c610cc234d43a48d2d17c217a43b387df22063f9c3578d328bd30e0c5f0869f1a5231843308d350e9234b40288fe70bd11d2620492048cc30e0c6308be1207634b42048017221e10f4330438397c21d24696903b1a6a1d24696843117c20e0c2038e5b092e161c23391031fce34cc69889b70a9e1f7c7af91e487071d24696843117c21a7c58b8b15043e10347f28a1f107e27b433c859108be18e432c8f8b0bb20e0a3a4c4091992110422987df1dde1d2c69a930b0e924f323a5cbe11992102422084530fba1dc43ef87c9047242843a5800120f11d2e01189d68e93)))) (q (q (ReplayFast.packedGroup 6 0x47c3e148d78256235a816c57b224d361e2ba8d86a05734f460490db1b992d6e03b80eb279d1b1e37e86c716b53c6608b81231e322ed2811d0450335407e8cd9152a0271574093913084571b0c1158f12a00b3f9c5e34fd582563dba7e4c211221d3f0621a90e09f4f15546e74f9f802a008412948cd89ba153c46689b68baf175c2c24f818baa1e544254351889a3d3c2ed87b281230bfc60a401f8efa0c342188f5d043e176c7ba91dd1f52093c338801f016a02f4062835101220f5c0e94f7f828e4ea263bcc7722853de6361820f183d3dde2f786b7265d3db6113884a8e8f08bc0a685488923248494282ad0846283450a8fa90e8e12425cec5e1134e428411c818d028204d45ce8b169ec705341b34f59847a050479c4031829a4a14156803101592f8606e92e11fa92e765f08b9c9eab457c5ee4985a5d646c226ac98509a93d1e97b8b169e8b10847ae4f439452482a79dc20f0246252a79cd2a91eb93cce667924319f13cb621890a89e53176c7304e7d89de4cd22dbc91f0b6e4052738ce7117cd247e361891f1cf93c7616a82cf02e23ce2788c42d1eed3b9e2c38ee69dd715842ab8cc29dcf1754772c22526993b662e7905c9d9b39b401d839d05293a9615f93729d370b54167817125c93a6689785188a07161c2814e5f81ca022c09b8f1c8cc71b0c2ae8b770fbe3d5c7778662817f113405f8e5e9d1345ec3e1491d923a04ec03f8e9a9d032f2c8bd8bd09cfb1b0c7a24e71a2f6305a737c4370baa39c2736c39927b1397e22691b91cda10aa474c12911d13976094811d17c939660238ee49c1701f425a4e05889a02fa701c0170812443a236c46d00a1371e31882310d9e45326e0c0e5248536c63ee89b69adf0c14128924a9adb36446d84d4f847a285269ccc651ef134de117805d03ea23f41a88f4a8f9b1f341ee45e989ba17a2319c6331ea934d69c591449a67090c8a74d319e7611523a3cf7524da09443a34d2f861a0f5a696d2911a571f7458d4d2985fe3e9a664c46718fb0394922483b841e1b0c41d4c77909e1f72630c6bf0ab623348f94c1f8b124b3c8fb4be18b9e1a7c326903e92e727b402a89728d3f403c7d2824f23ba19c434f4741a546083c3a04ba38c961afc2ad88cc973b403c4b38fa507023ee4129864d05a2283404c93728f672d4410343a38f660e8a5bdc4dd0a9e142a5bac46313a9212e2ea884a8c4b1a2c3124b65845e479a5aed33918f92d661198e10969f01fc743456b89c615aa599c39b04c92cc60958fc89657192427a4b1f8b864f8a58bc07f1d1923fe03c886a831304b48c8418185d6478a0bfc17f031206140c088fe88b719e422d4b15829e13a45864b1188124b72586c08b021e2c26335902f02f123de38d871f11ed2c16292815f27691fa689087aa867b444c5294339867a0ce445240c38fd23a04061446f88de3ff2337c66f090e0fba4acc9590ead2bee011844b081e0ffa151c3310545133626680a895ef0ef43ab4ae78156130c0524ae58d563ea2570c125042601424c7c68d131d236e22988db06892b5e71f8e491a4236d44398d768c4f076c3134ad5a2f605ca422c12f1fbd1b165f78c3d180221cc5ed466785860b3c1e4428385063ba2151c667054621143624ad19a9e00b2565c13b2731063e0c780c8958b090c23e446f84d2402a160c2c108dd0b9e173867e956b0e044b34971829625c207fc19d01fd1ef611887bc954310dc90142df88220b7a4d6c33513590f8600b83e092df112c4b7474b84421d2a41cc5691071262e1348ce88cdb19b44c546618896198254bc0f5203d1076023841c94fb139487c4a7988462d92531c4332135294e21f935c94232b948024a0181c24b424ffc12924690d260b0805e85d30de417483490791279e1bc89e7079127f61bd934a819702bc06549e98cde0bd2157c2af0399279e136900a93cb0e2c75249df8d5639aa4ebd3bd201d273615f8e8885b706345b642a385b60a8a4e5c34912cd08161028e190ac23662499c1211a9519ce2ae89328b3719cc2cd49c9802e0834816804e8ebf02c4173875f0cfd271e1608eea938313a49d1416782ce3dfa4d2d0c11f11268e28c80a30a3d26760948f6e9337163c2ca859723ae2cd24ccc2b90c0d265e046897c81270a7404989d4932b10f472f499389da27524c8cf431f89263e34384ce8eff00dc106803a810b021421783ec874b0b8c3bf83a4931b0b2c38085a69077125c72d84670b0e3c4428647c184220dc412180011cf90cae19592a08efb08748dd465d8d561bb2238c2ef03990ade32e87c10cfe0adc41d4459803e4a2a066c459019a1df423847238cba1c8c33f498b8e7a0bd24c3c43f251d26162bd8eb684e70bc413983c893070ae42ff479fa3a2014216ec79f05b91ebe32d840485bb0b748ad479f8f5e1e7a014c0d300512606424923c92ff188c0f0862892f710bc2cb8600926711049798454926308340cd4885838e080a3d0c93312611b4634692ca84cf156c133902a88fb3db44db404b80962fa21f3c7db201d0e9e00b890683631b8c0d8438389ce1aa4290404b822e012c02f8ed5024a2f941c183e7074e2f9a1f3cbef264e2f2a1c1c04900f22a5c54a86e307ce2f9c23e848508662f2c02f852109c605cc5f6815f081222120d8c795070606c223ec6e3090a14742649262874f) (ReplayFast.packedGroup 6 0x28bc045866b1dda3d0c842902f13aa4adc3b042a3918622ec45782a311e53a7638b8a748e3f1c7c4614a43865a22ba38fc8f10e3e23d2509c89f264a22924d8c87110fa0cd4435495f806e1c9647988f10e4a230a485c661256123de6e6812b190d1a7600b87ea8197284c4d88a430196242a151c69d054523268af807a918f257c61c48c5919223dc46388c49ae706ec74e81c2947f101425884009287112c30a919e8f43250c6b987a1067e0ccc51f48958896185444a4b0b891602b2450c08b1dda482a04bc09705da228422580230d3e2306346921a91434034154915f20ee07ec0ed900e8b1b15f4040858d118209744504a2f811628ba3a1c39b149d1ba67d3803a812f025c22585cf2372403414c869e812f025c22585cf22be34043748743201a0acc04c91bb10d30e1c8dc831126411d0e8af86e90896173c8dc900d0552196c04391ba8a7f43bc75c853f12fd1ba616382bb03f64a2204bc44b0b9e46e480682990d3e21a42e7844b070e403415482b3053246e48af8d011d7a01ec3a1808d012e19640dc86e9161617f23a1cd01201a0a6422585cf237221a41c382b3145e173c8dd46e9837606e43a186e921fd3af68af88690b9e112c1c3900d056646e468080811d7a022c63288789d7b0a6451791ba90eb3af40164869a01a0a6422585cf23721a7c434900d05520acc14c844b0b9e46e48af8d0101c201ec43a8089011a0b5c32c89270cc225fc37d83c90962070a43ad00d05320aa422585cf23724b42434c5cf0896457c80682990552189c04088688c4f0b0431381fa90d3403415482990896173c8dc91830112022c16b8c650b4a21a443a518385520a6496850ffa59a18a21c3c38b070e18a2806c22103a535ce1bf80368c4f0774313437f9ae60dfc65e4d738256047c6b94eaf8cea3aba75ed269236232b2639cedd07ba32b465790ff18f52d4e6569183195d0c862258320945f41b40874a178812305a507c65b080e19845a9847a935b095413f824b014a2b9c33080de92ef29d4538871f149d0dfe0918c72849b18c412690250e023af2125c013011207b40e682a905ae092c8064321845a4afc1bf81f500f1031616b865b094a41ec06240b9941e02e44d68a17064228ba4afc409185d250e4bb8943066a257a96ac1f325a3196c00a52cf8fbe1f743b3877123c200040268bba86ff18c4126837e941f0e3c50780b8a59731fc76e8d9aa58f155c5fe437fa04a0dfc14352c39fc2005295fc631049a40941bf828aa56343bc32d847aa35f4adc4ea4d6da35e35b2956c55d2439421e8439142a55308cc9474f979f2e2dea953c22725392cae3178b2aa5431024604470982d61c242a24b39886e3c0c59c8060a53b3a142a4812f00fd4a3e09a8f02a517157495352838032101293cd06d20f949d60af8125237949c67e293a2a32b41145fb43c5878a4652937c01923c1225629f84048b1b02042be889487e316341f840858816021242bc4410ee21f5442b91c2a4c7048c427524b823a0564222855324d6468e3c7878d0f0e1dc48d151ffa3fe498291fc11b109d352e3f387930fba057c2ab884f032a352c1cc8d3ca47b047c1f4c3e922e548d62ba8a96a167002c859523380fa485206ac0d505ad4856011909ea41f101c82a4a4192722902901cb61175d47e615f83c69cef083473b4d299a5203f28bac12107d245d28f8d1f922e947be49382d6812308f404851e5841a380a8efc017081213e22dfc59d0b7d3e662a784dd1f3226da8e8c12118ed46d6156814301a646d28dfc2ad0286037c8da50878fbe3d5c843480182462002031c437044e3db409780629edb10dc7b651bd8ab248ca8ddc2211fbe17fa8d8c12318d1239e473878ea35308ec3ca434982be0d228d0c20b041a46828d2d0db1ab1141621986e316fe14142fe51a18f2a00b27b5c577265e2c0c07084850dae3daa155c48b055602a28c8d20723c6365a8c3cd97217a386a407c16b101d46161cf855f0329460e2a88cb4a2df2cb4894805ea2cf05841d151618b0e24aa289caf900fe144a397c08d011613d2374c6a50e5e1ba2595c6a916561ba28adc02d1d9a4b0c6be4383828a0384216848f221615dc8e58feb07061fc28acc19b20f3038483c4591811a00521fbc6f7188508a612a83f704520ab4187859103a5454e0258121110d4546109821105294526090804aa277457c616513581c2490a899cfdb010d430609581212181449e15681430149449686d8d4a8cdb0394982932f028a19b40de4df3882212246f9512186121ad2281c21100a21dac73a876d1dfe140c115511582960ea40de50a3a01e259c11090a3039d444e2c390dca08f165482350d3890a434a25ac4b501ca41e403e45d78b22175a187c30f20924622704c127024a38223cfc20d024a1e7a884c5772269441606e9242a1ef0834868c58724ca066a860cd3d24860a5285fc31301252dfe2198b7ea16f25343e1509b89d204e45848a20941b0ab42ed821d27921df450a8a0d060a47743388fdb0bbe410e05a9042a12f0c3493293e70029162e2c5846b07b9423e82487050cbd42368338c629db310cc3178ed8a117045c0a1850b0d7e066a843c54f265141e624492d68a07140c971505d8d9e0d9a34fc2210d3d413626f92d4920b241401a890ca06f31647f38c54a00b32ec8028caaa063)) (q (ReplayFast.packedGroup 6 0x46ba178c4a101450b061a7896683bb112c330893d040907562258407127a283a062c4a50f5d028e04b8237018a408405181d5058e112c2e7907d0cf60ab40e682f103b907560518097018a340422585cf04aa18c46e38ff9149209fc8dc859506b60d6419686588147028c04b8237018a40842be832701c246cc89386b30e5d028e062915f05f6025c11b90210b9e07548af8097046e031481082fb0582112c2e7832706a61b3c2fa84f527b6118c22e85a5134e00ec15680a30152050c747858d06cf35b49c78da886a7457c04b8513012e08dc062915f05f60b0419390210b2e231c2c3807b055a0d9c1af811702861acc3d3817309ea11841e092cb1c82392c6618ec31c5d0c9e062907c85f7025c2e78e60858f08dc15d82c703f62862160d15f012e08dc06290210b9e0b040eac6050dbe1b3c0ea907d09ea118449383271d1e073a160d15f012e08dc06290210896173c16085f520fa0bec9ed433b8ab215446d042fb8bea08dc289899900f61c7c38786211232095c17c88e485830b048af8097046e0314810907d134e0ab41b3835f02861acc3d3808109ea1cbc17d88c508ba133217dc8d311961c9c45f42c1a2be025c11b80c52042112c203893d06761b3c4b089d520fa118422e840705820bec268433b8896101c49e859522be025c11b80c520424534176907d134e0ab41b3835f02861acc3d3808113aa1cbc462845d16ae3b3a19cc5611b2215546d542c1880e133a0eaceb70d2e07520eec919058207ec0ee81db0c590be617c85510ab6376217ccde10aaa375a12bc8971146095c45541e383c6155c940424b84962392141c8f111ea1c5c479424d94ea29cc38d8a4e849723d438c88f2840b196c7c782d6818b025c1418097046e03142fd913c818b112c2e78097046e457c4b0833b086e025c062814322be020411b8961085e092c20385ff0b2a161c08b8421055a340422585cf06be0c8448c862705f20934233833907ca0814472424d8896173c8dc830d11dd081612682051dba31cc7758b5c849b35b46398e208497025c11b844b0b9e03140a1824b12c2093419dc9351431093604b80c50286108412682370bfe092c4b086610b2a0ab4680844b0b9e0d7c19089190c4e3bec747833b0026023404d83ff08023aac8d6874f0af90cee2ca84371a02112c2e780150b5e0ce43ab87a70c460fec49b43398afa1d3c23c8eaa864349b404b424b8896173c8dc8437046e0954190827f04964b5450c40c5812e0314141c5f724c9031604b8237055a0a0c1b28421049a340422585cf0bfe03142ca897f1dda02347554283812e0ab411b85fb03a5031622585cf2372025c156823723b60d9c75e8097046e0ab41b3836506f2476c4d6824b076605cc062424d855a112c0458137269219ac7768ae723a646dc49e890b200224e204bcd010896025c21b823920fa0934011939b11820a0c2758e0513aa196415981d28507025c1268e8d00e24e6c21b907d0472428422585cf251e2d440b98339067645348e689430506103c22580231182292c3308f310c320e3486280bc8677112c354831c867308e421b85cf15422cac300432788c21174269424d8b9e025c11c843720fa4284126812f16a23ea2126c0971d1a01fc1938595012e10dc680844b0b9e09543188a4904fe46e435486591d8a023419c82a9002a093432d43398b2a10dc2258a490d52095413f8d010b9e18c48dc8659011a005422585cf0c6246e411c8e8d004a07340f682690e024092193c097086e08e422585cf15421804354862f1cd6403218ec44b004623049cd801516ea41f205ec44b0046230401f847b017a49ca17bc3c71ee22d5212ec5951a02173c05f4097812e027e225802311823c2c34f4097813e18bc8af80970cce0972148c5b10c9d025e04b809f0bea18bc464825d0d0e1a244628ac684bb025c04f85f70bf20bb42ca8d010b9e49e43d9907c81472b9c05286611d1e073204fc25d0442173c225915f013e258449a80a3013302640e640a38442457c4b0809f0b9e112c4fe91b92586457c2e7844b013e08844b08ebc813f2324110825d22be258417b80a30132027c154844b0b9e46e404b85951a02005432d8291070e21a41fc83fb02aa13540e042f78442457c4b0844b0b9e46e404b87c70442232417b8a131486230a17bc22122be258446480970b2a112c2e7895f12ce28bc4b08d010896173c0458869201e073431382f905ee1d5c3a780a90c4212f48e042a385460ce4458833f11350a8e436886b067621f212ec2210896173c8dc915f12c20a8c154825d13fa196c00a900f0112477212ec09705460724110915f12c222ec4648fa706a60974437831d06660c9c459431d913a0c7444f486f90de21ac18d88709f4f025c15181c9055208848af89611176232422585cf23723e9c3fd900f12fe0e048ee86710cb602248214fa784ba16c44378871063e21f212ec25d05290a8e110915f12c2112c2e782a31d7b073449ac91905e2189a151c0970442457c4b0844b0b9e46e415187c78bf61f1a196c08d0156117449a42a3812e08848af88c90546257c1978a1310e20cb4436495f852a257c15c825d9186228c12e88968547457c11088c9012e258445d844b0b9e178438a82a3145f1fec80781cd0c461d3c1c082c105f2077245dc44b0b9e46e42ca8d0120da) (q (ReplayFast.packedGroup 6 0x3120d7c03f046e027c95c828b139a01ec5c9825700760a540d7829105d20a8a145c09f077e0eb432d85ff0b2a163c913803f257208dc0e68029002a02742c88099212a19644c286b513ce4d9a0e8c26d201d02e675b82f50b2a17fc11680b91d16074204fc237013e1a1c3448a8516262bcc5d08b9b174e00dc220812b0a9e44c47cc801708ce0c545c2409f8442027a05cc1f30172025434b840f0c8e395c52541f3838e02520d9c7110e160af43228ece8173107c9eb40a591860cc4457409f807e37242ff858f013e025472b919e813f029401f83e70bfe08dc052807b12be16542c78dc9007e06cc392809f070a02e20d9c5ff046e029403d895f007e00ec12b8ab508e2094c4d882d111420dfa05ccecf08ea0afc35740a58bfe16542c78dc9046e00fc1ea81f31cae1a5c0e480c5059a120c5428ead20a60a2c05c88e112ea06b451f81b300260292241c03701720e0483843d5850e091c01f85ff0b1e0a1c408916d13b616542cb92271b9208dc1ea8a85006e231c2388245039a037c7a182a9130a1e8425587ae88e3026496181cc87ab11c4767424b8112449a0d7c1ab035e092a165c77d1d9d08de57c823705a60b3c01f922b04a6403a11bc237244e3724739803f046e37242ff83d505960ea4241900e85970f5411b85ff0b2a163c6e4803f09720b2c2d38ab5093a467c48c449d893a414c8d944b9846e17fc2ca858f1b9200fc3888483093a07246fc449d812a11d603d825708e9120e2c7881104a60c3415f89d5093e1eba23ac03b150a0be476788e5057e12cc263859287ab0ee49aa82370bfe163c6e4803f018a0f54408830d13aa127c92787ae818b07cc72b80c503d9118e2b7849c88c32394478871d11e9117627b92ac88b7137c92544018baa46ea1fdc04922a50fe631a86c687cb088442543cb88663e021a8d0a906a106c69d281b0878f382491243398e2a0ce21e0c6891d5d0eee22484b880c7258c03143b381ca37ca1b3c68d08b50d9621487b286bf01cc69b4359882219ba1a9c58f0a750d3e2218532867710cc83442b785c60ada196c045090502160428de6864f1a1441741b182a206c214ec29d0bbd0c9620493cc864300fc9cb431d887e495216ec03f21110a2638a828885ab0c9416e42bb842e23ea13cc0450ac509765908db683ab04ac3f5419f9256259c4ef900c822b01f447240bf92ce0ba40e6409f9d6e0bd405c403f813e00fa051c40f2469025e8f18051023e358a01fc03f159e00fc2e78097017e045405182bb058a0bb44a283c6814700fc21981d5007e025c05f81150896173c1e682370f2a028c161819f2391028e2e78115079a028c77241158866112c2e78631045a0eec7fc91b913fa2d1c2ca8115079502fe2f08279007e10cc05f81d58c5e3b6436b899a817f00fc0ea825d138202fc05141d5a2be025c01f8d010b9e3b943718eb30b2a0204938844b05860b3c343868911820754462801916762e9c5cd8e131625025e04b825d844200fc4e085cf1dca02fc2198d010896180430282ed20d102fe16780be822b340415d9270812f08842ca803f1a02025c16782c524e1025e04b8595007e270468080bf13224e8c01f40bf8c9a3ee44b340a38b2a34049384097807e27042198d0107761b8c7598115012e0ea41da807b029615dc0ee932308ea130c16a857e812f00fc08a814b1d661b8c1dd82370b2a27042198d010896273c04b82cf06123f1487c89d4812f15dc0a586e308662bd428f8fc505aa24f4261817b00f6070201fc097007e24aa04ac023081e1e0201fc0a3017e00fc22580231182173c9cd832c807f00fc05180bf012e08dc810844b0b9e15f412e832103ea07240fb83cf06f227f42fa83650b2a008c00a809501364db217ec36706720cec9878da285f70d249b18cde858f0b046858d9b02b23572160c34919ba056c66742a58896008c460840f0cc2294212ec097017e028c190825d046e0b1a12ec6cf063900fe04b80bf0896028c12e803f08960ea416082ed054a07bc178c0231182103c10242c1846e173c1608602854b08dc4e581cc807f025c11b844b0146008c46082a5081e400c075847b035a00fc252849f263e0724939883513a90b1e0e4835f20fa1acc18e42a5812e02fc11b9021014616542258023118208dc680840f01d64db423d82ad02860c0482e845a84bb07dc85a80e983ee0a941da80e905f907ee5388e9d14e502fe0518097017e008c78585fb0842112c46085cf081e1984102847b093e27543839120817f025c3be80a3812e24ac0fd915f0146025c11b844b05e2408416380bf04ba0d3c2b88739079e0b3c1be84a1064e152a05fc0970146457c1788513058e01ec11b90210b2a165c0fd8d010b9e0d3c76780bf0bea0bec203857120fa14e419388c516762bcc5cd8b851d862e8217dc5cf012e028c8af82f1058e112c49e832c85e3457c04b844b0b9e17dc8dc82c701464adc4be41fba2be028c04b82371a02173c17882fb0c02181417686df0d9e4a4c1a9865905a607ec791435389d63fda17dc2fb01460bc4858809722be0b1c74d85cf06590bee04b82f122be028c163834f04ba0bec16981fb24d90bee193880f05f50d3e2e782c3065b3fdc193c4eb13250bee225865b0942150c44a854085e3025c495809722be0b1c0518f370842112c17885410e0a) (ReplayFast.packedGroup 6 0xf942c786cd072721dc32c431f8e2a15f417e803f1b4e1bcc15f8a750e22414c421916d146629cc18f8515005906161e6839281f706147c880fa83d30f1c18140fb81f607a40c282550aaa0a2c38a84b38afa08ee4d3830283d307a4379828b030a03ec2aa8715007e08ec2be930109660e6c66d824317ee103c4b5834f8fca1f7441487d5069d12ce12a83cd086e0e4e52d82270ca508ee21b8715057e29d4503839b0ca6090c11d8cda83d30a2c0c280fb007e2cdc21b82550aaa03dc38a81e902a60f346c9839b149e0c1e2ea82272142145c30141e9807e095438a857d134e0f343a18d92830b0a2c07d8255030a00fc0f4839f0aaa1c5401f811500fa230c4e383cd25721ccc371828311ea2234259853111bd07a612a843d0aaa1c5403e81e908aa1f7c3b381811906313c379824311ea45b445541e998f233746cf82eb04862a644b5418581f609542aa828b0e2a15f408a40fb851607a407d8307116e1c5401f8c9118ea1bcc0c28c7518a201f4261430781f62d6418380fb03d20a2c1c941858aaa1c540c2439384361c5401f83930866194c37984d4872710f42aa8c8318be1154703815f0fce00643c98393193e46f408d808718e10e4e57781b0860f03ec0f4855505161c5401f83930de612e42628c8682a746a40a9823b225e0c1a262cd7b007e33ac0af9301079a3b3418189b323d6127225cc03f051607a407d839316b21bcc2aa871518aa31e40af8949192a0e7415f84ab893a4ae48f589b2893b26fc5208a5a878f10cc2da439399562d646e940fb83d20a2c38a803f0afa03ea181c3cd1d9a293a0c2ca75057e1c4482992b90e16210c1ce8393071628cc34c8975030a26ea07dc5550e2a12ac07d418582b6061418189130f6212ec26287f314da201c53540fb887a155407d8de5192233d46c2815f08aa1f9c4d3879313fe0a5207dc4eb0aaa218c07d90f3078e127207dc43d0aaa11543ee87710fbe3d5c43188611976317c25c8673203e057c8e1823118e2170c07d44eb990643cc60144b99976267464f449d897243cc65d8c5f193e057c094849d13fd12e621e855518422f1c61f8bdd073a04a421b823309ba01140af88e703290f1e4d38bc6836308c40d841e9878e0a2c0f484b90de610cc024843d0aaa1c5401f84550fbe1d9c8f1820b0ca6135647a8079081e102453444cd8462005c22a91310fbe045c3e484cc89730a2c1e381e90de601242aa8715007e12e46758d7b00fa0454261c15f26fd12e63798433087a15541458715129212e422a87dd0fce1f543c984c319f204948de815714420b1a261d18f24ea449460b44b9809210f401f8d8919ba2c8c22a87dd032e017c116865311ea01e48418967217e20fa0f4c43d0aaa00fc25c801703d233d45a68d8522621ea4092820b03620a520f4c017087a155401f84c308aa44c43ef8117024a04643b387c923c6082c2668d5521b607a2266d21f1cce0c1a261c01719ce1ea410584092226355a25cc43d1b3e343c5c084551c0e057c5668001024a1ea46fb820b036107a65ee8c2124ea04940f443c78aaa0a2c38a803f0afa0f1c255c6f307c329d495c8843036706cc4ba43c7851610f42aa803f0956005c1f083c722610f8620489950fbe1f248b083e0895710f46cf8d0f1c4e26dc0af8127159912763fc8f6e8907005c94f8b4a88eb04848984471a0a6259a1f3c1211ab10f5621983e4867f48442708d6486670cfc199872a877f365449543ad82562332198d1611aad0a2e38a833105162e2c014428ba5ee0cc41d6828b077e0f9c38a83d504862524016839b059a2b6c01442cd841a0b32230c71122da14521f9c161231e20243bc93d287cf0efc14583310e2a0f240168029170e39dc56d43d595fe00a21e4cf6100510efe38a85e105b600a2145c71505150eb61988715007e2e54014437f886e089c2ea8e6f0c0630543558ec486631c542f082f5831a00a2166ce7b23c50afe53a92b9149d0a8e0db8a3c8523379484c91751a8d0a2e13f802884b715440eac6bf03a9067e4ec8bb481870d6417a4029805210dc8508af9025e0f92049c97701261ca43908a82812725dc52d871d14ad00a6061803f0052259c110900f0d560e046ea825305a20b4c15f819f21ba0f2c0499372833f259c355819f24da3b1212bc1450aee2c0c07082a91ae506960989374820f005c61240c3845a095c86e802904ae418c08386e3086608b401f85870be6259c8078245048e45041f2825b085604cc51480c3077e0b5c5c28af317362ec400b8b4a818704cc8a08a29048e276c0618ac703d9041e01482570dc610cc116803f1086403c1f2825b020e09b423081a51441041e21983e522821754215900f12ce00fc38f82690187030c09983f30aee038400a81070379096e763860684af08b4014825712ce1aac7358ec503a5095e014896713b2403c12385d5238e0aec0708b68846f156c2aa8e22835f225c461825b115500a60148433018b175411086028173403c04fcab51ba900a6014843704722cd2014c221005200fc11b809f1b9217fc8048077139a41448cf4029844200fc11b809f01723724062893d080e06bc4eb864d244e00fc95c81cd0052259c8ae81bf04820694233846115e62e845cd8ba711ae00da0d7c2c3059e07441e440c58bfe163c6e4809f046e00fc0d78e8b075a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32bc095899f035a23ca057cdd91c7a1f0c10786c313f2087c6ec8e3d0f8632bc361812b133e29cc0be88f30356069c0ce8a59122e26f41ca80af0ac908ee71e8e350f861b0c6ec8da30252267c1cc8a59041e27e411d805511e508ee5c68b8b02aa12240458087186624bc5ab8fda83d3146c0f441fb81ba449a0f4ce3d003f376400f8caf0422074603e81b3843a228a00fc80b171a2e2c00f418582b226a207dce351bb2061407d802c830b38f470d85890d86083c4fc8a7b038e2ea4619417f846a289461940fb9c7e03166198b8d17162832061c71501f6031437880c303f5054e54281b7050503ee38a83e0818b1c540d9824c8067419438a828b018a00cc0bf815301f6368c17e84b282a7054c0198715051605fc0c2856103a207a20c2c15302fe00cc14587150afa158438a823a82a705fc019828b030a03ee07d81531ed9074621b8306830b00cc14580c51b021c5417e857d030a1f0c1e68742830b269c0bfc033018a0a2c38a817f1b4632bc6ec839f030a17544a491a1079a08844f14185818a05fc657828b1b4600cc6ec839f007e38fc70d871505fa15f471a8303057e293c09391930dea26243b5835b06ae0d343c88a73143a28cc16a819882ff00cc145871502fe06141e68ecd00fa230a0d8c12504d906164a4828b00661c542be817f0ac204520bfc28b0066031401f8c7f1b6a36046cd82eb087e380a019c03316b200cc21980c5051605fc6d18caf030a1f0c1ce81b103a21534242921683a30b3c70d41b1830a0f54019417f806603140bf81d103621f0c1618125011620fc5e142c3818a074401f803302fe06c43e182c30ac20e7416d8a530fce1e4c960819485b71f0c66082cf802e0494026831f0ed50b0e1ce8561194e38b452987e70f2611820d8c25504fe1b8c1189219243e2dfc0d88dc90ba617441b3868b16d60ff20e8c17f00660314145803f18fe36d46cd818b022e022c85c8bfe8363095413f823105b505fe019825504fe0314145803f02fe15840c287c3073a06c40e882c3024a046c63642c38f860e741368c6d18b60a1e2b081591f5a294a136c017067907466608d7713c21dac3c8923702b234820d8c39d0ac2329c7168a530fce1e4c1639236830b2524019417f98fe36d46cd8b2f00be10fc0bf854d030a1f0c08f818ba7be45ca0c2c4330dc608c490c92271d3105fe00b84cd206244c2019c0c505161c5417e857d006643cc0bf8715134e1f0c878839d149e09b41bf417f851603145ff403382fe0a2c38a857d05fa031401987c3073a293c0e888e480670a2c38a82fd0afa00cc0bf8231026e262438a857d05fa23940c2826d12d10616527818b2402244a0bfc28b0e2a15f417e80c51b46366c4728079081e04362048a5e80670a2c38a857d05fa0314019892d02aa2622019c03f0516031408687150afa0bf40198e1b1c6a32bc9088127002e05fc38a803f257208c44c4835b0bfe27a40fd417f807e08c41438127149e1c6c3f5403382fe06140198cb718da19cc62d4033802e0cf40938032830b388c6ae86731a1505fe7168cc11c92005c89487670fbe2c42086c71505fa31fc6da8da31b56366c02f8017087e11d2062c10d116e03120a9c227027a3c0a07dc6e3272a054c343871505860b3c34483cf1509031607d828b018a04340bf818503620d2c4a487151d9a0f343798433007e296c356870b108617f4322865123ad0d2e0d886f308661c5401f865312920f347668a5a836300fc0d88cb2863f1e4423041b1807e37740d88d6b073e2e5c5ca8559063e082c8f1876b0f220d2c0168461a58248da1a5cb7f225e141218fc39f0e2a0b6c01683cd041a278a16dc4330dc62dfc09f87950bfe29f433c909483633eec76089e0830b05fc0868433018a03ec1458715007e178416d8e1f16de372c379839f0362054c0c241b19b960e7c70f871508861bcc65192bb010246942ac8fbb09c2056c55f878c82ff04345ac803f01f60314086817f0516252401681b10de60e742ac8715057e0c7c10d8433007e194c960849c863f00fc4a4802d03621bcc38a84cb05f605cc10d84330ca624a428b8b3483630e742ac8cb3024a45cc3b58791246e055c0ad8a211ad505fe06280fb0e2a0a2c086803f1c3e1bcc0bf802d073a06c4683815f095506c607d80c50e2a1564086803f1c3e1bcc0bf802d073a0afa0bfcb6f03610436062855905161c542be810d0606031407d810d05161c542be817f0e2a00fc016839d0ab212e4879803f186d05fe0bf80c501f60434016839d05161c542be8559007e12e42ac803f1c7232cc26e81290d7e1a720bfc0c501f60434016828b0e2a15f401f84c302fe43cc612417f9c3204a46518f6f0ffe1e4c93a8d06821b03ec062828b0e2a15f4238803f09860434379855908c229d2086c559007e38e46ee84dd134e32cc093831f23261adc3b587911f7646145948d6b02ae031c09b808b269205fc086834b244d130e2ac87151b96387c1cf84b98de60afa238c28b0e2a15f4062855901f600fc11882870de638e470f8471134e32ca238c6f30ab2049c4c48d171fe604dc6b542878e2a0afc53a838f108645b44ba8983050d0f1e8bd82fa863f005c48140c581f60a2c38a803f1b4e1bcc18f80c512920f348ad847114b5031614580fb063e252410d8433164e2c9486e80c50b2a) (ReplayFast.packedGroup 6 0x1b2c54b40af977e0844057422b825608aa1d5c12b07550ede96b802c87572774598439f8af21b6c57b40bd89120d9c0758411003e0fac77e841f00464e6c80480951e4e24f41ff828f093e41e41d981c7017a0f5c01681ad033a1c1c10789f3135214b44fd4367873e202c1b3439f80b60d9a1bfc15f24710dce89b82fb02e626a21b3c01f06ce2efc2448ff50422102c1f5841f17f630c45ea8581240d0d9e2448373081a008c7f283ef083e0ffc24f836715ba2b6c1078d2f00590dce244821106cf01f41adc40d07de40440e388a286af171442a837285fb0bf447243078416083c8f3802c81371c04784401f803e026c6f4830719e2303c6e79327191a0d5c4268d8086af110420485891aae114c00087dd00461dc488e80871a850c1e04d803b181e37a402d827f191a382c1838ff51bc10c1e04a81f703de06141ab8dea8307087c42c409b8306310c04d8183003e0c1c6148bd9064a08f41218f7518890c1e04d8183060e007a04dc09b0306310a04dc18301360d6c7bf87c30862087c7ae929d022e052461d9223081620ea1adc18300f62f0c10888a308163fd461d821d06571f0c18fc12b223e1db43b58eff1cea08ae9718f1b045507a678990790f8506662ec86b88307026c4268199003e060c65f8e2b0812005c68f84f9088234ec8688d568307066400f809b081e02540f381f70306329c62d858908120c94530823d048622142ed8cc08307103c3a48b731c5e342c3e08e2d0896176c4b781dd0306292a0ccc09b1756007c04d81e91ca62e3c65f809503de07dc0f38fe71c8e347c0c28e510332429c105821d146a04ac3e141e986b602540f781f71fce4e6c0f48ae3198632dc0c28cc10332429c105821d06561b0c3e141e983de07dc0f38fe70f820d9c72481e9063d0d9e9cd8fe7082206140ee8e4b04a207a485b435b98b6348c04a81ef03ee3f9c68c8b07030a34841abc5c51e260c7e3e1821d0507429c0ccc4270b063c9a0c2c4110896176c4b781dd1e4e060e4c68f088137061400f82831ca6310c6d9809b1c56102468f81991c8e3acc3e18399081e15d451e8a5f1f6e060c4dc820b02b244dc6ba42db82b249820ccc0230ce6021c6ba409b88623f9404d84811c8d026e68f844108623f9450f80230aba19cc5bb8d750fce17b43c987c3073204a40cc80c71bea071c00a809b0a910a0e0c2801f063e0d5c141807f1d0e30a420488cf05b6115c47287df0992131c2588c3b0f92219447888df0b161d7a1abcd9b0587338c192823d04863dd46da4283830a0c7c00f828305b60b0c75987c307320d5c204840f0307233c51e89731f6e060c4dc4357843e44dc1a5c173058e26a216dc55d1c463464192823d04863dd416d428386960b0c75987c305060e642ba8e2f079a10242078a3c86970d2c2c4840908ae1f7c3e483dd08ce103c10f89ed041e0d563e1834d80622ea21a5cd0b067b388c4488d0b1c463a243398d5c863f22040c2c01f030a36cc65f831f1c56102400b8d1f0882355c3cf90d0863f06147058c42830b007c0c29233060f2f0c3a48c2885ab102403e840f119d06ce20786db01460edc1d581dc830b007c0c28bc304222ffc2058bd90882217c7718c3a830b007c7f382d500fa40440f3818518fe316c65b933120c2157433987c3022a31b480184271cc1061610881850f8236d40d98e4882eb05d410042db9b6a157472442d5803e3f9c011841101ee1984225847b127a127c03e903521ae400c25d84af022a3f9477e82fd08460f5c37d89fd0ea90b3e2338e170335027610f845f0916027440f90a71e950b0e105820f23ce1f0a15fc24325d90a0e10f89f2849b15d482f41b384220614220885e830b34646908ce318b610fc42f40ff8b8a090c22388bd0f8216ac307401f9bb2390471e801f030a386c2c48d13036630cc7498da31d6603fc3e18e3f041e0e6486c8243103103fe6898e3d1bb2368c75987c3041e176c21a821f1eba3ea407f80608367344c71e85891bb22e345c58caf002e08443ad88bd01f6241c2038e3f0d6e1db46198eff0f3615d422580230146198423d8e79071e12942e182651e1e3da42dc807d0e6a23c20c2c185003d069e2bc8ede830b3f9c61940ffa26e03fc0c28d6682ff112c2888f4e815f01ec0d9405d842206ca00fcdd91c7a38d400f805d1c360f4c2c48d13008a111c45e8caf015e1f0c95192bd102e136c90887712256055c9e940af9c7a386c6ec85891a2622f4657844707a617140bf8da322f6359c0ac8e590ee64f4a02ec0af00ba38f471a87c31b7a32bc21881a70d4e2b9202ece3d06320172057ce351bb238f405783190f861b0c107821f13f108ee9e980c58ef209e2057ce3d0b8a38d4657805d1e261f0a02eccaf1bb2344c3e088bd03ce306200fce3d1c6a376471f80af0d6e007c70d8589018a30cc3e192e310361f2c40e87b701f632bc11d8da301ba0504038805d19fe2f8420392668477083c1cc81291f620d0a07dc01704224a34483401f815e38fc71a8dd91c7a007c71a8b8d171603ec71e87c3186607a6095850281f703ec65741a78dda3a7c7fd40fb88623dec2ed8fa9043e197435586490cf9007e6ec801f1efe32bc10885db043a4f2473083551ace04844a340af9c7e03ec6ec8e3d1c8207a43e1820f1c6a1b0c4fc823b015e087c71e87c30d86)) (q (ReplayFast.packedGroup 6 0x387a0bac317041e1b0c4fb83c713f1041e2ed8a27043e3b4c42289f8813b026c00f809d1a2211144268da102be041c0168b89273645ec19f80c50971041e6d08d11041e0e6451c821f107e08f40ba89a8813b026c00f884d041200b415b8209005a13749cd83d3020e031404e44bf88ce0d32062c3d3018902769cd877d081e12ec41f8b97013a0d3225dcf7504a20772083c4dd020e09e48bd877905f64f4a104c20f0d8612ec66f8209129d12ee1bf858925c6205c931883f0116017a062c0c50f5512e65068e38895f1dcc03644ab8b1223ac47983c79ef6166a15bccdf22f60f1c0b98cd1053b04740a68922841304a41cc92390ffa055c17d87b906860bfc91d41079b4e2c9c506409b8412026c14e8107056e316416a849d881e02542c48409064a298411e8243110a176c65d42b7853a026c083801f056e0b521dbc409119d0ade15b820b076e103c04a81ef0903429c213858314950ede207844b136e1f943ae854f0046292c2ce8589081216f44678a5f03ce257215bc17d136e1f943ae879b0fbe3bbc21e840f01d602540f382650b12102460f92e3121a0adc2e0420981361d24083409b853a041c00f80bd0136042e65289b70fba13742a78023087a31541968cab0896176c42b8161010e319a04dc29d020e007c05e84390046042c71482091a122dc4207809503ce07dc3e08e270896176c04d81dc841310f46cc888b136a1b843ef80050f0e1be40438d5a82170844021843d0a9e13744db86e10fbe001c1b887672096170c88f8051024248cc0858df7220a3582085c44b23720edc54c823d0c5220fc104894d1e9e042c3fd43b795fa283467c429d820e007c14e807b0e922f044db87df0f920d5c20491cf17662d845db43578a9e23942bd8bc8853b041c05e801f177a01ec10888a3184e26dc3ef8767223e087460b41d186ae0cb2083c107004602f400f81d1053a01f484f429d876e32d456e8c57195a162441f808b0902205c971802d02860ab41de821d12b60a72240cc69195a13742228add15b60cb44278cb3141a21d21dbc0230422478c3b68eff076e38ec5c48b87102a1624985840701f638e4330847b0d6e12ba1dbc0dd0422478c3b68eff0b1206d49718467076d074621c8ca31c3208442408d9723221dac73a894f03a200b2240cca30422008c68384810eca014409080871ab112066518445107e13745b68b6f065a4dbc70f8d590896023c7a7810b1e7e09441ead27301290f0e225920e820f02f46188bbf020e241c3b68eff015e00b49718589184902f644080bc8783102c24b8e5b0cf211dc2ec84311f162d7c1eb40bd9fea02f20c2c54f0aae36b2068c4671f3102f605e923307a902f61ea80bd01a22e3c00f8185197226dc3ee87710a9e317420683c10336498c63743c1998e15ec075891315d60c5c1de83cf149e331475393d2830b12747278185087a11543ef876720f2066c10684aa830b346c04a81e720f2066c10681851c9a120451a418581d615342068023089611ec4b781851e4e127c1e18695235a0f0454b43cf804611ec4b7849f079d12762a7843d08aa1f7c3b3911f22b10f5605e80d107aa007c21e849d033630f422a87df0ece447c5e244af894a4e7a24ec3d501a2007c03d849d00f612248c48173111a0d245ed449d989615ec47243d5817a034400f854f18790dc60018007203d0d6e1a4817311190d5e308852f27a5034644080d1081a008c1ad8357017a007c8648ff500fa12741ea811486b708441ab80d10046103403e90c920220d6c45181c7095e12cc50f4357803e02f4068835706e112ce20f83fe86e3103404a81ef03ee0dc4259820b041e061c14185db030a07741038305006d12ce21e84550fca1e6c04a81f703ce3f9c1ec825f09662b7c65e90370486061480244b3887a11543f2879b012a079c12f823d0962119c2408f9889633f9477e842311090dc604a81f703de3f9c21e854f15be32f41b8820b030a0a0a1b8c3d9206e01147f38adf012a079c0c28cbb0b8a0dc4121800d04be37ec3cc85270fa50d5e108843d06ae11543ef876709570144240c11707650d5e2a6809503de07dc9cd903905be122420f83591dfa3c9c34b818520a1034605e801f01a212045e4808110a621545db8557136a23943ef87dd0aea2f0426e835723362f1c2e18bb30896057c42b449d8aae2d72240c01f017a0344040885310aa102c108843d1dc611d422a87df0ece014476a848117fa4e4c99d44818ece084421e919b10be447c2e18e6117ed11d62a792c681a303445e480bd01a2007c21e8ff52442310422a87df0ece41e488f803688e319ac7a140d1803e034405e44619f2e450a22fc21d13e5034603d857b02fa0f64472854f01c2122443288d901a21fb43c180c8817b02f422f805b1015117e70780bc87fb15e40a583bd073e420470b43c187821d520d3c3c109b102f605e83fd017a007c0d38da51c6e154c61a8023081a01f486488e507ab12fc801841f1fc9069e05e8e4507aa38dc5c88b8f034d0ff67f38c3487ab02f41ea801e87c304ac090819b220a35a21eacc3519622e3c5c880231a2a021c6b48121109e1d94028820d212e066a1b3c431043e3d3c94e8364817b0d9c70780bc8457207c85340bd9fea02f41b39079005a083c5df8c31025601443b58e750eda3bfc205822a879f) (ReplayFast.packedGroup 6 0xec475c417980064c1c00180bb21d104fe0009066817715e407d40a581d615dc0998fcf24823b2c13a87ac806b000c00f80351a2a02946d2813f02f235a45a78eb3017600b408d87310106053c85c4179962a04fe68a8da5196201f47f98d69027e00b40bc8c34827f13a409f81f1144105e600b815f088a08341cc89c9024a013c00c876b0f2206440639006814b00d4001801f1c8a407468a83d31962005c0528d6901da08340cd81118db6146a076c161088a013c3b28771032e484c036819b0b86353a052cc35026613a45148b91171e28840b283d4806b03b45ea80ed187200d4076807f00063a1c00f803501da01fc0888003006a0294105820f005a441c185924d0db604fc795808f06c60dec0bc40a5803e00d40768bfb02be01fc05241f18cd62e9492140af89d204e458440a5888a2efc8c08eff0b1202bc44688a311d617bc0168fb703960292076c01f000600d407641b39d2a19ac93b817881db03b40d7c307203604f40b982fb1f420dca076c07d01da04e4088c17305f62232076d30700fa436c07640fd88b213a43b086ef0222004c18881fd05ee189493981ae81db05cc17d84cb10cd00d601a8003003e30e4076901d177d03b65ea804900f60ff401680170422013c3b68eff0eca065c2bc814516064cbc24280e11d4203b414c86b70e7a3fac64990cb03760ec48d384d30a7e35aa01ac0031d2600d465a8017120e1db477f82110b123dda01ac003006a16247498c57042215e40da84671c2e03ea01ac0030af23a4c01a8adb01f6052c36d83bd03660c343a987131d9503ee04a814521b62c0c9978485038a324c7ef4035812a15e410880fb006a27cc0e3858914dd00d60be84f70ace20344098837006903ee70b84670b1206d201ac21103ce005c483876d0f36097c11f82650eba3bfc3e0802d072a162473c80fb0b8e1c8c2cf85ba800702f400f8003006a30ac70e8d0d1c4a153c21e84dd03e236740af81c31c62112c22a87dd01fa35420f8ce250a9e10f44268ca908aa1f749b78892806b000c00f80351a3638dc61e844103e206146d6815f0386393420491f70fba1dc4036823d129a3dd40cd879f197107c6220884d1972005c701840902eb43dc6ab40358006007c01a817503e201fc2a78c0108120edc4728ec30d8a132425e9245178907c60ba801f006a000c207802307a610241db885d17523cc403e901f0b8607c410f90a683e3103c5c784ba83871fa44b54175803e00d40018175189615ec2a7843d02fa10248fb810d0fbe1f242c580e1122603243bd87830fde20f41738a71098212dc5358a6d08d202c424c4175909a007c01a80030a9e10f4075840f201202540f3840923ee043448287df0af606dc0d18767198e28f44dc809ba23e3a9a01ac003003e3454222809b1b4a154c0af8175017601b43ba8791100a288c1bb819b092a4a1403f814d14aa107c942802307fe00d4928417580fa485461a409b8006026c4268c3481773eac1218e42813b03ac2bd80ed0376070c1d88fdb1e7a005405d92728137007c0018cb11a2a30d41f091730eca4dbc84c8d68800702f400f809b013a000c0ba81f11b3226d43ee8771087a34243d5815f1c4e3eac03641f1843e309c0388a251146083c6f841758006027405e809b003e0adc0ba807f03e105d64db87df0f0e10f441f808302ea33748308cf922f60b061638953199d05d601189b70fba13742a7843d02ea176c2258857010e0b0215bc01f013a000c04d82b7003e02f410f89b70fba1dc42a7833f001a215442c8863036e216c12c91e117a50cfe5e9821f136e1f743b884dd05ca170c101823d08fa478400c801501162f9a15bc07103e3215415b4175865a367c83086731bee45ec6b040fd8b86215a001c09d003e026c0ba833f00060f1c5eb400387a610f41e38ce10aae26d441f840912ca1f7c3ee808300061e1c3ea808b19a613840ad91ff255e261c0f880fc878f10f44b28325000208f41218e071eea36ba19fc175013a026c4268bd703073d64192417582ea027400f83d30136060c03f82b790a6407c10f8ed31146045c2f288cc830702740ba809b017a0f8c00f843d03063de45e8814714aa108c8bd8fa9060a471c0a38f39061a2954211841f046a038492882ad214e24d405681bd25a615ec8f6418387a626dc3ee84dd0305082611e832482eb027400f809b017a05d44db87dd081e082415b833f081e03dc26e854f07a61df48bd84bb02e6102442e89b92096056c66b433fa0aa107c49042b78412103c07b83d3056e1df48bd84090976017c69a8ce6856f13741e989b70fba0b942e1917b1ee6017c11e847c8413103c21e854f136e3de407b84dd07a61f74104829d043e10247d2885d0976412c681429d887a43aa104c3d319b6060e1928b1f05c905d6038854f11ca289c2bd93cb0955041e37588f2813b02f404e8c25013a30c404e809b003e041c03f817519be3b4c0a68135005a0bec91c4175813a041c03f801f01362fec1bf92850059041e04e8bd5003e026c04e80bd07c6087c26e8aaf0b1205d4016814722f6295479c8be9084608f40b08fd11f521dcc17f83050f0e1ed404180fc813b026c05e801f013a38640838d071c32365c0af837f005a45ec6ac81730539041e683807109ba11140228a27005a083c0c18a27005a1b0c1079139020e))) (q (q (ReplayFast.packedGroup 6 0x35443c990bd02ba01b429b85c9032a00748b28375072d014e00880030076007c0408bab00a63fd4606405380a609fc5d58bcf008a2a7c2a784dd0af603f41e08c12810302040018011015e407460640af803e000c01d80110102014c08a8c0900a64a841e983bd09ba15ec8a187dd028e2f3c172917b044649b4070824b0b86429c05781bc822b0a5495086c30a9e450c84387df08ce3d5c826914717c50206426801080a72134605401180060204008923317710046040801f00a60044001803b022a09345fa81031819045604092328207049c2ab843d10be44c446685e506e10206001803b0af6020400883bd00f60452040c01f00a60044001827f007602040818fe7081a322c62884dd0a9e011456983bd0af60f3c431904b1921040e040827f18a201140118ad3077a15ec20783cf1922171408180559c2e01541cf4103990e0f4c6458409270902060819079010103d60f78282810309fc02183bd087a15ec20780f5079e4bec6e98dcd09ba153c07e405380a6000c04040538006014c605411581c207e2029c003002200ec00f8c8920f2014c081ce17073e008c02ac523083e10944b8405399da11146eb8dcb077a2d1413f857b081e0f3c6ee85c522fa34fc185821d23650046001801f0022015402980d39fea302202ac0531fce015205ec68b080501566438053052a33ac01a84f72055014e0698055017a31d414a8c8b0252014c14a40bd852a02f46bf937915c1034e081827f087a0a5408a8ad31916321c26e86c30a9e115446687df022e14ac7ab850708ce090406988a1105a19aa08ac295017a30346778295017a00d484c8d408207372c64482951bae04ac361915100a21dac73a90c708ce1db477f8c0b1fae3bf2008c003003e00440408103022331d414e8c50810301f490a8c0a80230044001801f0102040c628843d0812259422980010fba04443b8908c82232b4c5084081803e000c01d801118160a546768c89006a34fc09991510af2008c8f1876d1dfe2d1413f8589102a4c2c0da84071bba119c23d851d093e25bc86140118006007c0088055052a040c63a8c8b0252014a02ac2951bae32246be84dd22a2154c1d54011800600ec00f80110102015414a810318a2322c631854f24c61fdc8264103887a4bea05ed151014713742a783aa8103007c001801100f602041ab8c8a81030a5402e8c0c80ab00441ec8439052a09fc02a808119ea33bc6de8c50810301141e9829500aa02042e2901f264e322a040cde51922017636183ac80ab176c2258ff7237213c427980230af603ac207896f08f6198483684a51e1e1a4c75f81a70ead014e36188cc80230f4c14a8dd7191233b426e86c30256005c8a8844500a61d943b5876f0ee21e1473a82790a1a377423391471a7e20040b080f900160bfc7d7806e8007007c05e8003002201547198f911c3a10f4654805d010236742ab89c51abe046451d4081822201766bc819b195201746af811f00a21d944278d0c80bb436c615405580063e4405e80030022015402e8081014503f6431904a812f20a407f40558006025c7598e93086a015400f8011017a03f40b982c7020626d47af87e70f26155c6a58f8919f1040e6c4820f043e26a207ec00324be025e04b9307000503ee93982a4812f025c05e8011000601f4051d09b0145025e05e801100aa000c00f8d7921b603f421e84550fba1dc43ef87870ece20fc04b8c5518ce3f442708161047a090c7a08caa812f03ec2bc8097006d03f62a680fa815f47140bd40a382e60b1c4464055802202f468380bd0022000c00f8055035e365c0af844516da328c03e80a3042246043b288290ee220fc8c380ff00da020c0008e1f047a18fc2ed8f3f129a080c6ac810301f9028e6cb8ca3232e426c6ac4055803e02f400880031c420154088802c80ab3a4c6518b6f006a28446ac4035832e1d9478b4011822a00445ed80110006007c02a82990022015403f8035022a000c00f8c010aae10240574055806a0454008801f000610f480e8c4b00aa2f12008c115006a007c00180111a4e028c6728557087a47dc3f387930302317421a8eb30336063e935925d19a906062048180814710f47498c5d00ab005c0514011803e000c01a8115171e004421e80551b76155c0af81c323ee39543ee844b0ee2470c11e85db1f7e3cfa02ac2d50aea10d402a8f5c815f10f40c08c8102be22340578172830311543ef87c90ece005c0c08e030f3e1a6c0cd40119d2610f40088cc7081247dc00b8e030fbe082c9c3877e8147380c2048274802310f42bc80eb081e402404a81f701460adc20491f7021a1f743b8806927a6006c0088bad121a26e40d0898b147a2814171836d031e08fc73242b782ae19b2051c40f0af203ac368802312de11ec0ee849f0762028a13ac20d059e0d1202ac13d069205cc15b89bb00aa155c21d8274867f155c0e140a38d92028a183cbcd02b62f2a14cc07f05310bee121832485ef079c5d44115822a3e4400142e7869201a215bce93053344041ad42759d2644dc0fec173069226a208ac01f006a01740fe874900062f242ba81150aae2eda0fec03500ba0b520bcc40f012a1624204928713d901760bc807b03fa09d402e8bc884eb07f40bc807b04ae000a0fec17900f6000c0c8cfef0af20514997848501c23a8439e84d30376) (ReplayFast.packedGroup 6 0x1e6c04a81e7166502960d580a519f2029405c81ab1af2007c1cd9103012a079c6858265087a155469840a5817206ac6bc801f0e2a1104052910311c211543ef8767213243a40c88050814b02e422081ab1af2007c38a839b2206103c804809503ce09943cc879b0ece1f948c08f1708aa055c11b8555014a35720d5c0b9003e1c540d5820f22a2314c881840f201223840fcc409064a043412c82a2835705e405c41078e9202e206eccfd220623843d440b981ba01c451380dd0172376c00f8e931bae1aec08340dd8172007c0d58dcb1912376c06e81fb1bae4cbc35b81f883f71aec0fcd29f12d9037606e814300aa2d1454e820b03f62864506808d045506ae00f80b91bb600b435e8c8922a21f3c6e540b9817201c451380b91d2606ac71b801f0e2a00b435f8e930dd607e2083c0710e2a041a0d5c0b900e2289c0d541f980e223ca0d5c0b900e2007c74980ed8e2a00b437592c4817302e468a80b918ae03b40d580eb256906ae05c8c5701da10e4108801f01d6050c02a91050e2a341c6888cd1002e1aec090922d1e1a267c2a885c50dca344c7028d1681db007c01686bd073602e438a90e9081e00b4075801f0e2a1bac41f90291a2204ac0d540b9803e02e470e8cb1002e0f4c8818e3d17222e3c075871521322ea46b481ef01da0834016814300aa098c125830d141a1a5c0bd86e50e16054c04940b9803e440c075871521322ea40fc814300aa0c0413180b915ba32bc5a98c69141a0fcc65940b983ce08443e080b884c7050c07580550aee12149b640b9817201448f183e71c3102e60f3840f2206008c3b687650f3602e4132825f089611ec4b78661071e08f4460849f094a19642ec86290f4e1c1c35289ef06c107e684c801f081e1c5401686bd03f215dc5818eb7260908fe0d588f283f3007c016839b0e2a1bac43a81ab10f223cc0a186ea835f267c0d68a72835713fc4cf41a7956a1c0a0c0c0191cd105ee1da83a905ad05760908a0b000a42ca065c7c92711026e3a48d08803f440c00f4097812e1db2031c4630bb101561588b0a803f004400f807100c500a6220935e803f004481d801f00220154578802880ab007c00885e105ea007c01d80111c420f2402a401f8af6103c008815d003e026c6438c8d0812297c2a78f6b1915026e2078f6b02ba15ec01f840f1752426404d8ca51956329c6338ac518a9026e998809b0196316c2048243013e2812065c10d23ee153c3ee8c5918d61dc4835409b998232ec2a7810c803f0044207801f1ed615ec01f80cb02ba15ec14a809b11ee373c6e6854f1312485484c819d0c3626ea04dc15d0af600fc00b840f01d62ea40f38409013610fc58d8b4b221e0d143f285870416119c3ae904f09b2292c34785be813733d41488dea803f00442bd803f019600442078f6b002205742bd8011007e007c0758ba9242a42640f3817b0322026c68581810f8506460c88df1023e356a0c8c12b1265026e04d8df11a1206061068a348137153c4db891313121f7c0d5819d0ece293c04d89ba82f726bc6878d611c5a389c6b88b78803f00fc84c817b002e007c5a5417b802e35c402687670fbe2e0c8fe8d2082bb15ec01f815d1b96032c6ec840f1ed600b46448dd7025633b484c83e91a7d05762bd803f02ba32bc065840f1ed632cc2218c57048632b40168ba92132079c43a8c6924c6058439887971bf6002c131831b22cd05762bd803f02ba032c2078f6b005a083470f8e1902562ea40f38a351a0d05762bd803f00aa032e1de86d90ea6414c112918c8173345c6b58e3926de38fa04ec0b901290156016820d002e2ea40f3804f0eda1e6c837401f8b0e1002008c0030076004400f8055022a304202ac0551b06378c4408ddb19e6374460890991a8a10244394055982209fc0388b4902820272029c1390365007e0018011182248cc00880030076007c0298ff5191e33cc02a807b032101566e8802300aa0a5484c923d1a8902be0cb8b6280a7007c001801100a6376c6f1827f182200ec2bd854f02fa03ac6fa900919e640e4244909905be107c77e8d450d2a0ecc0f781c902c20bc40ce81ab01960da41d2890080a7376c6798c111bc6374464790991a8a10248e8401180a6220400840538006004402980af02f605746e6417b803e000c0088053015e06040d3817b003e000c0088053015e06040d38115035d07ae24a8afa835f0a7467741a79afe04545fa41819bae05765a78115829e03945d48e11038a3d6a07ed17b1a7902be00f80030022014c057803b01fa0a5408a815d034e33ac703800d0301069e1e9829d19ea0c748bd8cca830313742a78045209619cc959415d82ba30240bdc29d179d0576225843d04fe008c2078afb12de230424f86cb02ba33ac82a93be82bb10f426e84090b12299c42e823503d617944f641158a9e13746bd8cd907a601148258d8517ea153c2078afb0812297c254834c81fb1b0c07e8cd90252233207ec6c30a9e137407e894f1eae245207ec0451af60f4c8258d8517ea35ec207896f08121624533859b14c102be6be8ced088a372c1e98b4116861374040802d01fa12540578ddd15f6302a057cced04f21de43c580ae81fb057c2228377100620243c38779015f20c49644081888a154c26e894f01021fdc2e28d508103057c26e894f02521fdc3ff87710faa)) (q (ReplayFast.packedGroup 6 0x19cc10c855d154a2aa45f38e710252023c61484dd122a2e8c7ab8c2f0102142c61586b7086e175486a408f8432157455584ef0892211c615896b0fbe3d5c777891f0b0e210494d81ed02da023c05a84a683f713746a841f78baa42b2098c131042e29120f7c21b1829071e0e3827f03de2ef20f9c0870b0e07c6918865a83df305c0958bd3088207bc5fc915f185a36f461581f122e107be5e98441182e04ac8af8c2d1b7a30ac0f781f18fbe1f743b38771009a0004839806a83df08b42208aab0c9611548a289b7185e15342038c290c6a038425092b70d2211241fc84d7004e00944ea869505ae25e430e41dd810e210401288a0838f09fc0e2d26d11aa2aac7e192d4836f00c450c4187830e12420dac1f1269106be04e857d05f906b6951824310421e747da41ab9282015c44f40bb8252154c05d419d86f20df487e419189de48ba075c2392142403c04f8ab501323e7a05dc15f134a1eaa04dc54f0bd1025678984190755007e01590650056025400f863908963c9c30c80ea807349cc01c402b8136007c05d801f013600ac04e41758882236a014c43d0051054e1068211033502ee176809d0c7215e40a9402b805602ea0a9c4330baa088480786d705ba429c55a82530b2a163c0e682d31f8a268a086c2110369041e7ef932e8137213404d40f5888226dc26e832d0fb903b61088097009d00ae1de802308962304176840f12de2bec8048095149645a424f84a524e6185401540e98e9224c470140bf9cc64f4a05cc20d2625026e04d801f0c7210e417685db0046112c7fb88c1012a440c57d883f03ee129439791dd0d663cfa04ec63d007e18ea04dc03f013900ae2bd86cb12b21a4c32c8309071a06741b081c506c5007e015903b003d024e21f91e4803f00ac01f801f05161c548078967044215c404f8385039a02fc75b809280e3175411290a68057026c7f3801f017201c46ed8de30ab6026c5d5900900561afc076407181363f9c00f8071013602e45c78bab081a440c07a80e9197231740868cbf08aa1f743ea81071756440c65f8c5d081a008c23d8495032214d2074d10301ea03a468d8d1f136e13743ef8f5721160eca074c09503ce440c07a844108aa1f943cd80e90336083459940e9812a07bc0fb840d043a03a2083c179198903d62ad85551c8d01c604d8fe701722e4404d801f0e2a38dc07a807104ee066c37586bf073605d452c40f5817238dc04d8cb107c212d405c8e37003e1c540cd86eb0d7e0e6c11f40b981362eac04d8fe72012007c04d80b922060be401586bd01db12d414a40e9820e0a0a015c0950e2a03a40768ec7005503b604a8023035e29cc08b81b701ea071c4f840e9812a008c3758295035e29cc0db80f5038e072419740dd9d6a126a05cc09b01da007c07484b50d7a1aec38a80b919321104108809501ba079c0008f2f047a03ae24484b081d3026c00f80e902a500ae20880eb0e2a07bc0158f0b03561b4426b84d9094a121c0bd86e50d4a024a0d5c02b035a06dc07a8599038e072437286ab06b903d620883ef07da12a425940e98e2a03a41ac82ca81d31044074821d030e025408380f482a7007c04d871501d6054c1ac86971be9054e00f809b08221c543758a6701da2a040d5820b041e45440c38c990ab616b404a8a7314fe07dc0f7828302a6187c8ea81dc83571c54375841114ce16cc53d81f313f103b600f809b0e2a03b40fc80ed0356007c10e88f30d7632b410888a281db06ac076801e83f30c340fc86430dc907e610e8187061a1b9432486470e9906ae04d84b5003e026c38a86eb005a1af41cd8a591dd20eca0bac0711d0a09dc4a88c07090e11dc9de8273058a0de47d9410d888210f462d409b909a026a085c71505121bac53940b98d761af467e409b8172007c04d810b1ba233cc2208c8f002e440c2078de90aaa10248ef913108aa297c10587df0aee1f246f190991a4a14aa085c09b021a02e400f871519d603ac6438a9d0882440c20780951b9e1ba40fb81ef08aa1f7c3ee87670ee2042c027805100024304833902a821b02e404d810d18a21024220896508a600043ee910321321dc48468c8c821b02e400f9327002e10248e787cb0fc226548818cf08217082c08591508137026c5c780b9003e0434881840f012a38ac0f381f7087a155468684550fca1e6c0ba810702f238c20bac19b1af22cca086c09b0172007c0ba8c5d2206103c8048cbf0aaa102408681a3137206460b08c6e82eb026c5c780b9002e440c0c88d1f081210f40ba910e832302540f781f7081e477c105820d0336042e24081079ade0772052d1dd1299026e04d8107014a02e400f87152206329c131810a82f3090c1a7409b81d602e41088107014a0c5c00f81792206342c21e855508aa1f7c3b392b51e66105c04d417981d6041c05280b9003e440c207809503ce07dc3e081790aee06445b98e2d03ba176c225838722290646108819082f307bc0fb91030882084411b8455153208f410e820304024e6c213830505e1041e0758107014a0c5c05c801f0e2a440c2079009012a05e462d84090b1215544ca890d14c204343ef82b90392068c0db87c914ca286c4dc8a3d05420f720bcc1792012103c38a81ab0ab607e20d5c263093906462aa845e814b06ac6bc80b9003e029464a9103194e10f42aa84550fca) (q (ReplayFast.packedGroup 6 0x10ac424838b0f5e05c41688582832f1b5c31a8196835f15a413d419991aa1ed47e1926c831315dc2428f6b028a4cbc58180e119263fac6c38eb709a60cec76483f50b0902f621f92fc816b10fc89840138026441a047c42d091e3e744848520806f1a3405e4009801230244408009006e30245dc808f17c604845e780b517c609fc0d740b5981e213c6d8408f977200fc608808f016a2fd42ae826326a60a5205ac03f17723a5c047cc11181e153c1318fff052900de0048c09006e304c0c48c0f179e09fc0e38c130312303c21f929d041602d4608808f17ea24743318294816b112405a41898332304426e854f179e0114825896b001a1f743b8906703122f8a0ccc513052a2f3c4db87dd24c64a9c5f14037801230245dc8c1304fe2f3c01b8c111b7a0a540cc9353038f2f8c0d7c67302d62fd20cccc111b7a0a545e78c0f09ba3ffc13b4037979e00dc607819917ea06bc3398be2835f10bc0fb4199806e303c13f816a806f1d2c01b89d9052900de09580368313087c94e4167825a03840c481bb037215ec174935a820b0a2422b41038fe20f5c249819920910346094812300bd02d68508227207a211a051c63900221c540d7408f825e10c485681ff02cd0206807859704421f6c0e7407582520964040404d8ee2013202ec7670f0e49fc8944009811e09fc004805d00ea3df405a8a93179a028c5e8822f0a92045c2058203092e03445ec40a381462a4c3618129119a080c5ec40b59efa01d405a822f123a152408b8441020a112c22a87df1eae102c24b893d08ce080c9118508816b11047be810500ea00fc05a8102820b071c94540b5820a01d2051cf7d007e13dc0828dbf0d8901d65ee8441014602d46108075123a300c3398bf0816b3df4601855d016a2dda051cbdd1892415c601867311c62fc202ec27f001208a48af805d17ba300c5618673014508a613f800920f20172051c22917e10176832805d0146457c61040a3840209241418f130426105442f80a3012a2ffc319845c85072f6c60084410522404c00082751c0e310a124cbdd1892300c22082130cc508068af8bc680bb419402e8bb317a22f6c10980a302d62f6202ec05d02d709240b5405d888213dc706805d17762f943e183fb16f101768af8bc7189201746224037915a3e62004c0370e8e00220d4c0190f45002601b843f04fe419400481a91efa071c081c25d020608120e3c55d038e2a6c205861709da0802081c4550fbe3d5c7778102840b2f445fb867317c9040e2db8102835300dc83281a90011071e224854d08ba3cd41dd840b0c2e1bf410041a9886209fc20581c7092d0026871800917a22f645e58bdb0d86048c4664009a1c63df4945843f09ee11543ef87dd1eae002472e82f317ee040e826805e80134a2c91184f70a12142c2338497080e1b14361800917ee381c3e1404d82be0a2c0fd403784fe040c02681a905464d4c2248609006e0ac42ae8a9b08161e8c1418027222e235410242b189ee3b5421f913108aa000400387dd0ee20ac45e5929117b50ac68f0823d0892099480584291e3900de01b81a8854b00647de42a3835218240b542a1a4462f6c13b8c4285330d2418341a985324a2c151922309ee3b54150840b20b630045ed81a918850a8e3d2804c853341e40264277808610fc2a789b702621f74003936f23562fba0f9c54f188504c622a87df0ece2cb4025913082072ecc13f804d0c12040c5e285c502622f0c0f98bb50ce605ac5db41f384fe01345d9827f02062f142e281311786182410b830b08161e8c30b80270b06081a098c045203e26dc00687dd1c0e1dc45db906723c22ed411e8130820710bc08180371785040e2a789b70fba1f542ea87bd1792463c0cf404d809a040c0f982770b8a36f45e88be519362fda13bd06504bb2f6c115cc010ce62fba0f9c4f718ca01e40aa8851176a41945db831d1789040e026843f09ee07cc1158dbd15462f445fb933b02062ddc3e192cf04ea0972115c04d03e6182427b840b0912419413b83ef17b630040d4822b188506a621f815f03510a462ae8abd0256115489887dd00021dc414841f3887e2a3c5dd8bb70aba04a48328bc50d8625ac33188cd0fbe082c5e18c1d1eae3bbc0f9891e809b013427b8e0d053236f41fd8be509be0a842a78ee10f850a86021843f2096001c898429997762ed43618123119a3b845e141978baa4da2026ce0d087e13dc8328bdb178a066c5f79177009a3b84621404d832e05843b287f702ba01345bd80010652459a148c25d00d50a2e54391c2810b3b6c04242899f2a179a141c40b045708ac3d1425d847a097213bd0651fb909d623f8e1484e7086c2ea8597201e25ec1358ffc84cb235410b90971432004c96a416b881611243d184a10ae2185c49e802720a2169c1f6865108423fb42a0816b0e1a4cac06f8f24806f10bc205803680eb01d413b42638426025212cc6bb1199021621e854f0a6900de224893d010900ce019803684931134124840b1279092e10983aa8493102c330844b0ae2128430b87090b42037c84786a0847f12842b784ce846f102c3d18e5b0457185c01390508407102c24b8e5b0862185c70293088403396c9848496820b10c410c85db049243840828ff6838f13bc224893d1f2502d63ef8f571dde16da047c1c7227609fc6c78bf917a6) (ReplayFast.packedGroup 6 0x4a413d8409176615748f987dd0ee2403c11e926f010d0a1e5db812b04f71024083420588121b120cbc43f227d034608080b50012065c06841dd85fe28da068c1dd08120342100cbcb17b60c745ee40d181a21b14100928b24460814361850b1cea1f8c8f99364840b2fdc5f2887317a1077611681dc84032ff45f58c3b05161f7437b41dd81a205540eac07902e6219c14c8bff17da05645ec41c7a516450c9738450832f040405a8009032e102436281c722be03440ee845d03aa1aec96e82050fbe3d5c7e5904d0a162fc420d84fa838f18cc0e340d181a2306c5fe811b17d503460688e5d17ed071e1e9856f040230fc5eb81c7228a171422484a10fba43d47de420184020f4c21f91451a6a1f7c5e5804509f5065e05a8197045b086421b90f120e209c4425420197ba2fc44398c0283bb306c5fe8beb187e2f5c620839d050d07566028bdf10e62fca0cbc101016a00242048196837345cc3b387df03722ff41368c40837311744b54197832e06e41168bc08373005c4198c3d03362fbc60084df0aba44fc0ea843f189618cc624419798ca00fc14481071782062e5d98873176d041e0c58c3f17ba4cfc601410182023fbc08080b51fb2041a08fc11f0095041e08380b50012065c20480d9176a2f0c270804707a6457c9298bc6832f041c08080b5001209fc20481b9178a2ed421981dd032e2f220eec03f178e2f0c21e8555089e1f743ea918f176506e60a282150fa241c41e585d5048a091c1378271207e471c0dc864d01bd041e74b80b5020208541498423020d040605a8d8f03ba02d400482b904f63a5c0808bb3178601142a784dd178a0f4c825820084f7002405a81dd04f60ae65e080d9187909ee204822d8fa22ed410087d1178a0f4c69a41dd816a45fc05a800904fe0774204822c84ef04b477c422d807e08b413d802905722f045dd8bc7178604b426e854f01c240b45e48fa30de61f7c3f287dd1eae1f643ea92ab04ed0ae601f8029002e0ae45598bd709f2355c10585872462259c188865b010d0ae600b803f05961f0c2a782b922d6045c04586c0859700fc09582b884f73a5c116c22d007e09ea116c03f045a2f045dd8bc7176a048c26f82cb11a22f22165c3f904362822116c03f07f608b4162c18b187d08b601f818b18422fc426f8bdd1dba31842c38c4d0c6a10020eec0b5001209fc11684091d2e0b14547812d011603840ee8eed25de163c8368470858b00fc15c82c5187e04ac61042c5802e2d2c2c381dc857345cc0c58767187e4b7c622422d807e0024116840904f50ade5ee884f18890a2e61d884f17ad09ee144827b05162f045d98c7717850a2e8b9818b0eca30fc5ee936f188908b605a800904fe102401f822d05132ed45f8804b031508b6224803f04f60a2461f8bc717ba308426f8c611dba208c1168c4d0b0e119c2b98635094203842ff897926d6134a144c18b151e2f045dd84df17462f241fc92b713aa077213dc8870242048c5dd40b5816a3e44606800907b209ec6088bcf0512303c950804500120f4c2a784dd2096304c05a8f75047a453c23e8019010e2f8a144c00907b24a845e780b505122f8c74b807f13a10a2605a800907a634d460982839f560c9213dcf47016b02d4608800904f62ee205ac283181a02d45fa800917720f6401f8c13087e0a246078bcf2542057c2ab8ef30dee082c3ef828b15990a261418b9f18190a0e05a8bf500122ee400b91290ed21f2c1418c13007e473c608428380122ee400b80b517ea44a43b387df22e102d60048bb9016a304413dd327179d02d613d8bb900120f64950803f182610fc00480170506303c158803b228a155437980b50fca3bcc8ab8345022e1f64105858708ce0ccc14442b1802e1b5c229893b221d0a0e21984e30ada0a0a13dc03f182600245dc83d90562303c9508c0d0012153c21f801700860f4c2288ef30fbe082c3b3919b165a45cc2e1827b17c50ac6004803f182630345dc80171d2e4f845f142a38c720042148c4a10ad50a2e2f881250dc60a52144d333052907de2718433035e20e415a848503ed0a0e413934e850304d47f18421161909ee0959179052909de35f8f6f26221caa132c441087a33c20b1c1631141098e0ab816684b318d436b93810aea180c91383af208e1462124d00f04e20f92114c56909c63fb43588d49035d018e21a81491dee354c33a856d09c611348a58f3500c61b9a0ffc433032d07de4f28c2283e336bc7098e4883bb175423741c7888210fc68e41c58942152a069c48d089610b42ed8f4f09ce071a004c1c50012034c60641c789ca3f141eb86b8838b00240ee8c272776071209ec13d038d07160ee827f0012309c8af8c2d177a07140c4843f17f22f4c5cf900f12ce08f484d82ff23ea2f9a0c4caab031107165de8c2d03e22ef46158215038a305c1098bf9177a2f4c21f812515c233dc47f87650b0e04e43e2877117ce006488e41f198562aac0a28a1117ce071460b8213023e085467b894710d6161c1408ffc83bb220413f80091fea457c0ee90651879077661f8bd715662f040ee807917fa08541328c1b2676084c67b88ff1a72161c3e2884103e10776559821504ca07745e08c1b17d600d40b58c3a827b04f42748877086a11242508569215a42ec79a90fb14f1071e21a84490942138c78e8839035e))))) (q (q (q (ReplayFast.packedGroup 6 0x276476a4193802609540c88193080e00fc0d84191802610fc12a8033007e067c5e08bb717762ddc094855d0fba1f9c3b887931f12055c5d980bb25e639a45e18bb5003211240c8900f062207ce38192a4833f004c0198409033d075690e845d26a1071e61d901317fd067e00b843f262602e41759013183500ce0199019033d00ce01f8033178e005c0098255187e067c03d8bdd0882050c070918b189a156c89a8130833f00fc0198bc700263084106818ba3be2f72019c0332032062a0cbc017228a24ec98940338812004c0198bb30486062c219843f228a34cc3ee80010ee20d145cf846717863f448848bb48067062c0098409087e095415880b9173e0274019418b8316004c0cb8bc1038e2f0c5d9824308fa067a0e3c409032e062c0098255228a1f743b8814300f62ecc9e981570ae23e1a0d8c2250d2206662ea8027040e1e2475141978812062c0c9c43f002e0cc20c5c409087e004c8a287df0fba1dc412a83d300f6062c5448bc11766090c73493d30002006c0ab834508ce03840b38bb502c239645e185cb0b9a11242508571064e150c269854511be22a42768388831745143ee87710fbe1d9c8b980b907f62f44083c08b215e39a205cc0170171034612a8f4680e301c49364013820201a405a8009002604140c581930316041c2048317106603443ef876722e6278402584e92045062e0c58bb717862ecc2048e1300023b9c5d7418b8dc608c40c58409007e17c43ef86f7228a31120c5c6e30462102401f8c030be24d3a082c013020201a405a8009020a062c0c9cbb7178a064c5e1418b801202d4034810100260414083818b081207520c5c009002602d48c987670fbe10240684107a71a3002082c03f020a2edc5e08bc717864cc414341058812005c01f80790316041c61d8c3f020a2f5c38a857d1609062e01f83bf1805041e8c98ef1038d041661d8c4108e62eba009c10100d202d4004810509c6128441c8157173e004c99a84090fa206c45db8bb317920004220912325f1004e5cf81af0de215a425083d300262f145e38bb30b52171458d84490fca1f744148fbd05261832009c7d1080e0c8c0098690820b040403480b50012102425083d9020e10e40ea818b0fa2065c5db8bc50b1239f4856855d1792170c35d8104832f1f445d98bb710e62ed20c5c1d503162edc5e28bc7176610fc02282130c55062e00b88331802065c6244107a6a600fc0838bfd17822fac61f81190331041e01f828903163b5408341d5a3b22f020ccc26d1dba11cc620414b83e630f209fc441027d040603480b5145a040209fc43d17b1040603480b50f4a09fc00480b500d204048af8409027e1f445478198827f052c37190df0462298c2048029051207543ef87dd0f9217c43b89377176604fc5e141d59636114462285551899040603480b5051a04020d8c7d117662d9c5e24101816a002408082b908120f4c3e88289178e34d45e24101816a01a4004827f26aa06c42048289020230fc0908a4724c906c65479265132e1ed2080c017077d01a60ad806881cf10248888e7881a320cc1fb406981a201a4080909b00d2034413f84490272022c60e9085035e15a443b84a1090a1a24386851d0da61cb432c84d301ce41ec2d187ae80d302d406893bb00d1064e14e8bb280d301a40add15f016901a608080d1016a00241e9827f02b601a40d882a5032609ec5f241b1976a2edc5e38bc3178a011c27085572095064e1e982a5023e45cc3b387df032626d45f641938fa20f64852939080d309fc00480b5020203440ad81b1176a2edc5e38bb3178a16a40ac8193228a1f7c3ee87c90ee201a400091ce83734bfc58e915d050906c60c987d082b72e7c0ad829917ed056e10d802902e601e40d88bb5176e2f0c5d9811b09c2056c2ab81d52346222443f81950a2e0cd444741b1823e45cc3b282c503622fc40dc8bec836345cc3b28433056e42940d88259188d0b165e6805f109e2ffa152c04318062fdc02f8c0117fe10fc2e284e121223c5a14ccbe5177609ee85287c28373155c21f8017023e44c20c9c4070645034608080b504fe03440dc819304f50a4e2ce928284f709ec09a808b156613bc896866b02da3bb40f68f4c832702d40dc90270325031e094912d02ae00fc5ed8441018d064e0dc80d1020202d40c9827b826a43842108b092255064e1498009020203440dc827b032630845ee8441025244b40ab80c683270a4c00480b5020203440dc821904f61574896813502ae019421182990252064a14cc219087e2f444b587dd0ee23f340364193a25a055c21f80c78812157488d87df0fce3d5c3e487930326031c9228467202a0f7c5ed800111d90a4e05a80d1255206e2145c4071bbe455213dcbcd08820114601833718021024229821389f61f7a0dcc101001206e45fe8bc1002e4cec8b987690f96084c01f91cf1879084e5e08bfd26760b120dcc0d1020202d400483d903722fdc5dd8bd1142e4cfa0dcd15f04f60a2c10981b905262a345448bb3178601d45e24293887e28c2109c1290aba2f1c624919304261b0c3b5876707a239d43ef83da83730a2c2ae83d9087242b42e181b9178a1b0c4b587df1dde4f420dcc449087e04a41e99193020e36f40dc8765080e2f6c2b7869109420a92145cbb7180636f46004287976601349df427b850e) (ReplayFast.packedGroup 6 0x1a405a80a716ca004a053c1050812040403180b70882029c063825500fe03240178c0320c24a1461040b782b601a406480b5045e031c07b8063005e2b0c601887317e204ec045806508424c6c921866b021e02dc0f6410580c600bc61f80a705060322080c0a701920a0c03140c780c6029c0c180c8814f03240318033187a029c082825500fe031c140822a818f00cc0538c01187a00bc62480c9040a0404063819a820b10240198063014e300403481011886032405a822f0dee384c3ef8001270d040601980a7005e312455e8ab901920814277912d0276022c335816d094212b48f740a7806630f4064840900c600cc0808c43136e1f743b8802f1892029c0008f52814f00cc0318101188626dc3ef80e102821e1c2208d57068a161c23380a7252a4914041819b10022fba080c4090066018c0178c49157a2ae42b884a1124e1c2406f8141130a119c0ba81571e8a3fb2064c063088203240838101020a04f405c84550fbe1f743b383a7176e2f045e183c3026104f608280630202041c06483d9006610e409e840900c6110422987df0ece0e9c5db867321522ed2080c063020e040409ed32717810406064810708120404098c0630882114c3ef87671dde0e9c2c4832525c608f44a68bba820f018c2208033178a30f400b8013020e3004204913e820f00cc00b8063187a1104083814b0f5204c489a8152820f00cc03184411d2e47c45f740c980c600bc0198c49017f4c9c5e34063817e0954064806317ae2d3c0318bd701920524064806320362f5a031c4090066018c5ec8bdb01922a4c548802f17ba3dd4128824f20f6041c08b814d08c21b0c5e84107a2861f7c3e4854f130a119c843916b07ba178c1b84063819200cc05f8255020e2f5c21a8a91005e2f74759806300fe44041144107819202fc019825517b61024083807f179a3c042ae87df1eae3bbc942929717a1041e064803317b600bc5ee8409020e2f4411a814700ca10842c4813d08ae1f7c3e483dd08ce0a5a09ec55b23322f7a083c03317b600bc5ee840901922a4c54886c30ae2128474b89270e122f2c06f85890246137c0a087cd08ce2612064c033017e2f6c3a48bb2817f02d40178f54808f15dc0a28ea1090a03840dd90cb06fa471a017c18b017e0954023807f005e3a1c0c04047831602fc0838bd9019200bc1e98047203a2f5a023c5c5203e26dc02387df1d023bbc9514107805e041c0c980f70c1204f20c9c1070316060605f80c9005e10fc0c08bcd17ae03c48308e80820f00bc80e818b020d064634886170032167473490e7057d062e05f82fb0191041e0838e971795041e5eb80c907a634b2064c033017e2f6c0c58c4301920cfc60040c9806602fc5ed80c908ce102408340c9806606445f780c923f600ba0c8c033017e2f6c121818b18863f443b88d2a831703240198ab9005e182409e802f019210d401980bf0892138c2158bdb0c12354c233828b020f10fc69980010689032605f803317b6090c61e80c90296310c4b5847d0fba2fbc3b88106819300cc05f8bdb087e03240c584070d223a5c00c8c01278239a20c5c0c9006602fc5ed802f228a1f743b88dc327a5032620480bf0066095412e817d17de14945ed8ab7157610fc30483d3228a34cc3ef8001003639646ab83450b9617343348469064e190407084a10f0618e4064890e817f01a401780b5045e479c034802f22f610240808181008a02fc21f91450fba1dc40c58bfd17d643d488e418b817e45143ef843f09f50606304803307a62f341008bd6817f02fc034802f16ca02d205fc069005e45ec0198c3d0202097205cc475251630ea04bc485012500be01780330172004a017c013005e10fc1e98043002e02fc2e28fc9120e1b84203876d0eca20a48d584db012e10fc5e685610aae2f7c5ec83bb1f36185a05fc0170066004c017843f18022f6c8098243187a02fc5f78409221e4c749b88152817f27840ac80be812713a409c808b0cd63bb46fe90cb24b20b5a017c0330202024c01780b9978a0bec5d9402f89ee05f421f8017030202e410885c5120e1b8478f876d0eca20a43b88611005e4f4a05cc409006602e40c5819a830300cc21f92fb17b5024e01981010302024c5e28bc117663a5c07a8bc28127060489a8181002e00cc080825500f6024c0a9824323c61ea43b6854d04ee1e6c7b34181806606041e98483178a2f046968bb48317005c21f929f1aad0606019810104aa01ec0498181178a2a245e0874117750606121843f0066005c1fd815322e644c43b687650a9a1e6c3b8826127a60e3c0ab80e10381024e5d98bdb17ae36f45e84033812600cc0c08255162d060697b8032812700cc4d38068806700fc0198093178e300c0c58c21030231145ee8ff313b22fc20c0cb9f0301062e01f8093178e004c106803f0126062c5e34181806600fc0498bc7180630fc8c987670fbe47f45ee4093802600cc0498bb703262f0c2ab81908127060404986e30812065a049c0130066064c0498bf70f860cfc5e84193973e0606009843f0066064c5e08bb716ee1f743b8819f030200047348bb2833f00cc0c98bb700262f042ae8bc30323070c5d941818066064c5db8013087e2f045bb87dd0ee20644203869103022eca0c8c43f1aae161c49581908327064421f8033002e064c0e384752262)) (q (ReplayFast.packedGroup 6 0x112c22a87dd0bb605fc7a78ca109b62f9c0b0809d10ad013e009800904aa2d3c00d40438026001c031800904aa1784616843f008630a40878bd28087004c0048007185a2f4c121801b00c620e40c88157080e4c7200eca4d0037004c0038aa71556002412a80630bc2309c00d854d0a9e15742ad8c2917f230bc22484a1003a30b437f91192066249c384865f02d2108406f8f0f05ae1a5426b84d30ea23a7c500892100f50076009800717a611040048c27003615745fc854f18523a5c5f384df00c60cb40c887dd1a09006e0038013184e018c0048bd3088211543f287dd1052013c616801d1852006c5de8211012a4dbc60b8f2917cd006e00980071852018c004844108aa1f743f28829009e30b43b887df0f0e010c107801a808713740038013182e39c4111906708fa0584005823d1a5100760098007184e00245e98063088211543ee87e51052013c61687df0ece178400e8bbd0872084402890a922910076003801300c6002422084550fba1f94414804f185a1dc40218aa71556178400d820f182e3dd40a3830d047a093c1288a55238610840ab86d5237e0ab406f817b24524b4a00dc013000e110422a87dd0fca1e6c414804f185a1dc43ef8eef008605f42208013000e2a9455480630012087c7ba823d00d6470c170825f04c2006c00e81e706de1d8c0e787bf0b0e099c97183a0809f11040098007154a018c00480ff0e820cb45de84df1ce1010e0038063002600245fc8bd3088219cc8308e71116a2ef2003cff50086023c0278007027d023e021843d082a031c031808f000e07a461d408f808611040638bd7179a049c02184150826004c00480c700c6084423640439fea031c0318043009e001c0478bd7187641e47068c1b006a2faa047c043009e001c03180130012031c2a7840b20f20caa003c007002600240638063042205ac3d18e9715222ac45648a95003247847318416809f1534003844b081624f407b81d501721bfc25086170776197c2d084212705010e22a80431c1a004c0048063018e08443ef876700a2001c1fd804b082e2f5c4ab8a988087004c0048063018e084422a87df0ece014437080011daa010c21084ef09e613c40278bd717fa381c61d404f81ee004c0048063018e0844003885f1536040a021c0130012018c10884550fbe1d9c0288ed500862ff4822933a8087004c00480630422217c04a9194800f001c21f80a6800f010c003808f1fea013a047c40b0026002403180d102d5001e021840b000e031c77180130012018c10880b903222f3442f8bd68087001c009800904aa018c2f08ac1011e300c0b58042811f004c0048063018e084442f8ff5187d013e009800900c6001c12a85e124421c541514043820e3112003c0130012031c0318211008602d43ef87dd0ece3bbc3b8804f00a20004003808f20962f7422080630026002405a821100861f7c3b3804f000e412c5ee8a99047a2b0c02887d301a6170c50a8c210756047c5088c3e811f045c20c84db0bd613f40808e69011e2f5a080c08f187d034e009800900c6084405a87df0ece013c003804301a604048258fff17e1040600980090086018c3708455000e1f7c825876718422b8460140d38026002402180630dc2115400387df20961d9c8cb8c02818f22040808bc1018e2a2c54780d2818f031c4408bc31766004c0048255027e018c2f08bc7021f041405a81078aaa0a8a082c7e50fba20a40744101818e22045e18013001204fc0318101177641843618bb71e322332080c0c71102018c5d9801300122f0c07a8bc7129a3ca411e847d176903a63b881d0818f3fd40638bb308822a2c009800900c62f0408084550fbe1f747ab8eef0ee203a4205869102d600645db91e10ce64a5c11e8bb517760c2c79f40e9818e2f040748101818e2a2c2ae816b176d03a60638bc71766004c00480b50fba1dc40d48e68818f08dc224801300120954063836681a3064454840c98cee1972063c4311efe01fc52e40b7841e02da05fc14714a902de83081291ea101a671389b71c59018e031801300d23fd46154063802601a4615888100d230f45ed801300122af4615818d178a02dc6248063188626dc3ef87dd0ece4dbc88f8bef03360c3c2d085d680c7004c004806917b61104615818d02d6300412e806310bd02de0348bc5187a004c0048abd1856063405b911f03360c349328fff07ae09d415040b78ece1f7c3b2877100d2004c0048bdb185639a44b580190f46052a034c069007e0634009800904aa02045cf803f002600245e98c2d18520cfc0c48bf880d301a401f80130012095405b80810026002401f8bd3177a30b46138c29048626dc23e8a9917ce08344ec8c16816f112401f8013001209541108967201e06641c081f2816b11544b580a788822f72034c01301a20022031cf2902a500ce12a80f31c5615540014013814e004c0a78068805f3acc22584350bb63d3c10f8ca106c9004e0098033005e018c104894c8067018c2208033178a102400b8e031aae082c501401380c602d405b8013264e018c5e1829d176d004e009825500f6011c05340b7816a00bc009825500f6018c05384a10ad6027405b83cd118639b49938bb6816f004c05a825500f61284053802f0ad6095a017c063005e02fa05ac01300c6110401980e9178901a680d80a68027) (q (ReplayFast.packedGroup 6 0xbe003802300120254043801b0062066c0038255003e0bcc0178e470ce635d204ac115000d021603184410062001c001801b23ee1f743f387710f26002465f855702be0cfc8e18cc5047a25340cd82db18dd018e00380310036095400f8c810036001c12a801f220600c46d9840f0876000c204806303363acc11a818513d627b42be80a10e7e0ab47b14063803600c4003800304aa007c22091f70fba440c6d98023010a36b49318062810b006c018800704aa007c8818db308760292017c01b0aae26d40af8f8d1f11006e003801b02fa02dc9198007006202dc00d800319e611048818de90aae10242288e1324061f7c3ee80010b0e1f2494a8f9107be066c6f1846724c631f46a2401b805e006c0038095005d00ce0fa90d2805f00c4003801f1b05000e018818d0026001c5be80f3005e32a40428255003e36748818e2b000600cc4da87150fce1e4c7dd8d5f01ca025c921857d021502160098031000e4fc46e8402f802600c400380bd04aa007c6ce91031c5634340af833f1c622bec24a8085005e389205ec0070062004c3408dd08173012405ac0230163103c3fa40a7803e028e02492328133095401b40318062023e0248075816e001c01bc01f246500c6004803700ea030c01880a3000e007c20486f70fbe3e4404c84090b121f241ee8467239e00143c3829d000e087c01181b7010e023c4748c97199902662c484090dee1f7c7ab87c907ba029c3f2879b000e25547da81e7047a087c41f80991e71029e233829d000e33bc4a7834d0529028e004803700ea00c406180a2814b087c01791370c7207f2051c007003e10242c480a319b2029467091430fbe3bbc3e492e307ba12fc66d40a58b1210247598cdb041e3c840178ce681471624204843d000e007c4b291f700021f7c3ee87c90ee20f7466482e68063001c06180a3081216240528cf10162346478080a70fbe1f0c92887c924ce00c2058c58908123acc3e1820f1e4200bc69040a58b121024003844116ce0c948fb8001047a1f7c3ee87c90ee20f7488e8467014a0d5422091f70fbe3bbc7ab8325047a2d9c00085890812001c00f80b1048641847ba81f08163001c00f8de103c6247a052c007003e3acc3e180a5041e4a6407340a5962a350a051c007003e0b0c6c0408f9b1a0a7467e4075800e01d412a808e80eb001c01b80090146007c0888c8c806f0024009800700ea095400f80a5081e02c405c80bd018e02d44da87df0f0e00dc6848cf90026001c41f917b01060b0201bc9b50fba1dc412a8007067e057c036823d019e08d40118037030d033e0098f751bed031e0038023081e00dc12a801f01ee004c6cc8cdd01ea367c57d84bb094a0af407d40bd817202c40098eb3017a02d44da8cf9020a00bc6fb40bd9d6610d40038255003e004c6c4820f24ba001c12a801f002605cc163821f005e3d9205cc00704aa007c0098d0b1b360cf4009800704aa007c75987c3041e087c01791370c720d2a05ac9b50fca1e6c00382f712a9029600380750012004c6538023081e001c0098255003e31e44da87e50f362b6407b807d18aa432401e833f01b603bc0f38cab014a255464a40758012004c00380b9017a030c00f8dcf1af62cfc59e82651b9a33ac03a8295136a1f7c3ee87870169030e3408006817b004c00384f71d2610d47598e831b9e35ec14a8ceb136a1f7491f902a8173004c64380b7a7e2001a05ac771106203f2058c0131e09029e2ae80b68147006c003809580263bd2042c085136d004e003840d1106001c009808f803e013e03e9215000d010e10f83508027457c0038fe70025006e9a080068027013c02180090036023c0098e4d1bc636b47238d1b0f5618e43b880110fba294a047c08f009e010c00d80090026001c2068db31b0636e40c2863912d6000c0bc8ce4811f41940048043002602f42ae801b000e1034051845500fa1f7c24b86391eae119c008925b0e2a15f4181808f084a025408b8b0d02e629dc4dd40959f32262409d8d74811f103424b8e5b00463c9c1ff828f19f5018e043805e8037010c00d404fa076001a021c0070053008c00ecb5b003d004e00480290026178400d81e308aa1f7c7ab8eef014601f431c8011003a1c546f28de119de35fc2be86f302be26ec8f48a74803b178431c8011000e103424b8467003a07646f5401d8bc2001c2068e5b0c72161c9be80108037001c00d840d0046432410a81f5004648340e6401b881a01cc72d8f49092d004e2f082550012006c12a8013001200a42f08007081a396c31c858700221c5419c857d08aa1f7c77793190d6e030a009c00904aa1784009801b80fa028a009c009005209542f08007081a396c24b858708ce18e40088715067215f40098d1d1c9236bc0af830315aa26ea009c2670d76274c10587df0a923d5c2874009a206001e00980070012095400d801d00f6013c5fc80470026001c0278bf90012095400e807b0086006c5538aab0a4a327425088390522249c0b4809d01be0b5c46f886505b2033c05880dc809f010c00d80070026013c2b08c2f0522155c614404f8086001c009806300122f4c220801d177a176c10884550fbe2a643b3823d15c2285460b401d8026001c021801b086a013c00e8c29011e15540bf8c2e811f004c003801d1852013c00d843517a6110400482550086) (ReplayFast.packedGroup 6 0x67432e813b013a15bc37f8f851cf904ee8dc927305ae3f6c9b98ded03c9019e8af806682134714817817081672124338406780fa48540a4405387a6019a003c03f000d00460f992650c862c3a003c0530416409c0038063021e03740e7807f009e057c1bf8281005a05cc047814d023a219a003c609213206340b980070216041404f810301ea111422d84e1023a154c016884f234632140a687f7032a0644059925b24120b8c1c8810700221d1439b846b124a24a4084867e800f426409d800701be017c05181f9005a06242c492e3109e205a09dd09902e6063410980b101de04ec016820f0d86087c2ed8fdf135504ee09d81f284274264109802d031208541bf894f0cae021210ac02d088a063407e8399041e362a109c0e5029a01540f98b0f24c9082e029814901ee039c9dc8039028e056c0f58f57129e283401641eb82be111440181eb06ed014e029820b1d0e053c7e0811500fd082e0a48ba91dae4852029cf91090a014c0b9818d22be01f44464053962a014c0a440bf817e010a104c3990d860d0a0c8c15f24ad06360c68190840f01d403980f6833f1aec479819f0dd5081600f804e8403007c06e41fda2be202a0fcc131164a28320cec08b033a04d47e3404b88ca012a0f9c5db27920a6c50641f1823a1a0c3fc91848097012c2808bec83d3087c7ef88a483c725044c0891a83b3046404a41d5826a3ce40458c1d04a60b44752418f913e063c44c40918292005c04841d18fae03a20e7c07f1d0e01d20e6c11d024e05120c6c1590319071e10a81cd010e21047f041c3a2f600b2037c785145601ba06ac1f5042a49b406a88411f4a44ca0dcce590ee644720dbc12b005a3ffc8a441b5803e036a0d8c0d90291069626f80f881d3111c074418786be061a0cfc63703f104de09b81b483370884504419989e206920cbc12d08e103e6223832c8103182404080ed809e043c2e288bd0b0e3c4c932802c8123013c076810e80df1dc43c2806f012203e20c9c15714420d220c8c34901bd036608780d901b5063e5c9837b23f106360af80988317083c7da92472615014e274805281ab08547d2818b048e091406a418b842a06e2001c003242106260018ad0830b000c265418380062ab20c0c0031c8505fe0018aae82fb000c58c417980062e420bac003171100b6001802c82d3000c659415b800632c20a9c0031b4d052e0018b988293000c5df4147800631ea0a2c00318d104fe0018cb4827b000c5cb413b80062e32098c003164d04460018b00821f000c61a410b800638f2083c0031c8904160018da48207000c6ed41018006372a07fc0031bb903f60018dd681f7000c5a240f7800632b207ac0031c6d03ce0018b8681df000c71a40e7800632ba06fc0031b4503760018c3281b7000c61240d380063872068c0031c31033e0018e1a8197000c6cb40c78006341a061c00316dd02f60018e3e816f000c61b40b5800638e2058c0031bb102960018d7c8147000c6d040a18006356204fc0031ad1026e0018d6a8133000c6b3409580063592047c00317d102160018d3e80eb000c6184069800630e2031c00317f5013e0018c0a809b000c651403d8006322201cc00315b900c60018cde805f000c688402b80062f52011c00318ad006e0018d148013000c67640078006007c6be4003811e001c00d8002800f001c04c8003800e000c0048021a1e6018a004c009000e4fc4628401b800e095403180028027086c838826b109500260098049000e000c0048255003e01f4010400980260124003800902fa02d2004c009000e4fc4001803f000e007c6c240138036000c0038023214208e408b80131c22269c947802b22060024026800704aa007c2208003007e10248fb8ad70fba1f9c0af884f0f2600ba015c023000608e47088013003609540048007220600c2009c0030046428408b8239000e006c12a801f0012110401f80131b3e47dc88187dd1b6a213c947805e8047001c04c801b8012001c001803f0026006c8799059214208e46e98d85022e10248818deb0dee1f74427928f1a8d006e0048003007e001c9f88c90801302dc00d8009002e008a00dc02b0072002458d87dd081202dc00d8d330002008e5a58587000600fc851401b816e008c0039103003500e600188b700e9002605b802302fa0024024804e804308840104009816e008c01580088043001c00185e1031a00fc807809f156a073412982d105a6008490680388057000c05b8b9c8047001c0158023007a0124058402b8026001c7f8802a807b02dc003801f007a01f45ce800280c700fc075403d800e02dc00f840f0046000c01f80131d1a00f463c9041013e1024453404d800600fc2ae85571c9100c6001803f0026374c713855d000600fc0098e27195638b4034867302be1f9c6b087931596288c6fb402f9f12355200dcc8b009a3232004c0072206004c643833f194d000e003801b04aa007c0518007000600c400d8255003e00bc6728c5d081200247598d1b1e021f7c94a80cb06990026001801b04aa00c40178409000e007c6728c5d0336002468d855d02523c043f387932206347c21e809b24d6119c63e8cd48013006c003803104aa007c0178ce50336317421a80091a3e155c4da87e70f26063a017c0630026001c042802f01ca4a54490814d081e015420f8ebb1495)))) (q (q (ReplayFast.packedGroup 6 0x6fc06d83c5005a01d426d801704b601a2023c0a90092095403d80dd013a011c03a80810eca1dc49b793d304c6023a040c2550102036c0db91728153095406e809d0092018c3d587730ece02a4048810f01b6465c028808e8153027406e87ab0ee61d9c0c1817f20ca036c7f99193011e025e04b8074813b000c05b4043a252010c3b2406b9cfe0b5a021c7d50ee2111c021405b8e62017a02cc08f22060262021c55309ba057c0fd8aed1a9900ee03581a901b900a600f80b6800f20740f387b7068d0016222812322cd000e01f8007000a000c014810e800f000c0038ee10009001e00180050052037401d8043005a00d400180050052001c0474043800a41e40014041a77205aa01dc0050006383c0218004804b41e40164007800a383400140058152018c04e915f008200fc0128003000a027c0818159023212847fa80f500ba1e3c872918508424cd40834005813a0094002805b000e128402c4005808202748af8025000602147fa80fd000a43948ce803a813b02a401f810f004a02a48af805b009e001c2508e7c800f010427b80a9000d016e0548093000501068af80030082051c405805b0005010605480ab013a457c01f8041004a000c0ad803d028a12840ac81f1027e43942109334815707f4001409d804a000c796915f015201fc01f804109ee0094001815b094239f409f809d033d02a600184110152220c00140a98006457c7054041804a000c02080f702ea03cc10140939fea01d2002c4df024e157c35d93170fd61fdc002878526ad0106012844d1e22000a012c003004a0104054805f012604840518fe700c5024e054818d004a010406f809300be111401f8105006a05740168211051a0292049c0a9031a05cc02080df004a012400180a31fce01e404940a98082000c05480628083010406e80b9004902a62448efd01ca022c05481c9175101060128049007e000c0af804100f201440b980ab012604647fa80948127219c04980748157057c222803f021e023c0ae821122be013a049c03f02a200b40878057806a023a028c48900ae122403a84dd0aa6043c12580aa8083009402480031fce01040498051039a0762049c0031fce00fc04980f480a3000c7f38093012a213c3b29197175207d407e4041800640e421084891dfa104407280250092022c0d980a9022e07247548041003201f485e87730ece20ac028409380061044876846707d6107c4888afa804b000c440802501ce05240a380f7012607340a2855309ba057c222800307b2213c8d18c8503d61fdc0ca878724b6482417189530cca002c06681d68127051c0498148815746240164093807e056c0018e5f005a253c7ab81ea804b3fd4001c093004a000c024803f010606d2049c093004a000c01f91030092020c08782050b124814086840722c5024e01f80250006012404182050402007c03d818302fe043c02383a700ea1d949b7808f02ce05940b140839fe206c202cc1092231009605f80db017e034c00180bf007e009402c84070fa2018c90290ab0232021202cc025017e000c024803f089624f4041843901264adc30b85a11c0a03041f18659091602ac02c40c1a56e005c12a883300ea05dc8b786590ed6122c73a80ab118e023c341806281571a4c11f40938106009405f80030896005c03a916f0eca02ac0314083804a02fc0318003017e0c8c06e8ff3011d009600180bf007e024c01284070fa2020a012c03f000601240498439089624f433080c109de128485686170d2239f430f80250a9605bc06b814b02ee03cc7e98b2481af4adc04590cd05ae41ec15540c1817e018c00180bf0126112c03a91930eca02ae82a80dc8127022c01f8017090a04e46ff86a305fe030420387d12312024c055802d22a204c407d829f024a0e641a040c1827213a433586a314421214225893d0cc20304485907b035e14f41778f5a817f4854001804927e201f2041c075240a029409390aa80b3013c003810e80af432c06b887a800f018c03a8fd300d1000e003800322be015c02c80e115d205042b88e97089a00fc2ed80bf043e3dd47d484211e6e0944127903f0ff615042a389850ca243bc74882a903a50166070814100aa2ba45268571007e295415691b5046a494496c842108463cdc89e8e911d76194419081db02f64b4c8cc86e48007001c8af805700b2000c071801f007e043c0168141003e020c2ed821f1fbe1b0c0278f3b011d038e0708ae902822c0c2bb84851c2210d488582b31fd6472c64981cb0d7224fa069c03f021d020e00f80748007176c02c8eb3003e03844a691271f5208f404182ff00ea000c068c0dd011e058447c4059a2f603840a0808b213a4b6c574803f0bb642147ba8f5d1da61bb4127841f0842065c0df86872372068c0d08f070139015e0038043a2be004600f8148800f00fc8af800701a6032c0268101018629340688011005a083c1cc81290d86016405081590bb6087c02181e900ae078a02cd0a9033a044c02c81aa80234a14008807e8187040406580d3019e057c061802d24723e4406840c381864a1411a8067830e01fa003c03f000e457c0718066822704d40ce887081c7038c881804f00fe043c0e78759005a083c36185db03d1038e09a86a31bde11341b58423225a05b40b784ef011604d40898a4d01ca31f46e080e3213a) (ReplayFast.packedGroup 6 0x1714030805d0846026473f900b01660864030842111fa1fec0284011802a0014014844709be00340ac91a30022086408581730aa6213c43f81950fee004a00bc135002a00140148073011e043c006c069001a111c0218068802b00148788233251e269c21b824880270cd49044005805201541218447000a004c00a912d02ae01b43b98eef2546070a00ac013000a0154014917b005a4a8c02b81ad102e074406f4013800a004c09a808b066e2e3c0bc80e104824d6c84e8479043e3ce4154881f002a4f1c32d4013800a004402a802922f60cdc016810b01760412002c0550052004c01680052546015c0d68817034a017a002c011000a000c035810a802700144d38059029a088c03284210632001401480550486111c2e28017008e016c06780130195016e02a802909be111c2e2800507a6396411d88250c221bc402d80130401016e0ab80510319005e9428223013205f40098066800b01540148447008a002c3b987791dde001400b809f0b8a4a8c029802d0632028200bc003000a1494014805500161dd4402844702c2005c151400b84864f4c7e8808f003e0d22002d3d500aa00a44d3802d0176137412184f70016001497b805e8017149400580d1003e062402d4055805201544d3917b0632040c042810107a601a410280a480ab000c0168055020601ae11380eb1671015602a820500521714052807f00ba440c05840558052111c74681031da604d40a08085014a0154034c4df0b8a111c0dc827900161e2c9ab405d929e07ec3fb40598022042a02bc0292546205c3b887d701f203a49e9861109b608040ab86f100a1011e0238055801a010e00790ce8053000c014809b0086015405e4043800600a404d800102d21494021811700ae37148708153084204a409b802c80af045c001800102d200a404d821f1eba3ce421193c704a6077c043404380ae016402180030052026c0008169026a3b4202cc057000600040b4804300e602da021c5e1000600a404d813d059200040b484f701fe01640a9812f0086087c7ae802d08461b0c1078fa9214e252c0648f4a80b3000c014809b000205a41bf81c280af000c00081690052026c19b81808053000c05b80030052440c05e4029800600a40a9811d000205a405b8057086e060432b8e0108ce253c1a6802c80af000c0148153000205a44908e83005a116c07f4029800600040b48d8f0051015601d8003027a0b24020803b000604f416481d480230044881810e808344b460e8040809701cc06a4011807610dc008804b134e3a3403f83370491012e01d8003009343cc075404782b23964257404182da07b40e3403b8002009e8818148802300040098039277200440a4807701a9004600080110027004c6c7820480273a5c12a801f00260f4c0018525016e016422380271cb217147a3810e804f000c12a801f016e090c22384a1089215c43b988251cd24f4c00c8157080a270c2a2401380260004707804080270004026884d01b50006013804b0c12011c000801303ee01d2009c04b088e011c00085250092015c0478055005a004c03d804f04860204106876502ba1dc40ab81590076018c06d857101c207041c782cc8027011c02b808f09be4524013804b088e086c02e82ff002601bc1d187651171004e02b8055008e023c02e87fb004e175410d8e7f0002055c0ac80630ae203842a285290946403c0cd83e5048e0fe475880130c0e09bc974405d92ce009a02ac027008e089402b808f09be4524025844700aa018c0ac806f0eca41948c980da80ab009c023822500ae023c26f91490096111c00080490ae203840a180550eca01bc0ab81bb037a0ee403d4055808e015c8a4818302fe012c0409173009e015406d4057804e259c02e8157008e000474b8063030605fc95b80270096111c189805701b6464c3b2877127a601b4839804e80bb011c00084ef0096182487e927d070a014202bc48907e1014622481c4804f011c02b84f701260144023804f04fe015c00080db0fa2101c2b48485131e138c25086911fda06bc2688027071641ea028c051009622f42c38255008e015c0248f9d0122036a02bc0570096011c076807480af015c023807480af012c023800100a2171402b93531e2600b202bc04704aa09fc02580510b8a00040478c9b00c605ac06c4051808e043a025c003016e011e9f880a680874bc4926830b043a39846748199055e207a01ad2b524da076c83d401789ba1cea000c18302fe037404e803500c6000402b805101b6005c02180968003037401a806302be012403c8047009e1e9404781730096046442781510eca01d4894805d00021dcc85e4051891200d403180dd00ae0c540284057806a018c016812501ba057c0248079008e013c04e8447011e05cc025805709c2468c0aa810f24ea07fc0344035808e013c0c1817f01ba02a406d8e0d011e0154016803504e6043a02ac48901c23c5410b814300aa023404480ad103e2354153806a8153011c02780dd00920f6400b81b10baa086c05491792032023c4fa80748153037401680a9011e047c05740a9805a011c027804907b206c406e80a9025a02ac7f7807481570f4c023804f01ba02742238609025645cc3b2876b0ee2237473a806d1faa08f4305806903de18d482989a0815303840ab8161011e383409687a51442)) (q (ReplayFast.packedGroup 5 0x954006800b0402037406f8fe7019e3acc0c587c2801f003c009800d0161003e0078015086a3a0c00bc013001a0372009c013002b0004006802701cd004e526800f800a0034077910300e90036006827f000a0004007817500ea03f410380d4801f003c006814f022a10d4870804e801f0034222800b00060014000804502d203dc0a4803d0b8a436c0198fe7028a051c02684e107a61f4c1728803102e184c09f824d005a061420e930b0652005a006c00500020954006800f01ee3f9c0a4400f891200144a88075039e060c1c1400d801a09540058003000a00040b480f70292013486d801f028a003c0a3400d800a00347c88074801b0954292800b0bc2001400f80c3001a057c0c980a2801b005400690db0025003600a8019029e3acc00640198016000c00280b5001e0252006c52504aa007c0b9800b0bc2000c016800d0136046c31c8922802b095400f80051f22028a009c005000602d40e1800d80160e64006400f89c20312006c20f00164c0c0e887968017002c00280f500023e440ad400b801e000400280f70016000c9dc803900260034012932e801b15dc80789670702088432a83530b1e003484981a703c204cc138826f2659002e000800f0006403c00583530b1e069c80b81488017003c0008147000a03dc00181690026403c11e80392772006409f8025003a15a4073800b0029009611085d50dba1b341c98fde803b259c807838120ea10cc7c1401992ce403c1c0907505690056000800f01ce057c0018169088e41fa009d00f12ce0e0401c93b90069004603e801f00f5003e00789a70059003e85083170282000c746804900fe238c116400d8ca2177481f400b8eea20143bb8829088e1bcc2ac815f267a3fa2002c01301e20004002803b01ce00a42238045002a056c2e2800d007a002c12180470ef2051c0298057004a0132006c0290002001400a815b0b8a00ec0738013088e0114006814700221dcc3bc87871cb2014c007804d10020092008d0670022020a005c001001600f200ac005000205240028001002600ec0739215175200543b987870032007c03e401980260014000807704d207bc0ee8146802b41047e84013800a00040a48001000a42640a240118002006400e8148800b00146c78011005a0534002822f00ca108c15d927a802300440948117000a44340314011800a095413f80110262012c03140118022005401485c500ba0014009910d01ba05fc12a827f0081004e014800d000a023c0398012802b004400a8005221a043a00bc5892631004e002825504fe05f406a808e802304d418b8015000a095413f8029002e00440be809f0432) (q (ReplayFast.packedGroup 3 0xc4004800500360034016820f0732002c0078011002600bc09486c325c6001c9244013a7e2002c0078f910021002e000800d005a001400d93f10012162400580c700463f9c208831f005d003e000800d005a001400d93f10012007c018800f0002083c10f8ed311fa018408b82ff086a00bc97187bb04110036006800fa7e200da006c001022208d40c3400b8002001400d85870b1209f4063400580024fc400f8031000a00b40108023001208340088399007e0884820818e800b00fc9f88070800700ac000c01700020034002910301dd0006000800300750006001800d0002039a001ca4d001a000c05e800f0486) (ReplayFast.packedGroup 0 0xc00093f1003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33861 : (runProg 6 (evenMask 217) (s33861,get4 s33861 0) p33861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h38 h52 h56 h71 h74 h82 h85 h99 h104 h108 h116
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s33861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5508,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z6790 u4 4),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2802,(R Z7710 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z405 u104 104),(R Z4771 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1246,(R Z5869 u56 56),Z1246,Z1246⟩,⟨(R u108 Z2154 108),Z6943,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z648,Z4930,Z648,Z648⟩,⟨(R Z1469 u21 21),(R (R Z6140 u71 71) u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2342,(R Z7125 u71 71),Z2342,Z2342⟩,Z3246⟩,⟨⟨Z780,Z5166,Z780,Z780⟩,⟨(R u91 Z1590 91),Z6564,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2519 121),Z7429,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z5647 u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u101 Z1891 101),(R Z6837 u4 4),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,(R Z7747 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z501 74),(R Z4806 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1330 u10 10),(R Z5986 u4 4),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 (R u99 Z2201 99) 108),Z6991,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z680,Z5067,Z680,Z680⟩,⟨Z1505,Z6310,Z1505,Z1505⟩,⟨Z2380,(R Z7165 u71 71),Z2380,Z2380⟩,Z3274⟩,⟨⟨Z811,(R Z5189 u56 56),Z811,Z811⟩,⟨Z1629,Z6672,Z1629,Z1629⟩,⟨(R u99 Z2632 99),(R Z7462 u104 104),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3564⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3868,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1156,Z5716,Z1156,Z1156⟩,⟨(R u37 Z1962 37),(R Z6873 u4 4),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2929 57),(R Z7811 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4852 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),(R Z6022 u4 4),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2263 108),Z7029,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3175⟩,⟨⟨(R u74 Z708 74),Z5091,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1521,(R Z6461 u104 104),Z1521,Z1521⟩,⟨Z2429,Z7337,Z2429,Z2429⟩,Z3305⟩,⟨⟨Z828,Z5361,Z828,Z828⟩,⟨Z1650,(R Z6725 u4 4),Z1650,Z1650⟩,⟨(R (R u52 Z2673 52) u56 56),Z7637,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4657 u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5775 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2102 121),Z6917,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z4882 u8 8),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1399 27),Z6080,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2291 37),(R Z7076 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3203⟩,⟨⟨Z739,Z5141,Z739,Z739⟩,⟨Z1549,Z6516,Z1549,Z1549⟩,⟨Z2455,Z7360,Z2455,Z2455⟩,Z3339⟩,⟨⟨(R u91 Z980 91),Z5454,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1735 u38 38),(R Z6764 u4 4),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2753,Z7673,Z2753,Z2753⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3757,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5587,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u52 Z1830 52),(R Z6819 u4 4),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2806,Z7721,Z2806,Z2806⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4777 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1250,(R Z5953 u4 4),Z1250,Z1250⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6974 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z660,Z4984,Z660,Z660⟩,⟨Z1477,(R Z6152 u71 71),Z1477,Z1477⟩,⟨(R Z2351 u38 38),(R Z7131 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3257⟩,⟨⟨Z787,(R Z5174 u56 56),Z787,Z787⟩,⟨(R u91 Z1597 91),(R Z6608 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2553 52),Z7434,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3446⟩⟩,⟨⟨⟨Z172,Z3824,Z172,Z172⟩,⟨(R u82 Z1132 82),Z5658,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1901 101),(R Z6843 u4 4),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2856,Z7758,Z2856,Z2856⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4818 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z5991 u4 4),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u108 Z2250 108),Z6998,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z687,Z5072,Z687,Z687⟩,⟨Z1509,Z6326,Z1509,Z1509⟩,⟨Z2388,Z7295,Z2388,Z2388⟩,Z3283⟩,⟨⟨Z816,(R Z5218 u56 56),Z816,Z816⟩,⟨Z1635,Z6701,Z1635,Z1635⟩,⟨(R u52 Z2649 52),(R Z7467 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3575⟩⟩,⟨⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u85 Z1178 85),Z5731,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 (R u99 Z1995 99) 101),(R Z6881 u4 4),(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨(R u121 Z2933 121),Z7835,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z587 u4 4) u10 10) u44 44),(R Z4858 u8 8),(R (R (R Z587 u4 4) u10 10) u44 44),(R (R (R Z587 u4 4) u10 10) u44 44)⟩,⟨(R u91 Z1385 91),(R Z6030 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2267 108),(R Z7053 u71 71),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3187⟩,⟨⟨Z712,Z5099,Z712,Z712⟩,⟨Z1527,Z6484,Z1527,Z1527⟩,⟨Z2433,Z7342,Z2433,Z2433⟩,Z3309⟩,⟨⟨(R u82 Z924 82),(R Z5404 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1654,(R Z6730 u4 4),Z1654,Z1654⟩,⟨(R u37 Z2708 37),Z7642,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3633⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z4752 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1233,(R Z5785 u56 56),Z1233,Z1233⟩,⟨Z2122,(R Z6924 u104 104),Z2122,Z2122⟩,(R u57 Z2954 57)⟩,⟨⟨Z608,(R Z4888 u8 8),Z608,Z608⟩,⟨(R u91 Z1421 91),Z6090,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),(R Z7107 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3207⟩,⟨⟨Z757,Z5145,Z757,Z757⟩,⟨Z1553,Z6530,Z1553,Z1553⟩,⟨(R u108 Z2462 108),(R Z7374 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3375⟩,⟨⟨(R u52 Z1007 52),Z5463,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R Z1759 u97 97),(R (R Z6771 u4 4) u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7679,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1111,Z5598,Z1111,Z1111⟩,⟨(R u108 Z1859 108),(R Z6826 u4 4),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2830 u56 56),Z7726,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4783 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5958 u4 4) u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2162 74),Z6980,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z668 u69 69),Z5036,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1487 85),(R Z6164 u71 71),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2361,(R (R Z7146 u71 71) u104 104),Z2361,Z2361⟩,Z3262⟩,⟨⟨(R Z798 u8 8),(R Z5179 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1614,(R Z6620 u104 104),Z1614,Z1614⟩,⟨(R u82 Z2577 82),Z7441,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3472⟩⟩,⟨⟨⟨Z184,Z3841,Z184,Z184⟩,⟨Z1136,Z5662,Z1136,Z1136⟩,⟨(R u101 Z1938 101),(R (R Z6857 u4 4) u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2889,Z7766,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z522 27),(R Z4836 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u74 Z1352 74),(R Z6006 u4 4),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2254 108),(R Z7013 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z700,Z5079,Z700,Z700⟩,⟨Z1513,Z6338,Z1513,Z1513⟩,⟨Z2401,Z7301,Z2401,Z2401⟩,Z3294⟩,⟨⟨Z820,Z5261,Z820,Z820⟩,⟨Z1642,Z6712,Z1642,Z1642⟩,⟨(R u52 Z2657 52),Z7478,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z3979 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1189 85),Z5735,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6889 u71 71),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2939 121),Z7846,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u10 10) u44 44),(R Z4865 u8 8),(R (R (R Z591 u4 4) u10 10) u44 44),(R (R (R Z591 u4 4) u10 10) u44 44)⟩,⟨(R u91 Z1390 91),Z6044,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2271 108),(R (R Z7060 u71 71) u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3194⟩,⟨⟨(R u74 Z716 74),Z5120,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1532,Z6492,Z1532,Z1532⟩,⟨Z2438,Z7348,Z2438,Z2438⟩,Z3313⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5432,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1658,(R (R Z6737 u4 4) u71 71),Z1658,Z1658⟩,⟨(R u101 Z2732 101),Z7649,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3641⟩⟩,⟨⟨⟨Z390,(R Z4757 u8 8),Z390,Z390⟩,⟨Z1237,(R Z5847 u56 56),Z1237,Z1237⟩,⟨(R (R Z2141 u10 10) u44 44),Z6930,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z618,(R (R Z4898 u8 8) u56 56),Z618,Z618⟩,⟨(R u91 Z1425 91),Z6098,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),(R Z7113 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3211⟩,⟨⟨(R Z771 u71 71),Z5152,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1560 27),Z6546,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2468 108),Z7386,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3382⟩,⟨⟨Z1021,Z5487,Z1021,Z1021⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6777 u4 4),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2781,Z7691,Z2781,Z2781⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R u85 Z1124 85),Z5607,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1885 37),(R (R Z6831 u4 4) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2839,(R Z7742 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u74 Z491 74),(R Z4799 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5970 u4 4),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2194 u35 35) u44 44),Z6986,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,Z3105⟩,⟨⟨Z673,Z5057,Z673,Z673⟩,⟨Z1501,(R Z6264 u104 104),Z1501,Z1501⟩,⟨Z2376,(R Z7158 u71 71),Z2376,Z2376⟩,Z3267⟩,⟨⟨(R Z803 u8 8),Z5184,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1620,(R Z6626 u104 104),Z1620,Z1620⟩,⟨(R u82 Z2587 82),Z7447,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3546⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3861,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 Z1140 82),Z5709,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z1957 u104 104),(R (R Z6862 u4 4) u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7806 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4843 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),(R Z6018 u4 4),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2258 108),Z7024,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3166⟩,⟨⟨(R u74 Z704 74),Z5083,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1517,Z6346,Z1517,Z1517⟩,⟨Z2411,Z7306,Z2411,Z2411⟩,Z3299⟩,⟨⟨Z824,(R Z5273 u56 56),Z824,Z824⟩,⟨Z1646,(R Z6719 u4 4),Z1646,Z1646⟩,⟨(R u52 Z2667 52),Z7486,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3603⟩⟩,⟨⟨⟨Z289,(R Z4355 u56 56),Z289,Z289⟩,⟨Z1203,(R Z5748 u56 56),Z1203,Z1203⟩,⟨(R u57 Z2067 57),(R Z6895 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2945 121)⟩,⟨⟨Z596,(R (R Z4872 u8 8) u56 56),Z596,Z596⟩,⟨Z1394,Z6064,Z1394,Z1394⟩,⟨(R u108 Z2275 108),(R Z7070 u71 71),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3199⟩,⟨⟨Z726,Z5133,Z726,Z726⟩,⟨Z1539,(R Z6504 u104 104),Z1539,Z1539⟩,⟨Z2445,(R Z7354 u104 104),Z2445,Z2445⟩,Z3317⟩,⟨⟨(R u27 Z945 27),Z5443,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,(R (R Z6743 u4 4) u71 71),Z1712,Z1712⟩,⟨(R u101 Z2740 101),(R Z7662 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),(R (R Z4764 u8 8) u56 56),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1242,(R Z5857 u56 56),Z1242,Z1242⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6936,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z642,(R Z4902 u8 8),Z642,Z642⟩,⟨(R u91 Z1429 91),(R Z6126 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2332,(R Z7118 u71 71),Z2332,Z2332⟩,Z3234⟩,⟨⟨(R Z775 u71 71),Z5158,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1580 91),Z6558,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2477,Z7423,Z2477,Z2477⟩,Z3390⟩,⟨⟨Z1032,(R Z5504 u56 56),Z1032,Z1032⟩,⟨(R u99 Z1801 99),(R Z6783 u4 4),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2792,Z7696,Z2792,Z2792⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5544,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6791 u4 4),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2803,(R Z7711 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z406,(R Z4772 u8 8),Z406,Z406⟩,⟨Z1247,(R Z5870 u56 56),Z1247,Z1247⟩,⟨(R u108 Z2155 108),Z6944,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z650,Z4945,Z650,Z650⟩,⟨Z1470,(R Z6146 u71 71),Z1470,Z1470⟩,⟨Z2345,(R Z7126 u71 71),Z2345,Z2345⟩,Z3247⟩,⟨⟨Z781,Z5169,Z781,Z781⟩,⟨(R u91 Z1591 91),Z6566,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),Z7431,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3439⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3818,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u85 Z1129 85),(R Z5649 u56 56),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1892 101),(R Z6838 u4 4),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,Z7754,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4809 u8 8) u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z5988 u4 4),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 Z2203 108),(R Z6993 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z681,(R Z5069 u56 56),Z681,Z681⟩,⟨Z1506,Z6312,Z1506,Z1506⟩,⟨Z2381,(R Z7166 u71 71),Z2381,Z2381⟩,Z3276⟩,⟨⟨Z812,Z5190,Z812,Z812⟩,⟨Z1630,Z6680,Z1630,Z1630⟩,⟨(R u99 Z2636 99),(R Z7463 u104 104),(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3569⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3875,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,Z5718,Z1158,Z1158⟩,⟨(R u37 Z1972 37),(R Z6875 u4 4),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),(R Z7815 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4855 u8 8) u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),(R Z6024 u4 4),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2264 108),Z7030,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3178⟩,⟨⟨(R u74 Z709 74),Z5092,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1524,(R Z6463 u104 104),Z1524,Z1524⟩,⟨Z2430,Z7338,Z2430,Z2430⟩,Z3306⟩,⟨⟨Z829,Z5366,Z829,Z829⟩,⟨Z1651,(R Z6726 u4 4),Z1651,Z1651⟩,⟨Z2700,Z7638,Z2700,Z2700⟩,Z3619⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4659 u56 56),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5779 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u121 Z2109 121),Z6920,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z605 74),(R Z4883 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1400 27),Z6081,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),(R Z7077 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3204⟩,⟨⟨Z751,Z5142,Z751,Z751⟩,⟨Z1550,Z6522,Z1550,Z1550⟩,⟨(R Z2458 u44 44),Z7361,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3341⟩,⟨⟨(R u91 Z982 91),(R Z5460 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1737 u38 38),(R Z6767 u4 4),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2758,Z7675,Z2758,Z2758⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,Z5591,Z1095,Z1095⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R Z6821 u4 4) u104 104),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2821,Z7722,Z2821,Z2821⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4778 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1251,(R Z5954 u4 4),Z1251,Z1251⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6976,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z663,Z5005,Z663,Z663⟩,⟨(R u85 Z1481 85),(R Z6158 u71 71),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2353 u38 38),(R Z7132 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3258⟩,⟨⟨Z789,Z5175,Z789,Z789⟩,⟨(R u91 Z1598 91),(R Z6610 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2555 52),(R Z7436 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3449⟩⟩,⟨⟨⟨Z173,Z3825,Z173,Z173⟩,⟨(R u82 Z1133 82),(R Z5659 u56 56),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z6845 u4 4),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2857,Z7760,Z2857,Z2857⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z4822 u8 8) u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u74 Z1349 74),(R Z5992 u4 4),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2251 108),Z6999,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z691,Z5073,Z691,Z691⟩,⟨Z1510,Z6328,Z1510,Z1510⟩,⟨Z2389,Z7296,Z2389,Z2389⟩,(R Z3288 u56 56)⟩,⟨⟨Z817,Z5220,Z817,Z817⟩,⟨Z1636,Z6702,Z1636,Z1636⟩,⟨(R u52 Z2651 52),Z7474,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3577⟩⟩,⟨⟨⟨Z264,Z3883,Z264,Z264⟩,⟨Z1181,Z5732,Z1181,Z1181⟩,⟨(R u101 (R u99 Z1996 99) 101),(R Z6882 u4 4),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R u121 Z2934 121),Z7836,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4861 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1387 91),(R Z6032 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2268 108),(R Z7056 u71 71),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3188⟩,⟨⟨Z713,Z5100,Z713,Z713⟩,⟨Z1528,Z6485,Z1528,Z1528⟩,⟨Z2434,Z7343,Z2434,Z2434⟩,Z3310⟩,⟨⟨(R u82 Z927 82),(R Z5408 u56 56),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1655,(R (R Z6732 u4 4) u71 71),Z1655,Z1655⟩,⟨(R u37 Z2712 37),(R Z7644 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3635⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4753 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1234,(R Z5798 u56 56),Z1234,Z1234⟩,⟨Z2134,Z6926,Z2134,Z2134⟩,(R u57 Z2956 57)⟩,⟨⟨(R u108 Z609 108),(R (R Z4890 u8 8) u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1422 91),Z6092,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),(R Z7108 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3208⟩,⟨⟨Z760,Z5147,Z760,Z760⟩,⟨(R u27 Z1554 27),Z6532,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,(R Z7375 u104 104),Z2464,Z2464⟩,Z3376⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z5466,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6773 u4 4),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7680,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,Z5601,Z1115,Z1115⟩,⟨(R u37 Z1879 37),(R Z6827 u4 4),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2831 u56 56),Z7730,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4789 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5960 u4 4) u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2163 74),Z6981,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z669 u69 69),(R Z5038 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1493 85),(R Z6168 u71 71),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2367,(R (R Z7147 u71 71) u104 104),Z2367,Z2367⟩,Z3263⟩,⟨⟨(R Z799 u8 8),Z5180,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1616,(R Z6621 u104 104),Z1616,Z1616⟩,⟨Z2584,Z7442,Z2584,Z2584⟩,Z3475⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,⟨Z1137,(R Z5689 u56 56),Z1137,Z1137⟩,⟨(R u101 Z1939 101),(R (R Z6858 u4 4) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2894,Z7767,Z2894,Z2894⟩⟩,⟨⟨(R u27 Z531 27),(R Z4838 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z6008 u4 4),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u108 Z2255 108),(R Z7014 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z701,Z5080,Z701,Z701⟩,⟨Z1514,Z6340,Z1514,Z1514⟩,⟨Z2403,Z7302,Z2403,Z2403⟩,Z3295⟩,⟨⟨Z821,(R Z5264 u56 56),Z821,Z821⟩,⟨Z1643,(R (R Z6713 u4 4) u71 71),Z1643,Z1643⟩,⟨(R u52 Z2661 52),Z7480,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3596⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4033 u8 8) u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1199 u71 71),Z5737,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6890 u71 71),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2941 121),Z7847,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4866 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1391 91),Z6056,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2272 108),(R Z7062 u71 71),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3196⟩,⟨⟨Z717,(R Z5123 u56 56),Z717,Z717⟩,⟨Z1533,(R Z6501 u104 104),Z1533,Z1533⟩,⟨Z2439,Z7350,Z2439,Z2439⟩,Z3314⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5436,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6738 u4 4) u71 71),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2734 101),Z7650,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3661⟩⟩,⟨⟨⟨Z391,(R Z4761 u8 8),Z391,Z391⟩,⟨Z1238,(R Z5848 u56 56),Z1238,Z1238⟩,⟨(R (R Z2143 u10 10) u44 44),Z6931,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z621,(R (R Z4899 u8 8) u56 56),Z621,Z621⟩,⟨(R u91 Z1426 91),Z6100,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),(R Z7115 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3219⟩,⟨⟨(R Z772 u71 71),(R Z5153 u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1566 27),Z6550,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2471,Z7387,Z2471,Z2471⟩,Z3384⟩,⟨⟨(R u82 Z1026 82),(R Z5490 u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u99 Z1798 99),(R Z6778 u4 4),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨Z2784,Z7692,Z2784,Z2784⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3813,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1125 85),(R Z5613 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1886 37),(R Z6833 u4 4),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2841,(R Z7743 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z492 74),(R Z4800 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5972 u4 4),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2195 u35 35) u44 44),Z6987,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z674,Z5058,Z674,Z674⟩,⟨Z1502,Z6285,Z1502,Z1502⟩,⟨Z2377,(R Z7160 u71 71),Z2377,Z2377⟩,Z3268⟩,⟨⟨Z804,Z5185,Z804,Z804⟩,⟨Z1621,(R Z6628 u104 104),Z1621,Z1621⟩,⟨(R Z2588 u116 116),Z7448,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3550⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3863,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1141,Z5710,Z1141,Z1141⟩,⟨Z1958,(R Z6869 u4 4),Z1958,Z1958⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7807 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4845 u8 8) u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),(R Z6019 u4 4),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2259 108),Z7025,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3172⟩,⟨⟨Z705,(R Z5084 u56 56),Z705,Z705⟩,⟨Z1518,Z6348,Z1518,Z1518⟩,⟨Z2416,Z7332,Z2416,Z2416⟩,Z3301⟩,⟨⟨Z825,(R Z5294 u56 56),Z825,Z825⟩,⟨Z1647,(R Z6720 u4 4),Z1647,Z1647⟩,⟨(R (R u52 Z2669 52) u56 56),Z7487,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3604⟩⟩,⟨⟨⟨Z293,(R Z4539 u56 56),Z293,Z293⟩,⟨Z1206,(R Z5749 u56 56),Z1206,Z1206⟩,⟨(R u121 Z2093 121),(R Z6896 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2946⟩,⟨⟨(R u108 Z600 108),(R Z4874 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1395 27),(R Z6070 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,(R Z7071 u71 71),Z2276,Z2276⟩,Z3200⟩,⟨⟨Z728,(R Z5134 u56 56),Z728,Z728⟩,⟨Z1542,Z6510,Z1542,Z1542⟩,⟨Z2449,Z7356,Z2449,Z2449⟩,Z3322⟩,⟨⟨(R u91 Z967 91),Z5447,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,(R (R Z6745 u4 4) u71 71),Z1726,Z1726⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7664 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z402 u71 71) u104 104),(R Z4765 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1243,(R Z5858 u56 56),Z1243,Z1243⟩,⟨Z2148,(R Z6938 u104 104),Z2148,Z2148⟩,(R u121 Z2981 121)⟩,⟨⟨Z643,(R Z4903 u8 8),Z643,Z643⟩,⟨(R u91 Z1430 91),(R Z6128 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2335,(R (R Z7120 u71 71) u104 104),Z2335,Z2335⟩,Z3239⟩,⟨⟨(R Z776 u71 71),Z5159,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1584 91),Z6559,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2480 108),Z7424,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3432⟩,⟨⟨(R Z1040 u116 116),(R Z5505 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 Z1811 99),(R (R Z6785 u4 4) u104 104),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2796,(R Z7706 u104 104),Z2796,Z2796⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5547 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6792 u4 4),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2804,Z7718,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z417 1),(R Z4774 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1248,(R Z5871 u56 56),Z1248,Z1248⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6971,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z654,(R Z4948 u56 56),Z654,Z654⟩,⟨(R u85 Z1475 85),(R Z6148 u71 71),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2348,(R Z7127 u71 71),Z2348,Z2348⟩,Z3251⟩,⟨⟨Z783,Z5171,Z783,Z783⟩,⟨(R u91 Z1592 91),Z6568,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2537 u81 81) u97 97),Z7432,(R (R Z2537 u81 81) u97 97),(R (R Z2537 u81 81) u97 97)⟩,Z3441⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3820,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u85 Z1130 85),Z5656,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1895 101),(R (R Z6840 u4 4) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2854,Z7756,Z2854,Z2854⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4811 u8 8),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u82 Z1344 82),(R Z5989 u4 4),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6995,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z685,Z5070,Z685,Z685⟩,⟨Z1507,(R Z6318 u104 104),Z1507,Z1507⟩,⟨Z2382,(R Z7170 u71 71),Z2382,Z2382⟩,Z3277⟩,⟨⟨Z813,Z5214,Z813,Z813⟩,⟨Z1631,Z6681,Z1631,Z1631⟩,⟨(R u99 Z2639 99),(R Z7465 u104 104),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3570⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3879,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1175 85),Z5724,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1973 37),(R Z6876 u4 4),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),(R Z7816 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z560,(R Z4856 u8 8),Z560,Z560⟩,⟨(R u91 Z1383 91),(R Z6026 u4 4),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2265 108),Z7034,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3180⟩,⟨⟨(R u74 Z710 74),Z5097,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1525,(R Z6464 u104 104),Z1525,Z1525⟩,⟨Z2431,Z7340,Z2431,Z2431⟩,Z3307⟩,⟨⟨(R u82 Z920 82),Z5375,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1652,(R Z6728 u4 4),Z1652,Z1652⟩,⟨(R u37 Z2703 37),Z7640,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4747 u8 8) u56 56),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5783 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2112 u97 97),Z6921,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z4885 u8 8) u56 56),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1401 27),Z6082,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),(R Z7079 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3205⟩,⟨⟨Z753,Z5143,Z753,Z753⟩,⟨Z1551,Z6524,Z1551,Z1551⟩,⟨(R Z2460 u44 44),(R Z7371 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3372⟩,⟨⟨(R Z985 u81 81),Z5461,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1750,(R Z6768 u4 4),Z1750,Z1750⟩,⟨Z2762,Z7676,Z2762,Z2762⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3760,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1109,Z5595,Z1109,Z1109⟩,⟨(R u99 Z1848 99),(R Z6823 u4 4),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2827 u56 56),Z7724,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4780 u8 8) u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1253,(R Z5955 u4 4),Z1253,Z1253⟩,⟨Z2160,Z6977,Z2160,Z2160⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z665 u69 69),(R Z5017 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1482 85),(R Z6160 u71 71),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2354 u38 38),(R Z7134 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3259⟩,⟨⟨Z793,Z5177,Z793,Z793⟩,⟨Z1603,(R Z6612 u104 104),Z1603,Z1603⟩,⟨Z2573,Z7438,Z2573,Z2573⟩,Z3469⟩⟩,⟨⟨⟨Z174,Z3830,Z174,Z174⟩,⟨(R u82 Z1134 82),Z5660,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1936 101),(R Z6846 u4 4),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2858,Z7761,Z2858,Z2858⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4831 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R (R Z5998 u4 4) u104 104),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u108 Z2252 108),(R Z7010 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z698 74),Z5076,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1511,Z6330,Z1511,Z1511⟩,⟨Z2392,Z7297,Z2392,Z2392⟩,Z3291⟩,⟨⟨Z818,Z5221,Z818,Z818⟩,⟨Z1640,Z6703,Z1640,Z1640⟩,⟨(R u52 Z2655 52),Z7476,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3886,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1183,Z5733,Z1183,Z1183⟩,⟨(R u101 Z1998 101),(R Z6883 u4 4),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2935 121),Z7840,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z589 u4 4) u10 10) u44 44),(R Z4863 u8 8),(R (R (R Z589 u4 4) u10 10) u44 44),(R (R (R Z589 u4 4) u10 10) u44 44)⟩,⟨(R u91 Z1388 91),Z6038,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2269 108),(R Z7057 u71 71),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3192⟩,⟨⟨(R u74 Z714 74),Z5105,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1529,Z6488,Z1529,Z1529⟩,⟨Z2435,(R Z7345 u104 104),Z2435,Z2435⟩,Z3311⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R Z5412 u56 56),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1656,(R (R Z6733 u4 4) u71 71),Z1656,Z1656⟩,⟨(R u37 Z2714 37),Z7646,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3637⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z4755 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1235,(R Z5819 u56 56),Z1235,Z1235⟩,⟨(R (R Z2139 u10 10) u44 44),Z6927,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u108 Z610 108),(R Z4892 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1423 91),Z6093,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),(R (R Z7110 u71 71) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3209⟩,⟨⟨Z763,Z5150,Z763,Z763⟩,⟨(R u27 Z1558 27),(R Z6538 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2465,Z7383,Z2465,Z2465⟩,Z3378⟩,⟨⟨(R u82 Z1016 82),(R Z5469 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6774 u4 4),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R Z2778 u38 38),Z7681,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3799,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z5605,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u37 Z1880 37),(R Z6828 u4 4),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2837,Z7731,Z2837,Z2837⟩⟩,⟨⟨(R u74 Z486 74),(R Z4792 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5966 u4 4),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,Z6982,Z2170,Z2170⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z670 u69 69),Z5039,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1496,Z6234,Z1496,Z1496⟩,⟨Z2369,(R (R Z7149 u71 71) u104 104),Z2369,Z2369⟩,Z3264⟩,⟨⟨(R Z801 u8 8),Z5181,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1617,(R Z6622 u104 104),Z1617,Z1617⟩,⟨(R u82 Z2585 82),Z7443,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3512⟩⟩,⟨⟨⟨Z186,Z3858,Z186,Z186⟩,⟨(R u82 Z1138 82),(R Z5704 u56 56),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1940 101),(R (R Z6860 u4 4) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2900,(R Z7803 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u91 Z541 91),(R Z4839 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1365 27),(R Z6010 u4 4),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2256 108),(R Z7015 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3155⟩,⟨⟨(R u74 Z702 74),Z5081,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1515,Z6341,Z1515,Z1515⟩,⟨Z2404,Z7304,Z2404,Z2404⟩,Z3297⟩,⟨⟨Z822,Z5265,Z822,Z822⟩,⟨Z1644,(R Z6715 u4 4),Z1644,Z1644⟩,⟨(R u52 Z2662 52),Z7481,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3599⟩⟩,⟨⟨⟨Z287,(R (R Z4035 u8 8) u56 56),Z287,Z287⟩,⟨Z1201,Z5742,Z1201,Z1201⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6891 u71 71),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),Z7852,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4867 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1392 91),Z6058,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2273 108),(R Z7065 u71 71),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3197⟩,⟨⟨Z721,Z5124,Z721,Z721⟩,⟨Z1536,(R Z6502 u104 104),Z1536,Z1536⟩,⟨Z2443,Z7351,Z2443,Z2443⟩,Z3315⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z5440,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z6740 u4 4) u71 71) u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7651,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3663⟩⟩,⟨⟨⟨Z393,(R Z4762 u8 8),Z393,Z393⟩,⟨Z1239,(R Z5849 u56 56),Z1239,Z1239⟩,⟨(R u108 Z2144 108),Z6934,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z639,(R (R Z4900 u8 8) u56 56),Z639,Z639⟩,⟨(R u91 Z1427 91),(R Z6110 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2325,(R Z7116 u71 71),Z2325,Z2325⟩,Z3220⟩,⟨⟨Z773,Z5154,Z773,Z773⟩,⟨(R u27 Z1571 27),Z6552,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2473 108),Z7389,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3386⟩,⟨⟨(R u82 Z1027 82),Z5493,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u99 Z1799 99),(R Z6781 u4 4),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2790,Z7694,Z2790,Z2790⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3814,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R u82 Z1126 82) 85),(R Z5634 u56 56),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6834 u4 4),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2842,(R Z7745 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u74 Z495 74),(R Z4801 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5982 u4 4),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2197 108),Z6989,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z675,Z5065,Z675,Z675⟩,⟨Z1503,Z6306,Z1503,Z1503⟩,⟨Z2378,(R Z7161 u71 71),Z2378,Z2378⟩,Z3270⟩,⟨⟨Z805,(R Z5187 u56 56),Z805,Z805⟩,⟨Z1622,Z6656,Z1622,Z1622⟩,⟨Z2594,Z7450,Z2594,Z2594⟩,Z3551⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3864,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1148,(R Z5713 u56 56),Z1148,Z1148⟩,⟨(R u37 Z1960 37),(R Z6871 u4 4),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7809 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4847 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R Z6020 u4 4),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2260 108),Z7026,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3173⟩,⟨⟨Z706,Z5085,Z706,Z706⟩,⟨Z1519,Z6453,Z1519,Z1519⟩,⟨Z2418,Z7333,Z2418,Z2418⟩,Z3303⟩,⟨⟨Z826,(R Z5308 u56 56),Z826,Z826⟩,⟨Z1648,(R Z6721 u4 4),Z1648,Z1648⟩,⟨(R (R u52 Z2670 52) u56 56),Z7633,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4573 u56 56),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1212,Z5751,Z1212,Z1212⟩,⟨(R u121 Z2096 121),(R Z6898 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z602 74),(R Z4876 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1397 27),(R Z6072 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2278 37),(R Z7072 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3201⟩,⟨⟨Z729,Z5135,Z729,Z729⟩,⟨Z1547,Z6512,Z1547,Z1547⟩,⟨Z2450,Z7357,Z2450,Z2450⟩,Z3326⟩,⟨⟨(R u91 Z971 91),Z5451,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1733 u38 38),(R (R Z6746 u4 4) u71 71),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7665 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),(R Z4766 u8 8),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1244,(R Z5863 u56 56),Z1244,Z1244⟩,⟨(R u74 Z2150 74),Z6940,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2982 121)⟩,⟨⟨Z644,Z4910,Z644,Z644⟩,⟨Z1446,(R Z6130 u71 71),Z1446,Z1446⟩,⟨Z2339,(R Z7122 u71 71),Z2339,Z2339⟩,Z3240⟩,⟨⟨Z777,Z5162,Z777,Z777⟩,⟨(R u91 Z1585 91),Z6560,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2485 u104 104),(R Z7426 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3433⟩,⟨⟨(R u85 Z1070 85),Z5506,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6787 u4 4),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2800,(R Z7707 u104 104),Z2800,Z2800⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z5568 u56 56),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1818,(R Z6818 u4 4),Z1818,Z1818⟩,⟨Z2805,Z7720,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z424 1),(R Z4776 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1249,Z5946,Z1249,Z1249⟩,⟨(R u108 Z2157 108),Z6972,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z656,Z4959,Z656,Z656⟩,⟨Z1476,(R Z6150 u71 71),Z1476,Z1476⟩,⟨(R Z2350 u38 38),(R (R Z7129 u71 71) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3252⟩,⟨⟨Z784,Z5172,Z784,Z784⟩,⟨(R u91 Z1596 91),(R Z6606 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,Z7433,Z2541,Z2541⟩,Z3443⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3823,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u85 Z1131 85),Z5657,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1896 101),(R Z6842 u4 4),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2855,Z7757,Z2855,Z2855⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4816 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u74 Z1345 74),(R Z5990 u4 4),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u99 Z2214 99),Z6996,(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u121 Z3136 121)⟩,⟨⟨Z686,Z5071,Z686,Z686⟩,⟨Z1508,(R Z6320 u104 104),Z1508,Z1508⟩,⟨Z2386,(R Z7171 u71 71),Z2386,Z2386⟩,Z3280⟩,⟨⟨Z814,Z5215,Z814,Z814⟩,⟨Z1634,Z6688,Z1634,Z1634⟩,⟨(R Z2642 u116 116),(R Z7466 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3880,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1176 85),Z5725,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1974 37),(R Z6877 u4 4),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),Z7834,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z565,(R Z4857 u8 8),Z565,Z565⟩,⟨(R u91 Z1384 91),(R Z6028 u4 4),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2266 108),Z7035,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3186⟩,⟨⟨Z711,(R Z5098 u56 56),Z711,Z711⟩,⟨Z1526,Z6482,Z1526,Z1526⟩,⟨Z2432,Z7341,Z2432,Z2432⟩,Z3308⟩,⟨⟨(R u82 Z922 82),(R Z5378 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1653,(R Z6729 u4 4),Z1653,Z1653⟩,⟨(R u37 Z2706 37),Z7641,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3632⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4751 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1232,(R Z5784 u56 56),Z1232,Z1232⟩,⟨Z2117,Z6922,Z2117,Z2117⟩,(R u57 Z2953 57)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4887 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1404 27),Z6084,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),(R Z7080 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3206⟩,⟨⟨Z754,(R Z5144 u56 56),Z754,Z754⟩,⟨Z1552,Z6525,Z1552,Z1552⟩,⟨(R Z2461 u44 44),(R Z7372 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3373⟩,⟨⟨Z989,Z5462,Z989,Z989⟩,⟨Z1752,(R Z6769 u4 4),Z1752,Z1752⟩,⟨(R (R Z2774 u38 38) u56 56),Z7677,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1110,Z5596,Z1110,Z1110⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z6824 u4 4),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R Z2829 u56 56),Z7725,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4782 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1254,(R Z5956 u4 4),Z1254,Z1254⟩,⟨(R u74 Z2161 74),Z6979,(R u74 Z2161 74),(R u74 Z2161 74)⟩,Z3052⟩,⟨⟨(R Z666 u69 69),(R Z5032 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1483,(R Z6162 u71 71),Z1483,Z1483⟩,⟨(R Z2355 u38 38),(R Z7135 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3260⟩,⟨⟨Z796,Z5178,Z796,Z796⟩,⟨Z1606,(R Z6618 u104 104),Z1606,Z1606⟩,⟨(R u82 Z2574 82),Z7439,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3470⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,⟨Z1135,Z5661,Z1135,Z1135⟩,⟨(R u101 Z1937 101),(R Z6847 u4 4),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2887,Z7762,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4834 u8 8) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u82 Z1351 82),(R (R Z6000 u4 4) u104 104),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2253 108),(R Z7011 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z699,Z5078,Z699,Z699⟩,⟨Z1512,Z6332,Z1512,Z1512⟩,⟨Z2398,(R Z7299 u104 104),Z2398,Z2398⟩,Z3293⟩,⟨⟨Z819,Z5236,Z819,Z819⟩,⟨Z1641,Z6709,Z1641,Z1641⟩,⟨(R u52 Z2656 52),Z7477,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3891,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1187 85),(R Z5734 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6886 u71 71),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2936 121),Z7841,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4864 u8 8) u56 56),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1389 91),Z6042,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2270 108),(R Z7058 u71 71),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3193⟩,⟨⟨(R u74 Z715 74),Z5116,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1530,Z6490,Z1530,Z1530⟩,⟨Z2437,Z7347,Z2437,Z2437⟩,Z3312⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5431,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1657,(R (R Z6736 u4 4) u71 71),Z1657,Z1657⟩,⟨(R u101 Z2729 101),Z7647,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3639⟩⟩,⟨⟨⟨Z326,(R Z4756 u8 8),Z326,Z326⟩,⟨Z1236,(R Z5839 u56 56),Z1236,Z1236⟩,⟨(R (R Z2140 u10 10) u44 44),Z6929,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u108 Z611 108),(R (R Z4894 u8 8) u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1424 91),Z6096,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),(R Z7112 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3210⟩,⟨⟨Z766,Z5151,Z766,Z766⟩,⟨(R u27 Z1559 27),(R Z6540 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2467 108),Z7385,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3380⟩,⟨⟨(R u82 Z1018 82),Z5481,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6776 u4 4),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7689 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1123 85),Z5606,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1881 37),(R Z6829 u4 4),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2838,Z7732,Z2838,Z2838⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4795 u8 8) u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5968 u4 4),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2193 u44 44),(R Z6984 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3100 u116 116)⟩,⟨⟨Z671,(R Z5052 u56 56),Z671,Z671⟩,⟨Z1500,Z6236,Z1500,Z1500⟩,⟨Z2371,(R (R Z7150 u71 71) u104 104),Z2371,Z2371⟩,Z3265⟩,⟨⟨(R Z802 u8 8),(R Z5183 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1618,(R Z6624 u104 104),Z1618,Z1618⟩,⟨(R u82 Z2586 82),(R Z7445 u104 104),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3545⟩⟩,⟨⟨⟨Z187,Z3860,Z187,Z187⟩,⟨(R u82 Z1139 82),Z5708,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1941 101),(R (R Z6861 u4 4) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7805 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4842 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1372 27),(R Z6017 u4 4),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2257 108),Z7022,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3158⟩,⟨⟨(R u74 Z703 74),Z5082,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1516,Z6344,Z1516,Z1516⟩,⟨Z2406,Z7305,Z2406,Z2406⟩,Z3298⟩,⟨⟨Z823,Z5267,Z823,Z823⟩,⟨Z1645,(R Z6716 u4 4),Z1645,Z1645⟩,⟨(R u52 Z2663 52),Z7482,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3602⟩⟩,⟨⟨⟨Z288,(R Z4239 u56 56),Z288,Z288⟩,⟨Z1202,(R Z5747 u56 56),Z1202,Z1202⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6893 u71 71) u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4869 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1393 91),Z6060,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2274 108),(R Z7066 u71 71),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3198⟩,⟨⟨Z724,Z5128,Z724,Z724⟩,⟨Z1538,(R Z6503 u104 104),Z1538,Z1538⟩,⟨Z2444,Z7352,Z2444,Z2444⟩,Z3316⟩,⟨⟨(R u27 Z941 27),Z5441,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6742 u4 4) u71 71),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2738 101),(R Z7661 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3666⟩⟩,⟨⟨⟨Z396,(R Z4763 u8 8),Z396,Z396⟩,⟨Z1241,(R Z5853 u56 56),Z1241,Z1241⟩,⟨(R u108 Z2145 108),Z6935,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z640,(R Z4901 u8 8),Z640,Z640⟩,⟨(R u91 Z1428 91),(R Z6112 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,(R Z7117 u71 71),Z2329,Z2329⟩,Z3233⟩,⟨⟨(R Z774 u71 71),Z5155,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1572 27),Z6557,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2474 108),Z7390,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3388⟩,⟨⟨(R u82 Z1029 82),(R Z5495 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u99 Z1800 99),(R Z6782 u4 4),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2791,Z7695,Z2791,Z2791⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z5639 u56 56),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u101 Z1889 101),(R Z6836 u4 4),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2843,(R Z7746 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u74 Z497 74),(R Z4802 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1307,(R Z5984 u4 4),Z1307,Z1307⟩,⟨(R u108 (R u99 Z2198 99) 108),Z6990,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z679,Z5066,Z679,Z679⟩,⟨Z1504,Z6308,Z1504,Z1504⟩,⟨Z2379,(R Z7164 u71 71),Z2379,Z2379⟩,Z3271⟩,⟨⟨Z809,(R Z5188 u56 56),Z809,Z809⟩,⟨Z1626,Z6665,Z1626,Z1626⟩,⟨(R Z2620 u35 35),Z7451,(R Z2620 u35 35),(R Z2620 u35 35)⟩,Z3563⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3866,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1154,Z5715,Z1154,Z1154⟩,⟨(R u37 Z1961 37),(R Z6872 u4 4),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2917 57),(R Z7810 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4849 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),(R Z6021 u4 4),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2262 108),Z7028,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3174⟩,⟨⟨Z707,Z5086,Z707,Z707⟩,⟨Z1520,Z6455,Z1520,Z1520⟩,⟨Z2427,(R Z7335 u104 104),Z2427,Z2427⟩,Z3304⟩,⟨⟨Z827,(R Z5309 u56 56),Z827,Z827⟩,⟨Z1649,(R (R Z6723 u4 4) u104 104),Z1649,Z1649⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z7635 u104 104),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4575 u56 56),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5770 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2100 121),(R Z6899 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 Z603 74),(R (R Z4879 u8 8) u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1398 27),Z6078,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),(R (R Z7074 u71 71) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3202⟩,⟨⟨Z733,Z5138,Z733,Z733⟩,⟨Z1548,Z6514,Z1548,Z1548⟩,⟨Z2451,Z7359,Z2451,Z2451⟩,Z3337⟩,⟨⟨(R u91 Z979 91),Z5452,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1734 u38 38),(R (R Z6747 u4 4) u71 71),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7666 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),(R Z4769 u8 8),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1245,(R Z5864 u56 56),Z1245,Z1245⟩,⟨(R u74 Z2152 74),Z6941,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z647,Z4914,Z647,Z647⟩,⟨Z1447,(R (R Z6138 u71 71) u104 104),Z1447,Z1447⟩,⟨Z2341,(R Z7123 u71 71),Z2341,Z2341⟩,Z3245⟩,⟨⟨Z778,Z5165,Z778,Z778⟩,⟨(R u91 Z1586 91),Z6561,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),Z7428,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3434⟩,⟨⟨(R u85 Z1077 85),Z5507,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6788 u4 4),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2801,(R Z7709 u104 104),Z2801,Z2801⟩,Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33861 ok33861)
